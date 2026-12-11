# Development shell for Equations.
#
# `nix-shell` picks this file over default.nix.  It gives the shell of the
# default bundle of the coq-nix-toolbox (see default.nix and .nix/config.nix:
# Rocq master and Stdlib master, built with OCaml 5 by nixpkgs), extended
# with what is needed to work on Equations from VS Code and with agents:
#
#  - the VsRocq language server (`vsrocqtop`), built against the Rocq of the
#    shell (nixpkgs has no version of it for Rocq master), and the build
#    inputs of VsRocq, so that a VsRocq checkout can be built in the shell
#    with dune (see .nix/vsrocqtop);
#  - pyrocq (`pyrocq-server`), the Rocq document manager used by rocq-mcp
#    (>= 0.4.0), which needs OCaml >= 5.3;
#  - the OCaml language server (`ocamllsp`), for the plugin;
#  - samply, the sampling profiler (`samply record CMD`).
#
# OCaml, the OCaml libraries and the tools of nixpkgs come from the binary
# caches.  Rocq master and Stdlib master are the ones of the toolbox shell:
# the toolbox fetches the current master of Rocq (again when its copy is more
# than an hour old) and builds it locally when it has moved.  On top of
# that, this shell builds locally only VsRocq, pyrocq and their dependencies
# that nixpkgs lacks or has broken (memprof-limits, bechamel), in a minute
# or so, and again when Rocq master has moved: the plugins loaded by
# vsrocqtop and pyrocq-server must be built with the OCaml and Rocq of the
# shell.  Equations itself is built in the shell with dune
# (`dune build -p rocq-equations @install`); the root _CoqProject points to
# that build.
#
# For profiling with samply, `nix-shell --arg framePointers true` gives
# instead a shell where OCaml is built with frame pointers, and with it all
# the OCaml libraries, Rocq, Stdlib and the tools: nothing of it is in the
# caches, the first nix-shell builds about a hundred derivations (likely
# more than an hour).  Without frame
# pointers samply still works, but the call stacks of OCaml code are
# unreliable.  (Unlike the shells of CertiRocq and MetaRocq, which need an
# OCaml 5 override of nixpkgs' Rocq 9.1 anyway, this one does not use
# flambda, which would only make it slower to build.)
#
# VS Code can run `vsrocqtop` in this environment through .nix/vsrocqtop,
# by setting "vsrocq.path": ".nix/vsrocqtop" in .vscode/settings.json.
# More generally, `.nix/env-exec cmd args` runs any command in it, e.g. the
# OCaml language server for the OCaml Platform extension, with
# "ocaml.sandbox": { "kind": "custom",
#   "template": "<this checkout>/.nix/env-exec $prog $args" }.
#
# `nix-shell --argstr job <job>` gives the environment of that CI job of the
# toolbox, without the tools, e.g. `--argstr job metarocq`.
#
# Only nix-shell uses this file: CI (nix-build) still goes through default.nix.
args@{ framePointers ? false, ... }:
let
  toolboxArgs = builtins.removeAttrs args [ "framePointers" ];

  # With a job, the toolbox gives the list of its derivations, a single one.
  shells = import ./default.nix ({ inNixShell = true; } // toolboxArgs);
  toolboxShell = if builtins.isList shells then builtins.head shells else shells;

  # The OCaml libraries that nixpkgs lacks or has broken on OCaml 5, added to
  # the OCaml package set of Rocq.  Rocq does not depend on them, so that
  # its derivation stays the one of the caches.
  ocamlFixes = self: oself: osuper: {
    # pyrocq and VsRocq need memprof-limits, whose nixpkgs version (0.2.1)
    # does not support OCaml 5.
    memprof-limits = osuper.memprof-limits.overrideAttrs (o: {
      version = "0.3.0";
      src = self.fetchFromGitLab {
        owner = "gadmm";
        repo = "memprof-limits";
        tag = "v0.3.0";
        hash = "sha256-k/uB1jDQtE/PkVPU8zg8cpOmlPttTWVpKerQ0HuWfuI=";
      };
      nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ [ oself.cppo ];
      meta = o.meta // { broken = false; };
    });
    # Used by the benchmarks of VsRocq only, which `make` builds in a VsRocq
    # checkout.
    bechamel = oself.buildDunePackage rec {
      pname = "bechamel";
      version = "0.5.0";
      src = self.fetchurl {
        url = "https://github.com/mirage/bechamel/releases/download/v${version}/bechamel-${version}.tbz";
        hash = "sha256-L5qlRDlfpi6gZzUngpiL+U2XcWLU0+5uMh5JopxeyGg=";
      };
      propagatedBuildInputs = [ oself.fmt ];
    };
  };

  basePkgs = toolboxShell.passthru.pkgs;

  # With frame pointers: the packages of the toolbox for the bundle, with
  # Rocq (and its `coq` compatibility package, which selects its OCaml on
  # its own) built with an OCaml with frame pointers.  The libraries are
  # then built with that OCaml.
  pkgs =
    if !framePointers then basePkgs
    else basePkgs.appendOverlays [
      (self: super:
        let
          ocamlPackages = super.rocqPackages.rocq-core.ocamlPackages.overrideScope
            (oself: osuper: {
              ocaml = osuper.ocaml.override { framePointerSupport = true; };
            });
        in {
          rocqPackages = super.rocqPackages.overrideScope (rself: rsuper: {
            rocq-core = rsuper.rocq-core.override {
              customOCamlPackages = ocamlPackages;
            };
            coq = rsuper.coq.override { customOCamlPackages = ocamlPackages; };
          });
        })
    ];
  rocqPackages = pkgs.rocqPackages;
  rocq-core = rocqPackages.rocq-core;
  ocamlPackages = rocq-core.ocamlPackages.overrideScope (ocamlFixes pkgs);

  # VsRocq 2.5.1, the version of the VS Code extension, supports Rocq master
  # (9.4+alpha).  Its dependencies are the ones of its opam file.
  vsrocq-language-server = ocamlPackages.buildDunePackage {
    pname = "vsrocq-language-server";
    version = "2.5.1";
    src = "${pkgs.fetchFromGitHub {
      owner = "rocq-prover";
      repo = "vsrocq";
      tag = "v2.5.1";
      hash = "sha256-4s0L0JHUR7u5wvhexIG7SduJlq4LKejjX2bkIipvNXw=";
    }}/language-server";
    nativeBuildInputs = [ rocq-core ];
    buildInputs = [ rocq-core ]
      ++ (with ocamlPackages; [
        findlib
        base
        yojson
        jsonrpc
        lsp
        sel
        result
        sexplib
        memprof-limits
        ppx_blob
        ppx_sexp_conv
        ppx_deriving
        ppx_import
        ppx_optcomp
        ppx_yojson_conv
        ppx_inline_test
        ppx_assert
      ]);
    propagatedBuildInputs = [ ocamlPackages.zarith ];
    preBuild = ''
      make dune-files
    '';
    doCheck = false;
  };

  pyrocq = ocamlPackages.buildDunePackage {
    pname = "pyrocq";
    # The version required by rocq-mcp (its Python client is in the same
    # repository).
    version = "0.1.1";
    src = pkgs.fetchFromGitHub {
      owner = "LLM4Rocq";
      repo = "pyrocq";
      tag = "0.1.1";
      hash = "sha256-k1sZSI0h+ggaty5HPM3jJDY2BWhsJ2cGCKzt4FGUqis=";
    };
    nativeBuildInputs = [ ocamlPackages.atdgen pkgs.makeWrapper ];
    buildInputs = [ rocq-core ]
      ++ (with ocamlPackages; [
        findlib
        yojson
        atdgen-runtime
        memprof-limits
      ]);
    doCheck = false;
    # pyrocq-server links Rocq as a library, which looks for the prelude
    # relative to findlib's directory, not where rocq-core installs it.
    postInstall = ''
      wrapProgram $out/bin/pyrocq-server \
        --set-default ROCQLIB ${rocq-core}/lib/coq
    '';
  };

  tools = [
    vsrocq-language-server
    pyrocq
    ocamlPackages.ocaml-lsp
    pkgs.samply
  ];
  # The build inputs of VsRocq, for a VsRocq checkout (see .nix/vsrocqtop),
  # as `inputsFrom` of mkShell would give them.
  vsrocqInputs = attr: builtins.filter (d: d != rocq-core)
    (vsrocq-language-server.${attr} or [ ]);

  # The build of this checkout, once `dune build @install` has run: the
  # Equations libraries and plugin for Rocq and findlib, e.g. for
  # `From Equations Require ...` in rocq-mcp or in a file outside the
  # project.
  shellHook = ''
    _equations_install=${toString ./.}/_build/install/default
    export OCAMLPATH="$_equations_install/lib''${OCAMLPATH:+:$OCAMLPATH}"
    export ROCQPATH="$_equations_install/lib/coq/user-contrib''${ROCQPATH:+:$ROCQPATH}''${COQPATH:+:$COQPATH}"
    # Rocq warns about COQPATH, deprecated, which the setup hooks of the Rocq
    # packages set along with ROCQPATH: its directories are in ROCQPATH now
    unset COQPATH
    unset _equations_install
  '';

  passthru = {
    inherit pkgs pyrocq vsrocq-language-server ocamlPackages;
  };

  devShell = toolboxShell.overrideAttrs (o: {
    nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ tools
      ++ vsrocqInputs "nativeBuildInputs";
    buildInputs = (o.buildInputs or [ ]) ++ vsrocqInputs "buildInputs"
      ++ [ ocamlPackages.bechamel ];
    propagatedBuildInputs = (o.propagatedBuildInputs or [ ])
      ++ vsrocqInputs "propagatedBuildInputs";
    shellHook = (o.shellHook or "") + shellHook;
    passthru = (o.passthru or { }) // passthru;
  });

  # The same with the packages built with frame pointers: the inputs of the
  # toolbox shell (the `coq` package, which propagates Rocq and Stdlib), and
  # the tools.
  framePointersShell = pkgs.mkShell {
    name = "equations-frame-pointers";
    nativeBuildInputs = [
      rocq-core
      ocamlPackages.ocaml
      ocamlPackages.findlib
      ocamlPackages.dune_3
    ] ++ tools ++ vsrocqInputs "nativeBuildInputs";
    buildInputs = [ rocqPackages.coq rocqPackages.stdlib ]
      ++ vsrocqInputs "buildInputs" ++ [ ocamlPackages.bechamel ];
    propagatedBuildInputs = vsrocqInputs "propagatedBuildInputs";
    inherit shellHook passthru;
  };
in
if args ? job then toolboxShell
else if framePointers then framePointersShell
else devShell
