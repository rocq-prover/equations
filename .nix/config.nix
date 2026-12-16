## The MetaRocq that CI builds against an Equations PR (the reverse
## dependency jobs metarocq-*): the "MetaRocq: <version>" line of the PR's
## description, e.g.
##   MetaRocq: #1410                                (a MetaRocq PR's head)
##   MetaRocq: some-branch                          (a branch of MetaRocq/metarocq)
##   MetaRocq: owner:some-branch                    (a branch of the fork owner/metarocq)
##   MetaRocq: owner/repo:some-branch               (a branch of the fork owner/repo)
## so that a PR that breaks MetaRocq can be tested with a MetaRocq overlay,
## without committing a pin that must be reverted before merging.  Without
## such a line (pushes to main, local nix-shell/nix-build) it is MetaRocq's
## main branch; set PR_BODY to try a description locally.  The workflow
## passes the description in PR_BODY, and an edit of the description reruns
## CI (rerunning the jobs would not do: they see the description of the
## event that started them).  This is the mechanism of CertiRocq's CI, whose
## PRs choose their MetaRocq with the same kind of line; MetaRocq's 9.1 CI
## chooses its CertiRocq PR from a link on the first line of the description.
let
  prBody = builtins.getEnv "PR_BODY";
  prLines = builtins.filter builtins.isString (builtins.split "\r?\n" prBody);
  versionFor = name: default:
    let
      versionOf = line: builtins.match
        "[[:space:]]*${name}:[[:space:]]*([^[:space:]]+)[[:space:]]*" line;
      versions = builtins.concatMap
        (line: let m = versionOf line; in if m == null then [ ] else m) prLines;
    in if versions == [ ] then default else builtins.head versions;
  ## "#<PR>", "<branch>" and "<owner>:<branch>" are understood by the fetcher
  ## of nixpkgs' Rocq packages; "<owner>/<repo>:<branch>" (a fork with another
  ## name, e.g. one created before MetaCoq was renamed) is turned into a source
  ## location for it.
  sourceOf = version:
    let m = builtins.match "([^/:]+)/([^/:]+):(.+)" version; in
    if m == null then version
    else { version = "dev";
           location = { owner = builtins.elemAt m 0; repo = builtins.elemAt m 1;
                        rev = builtins.elemAt m 2; }; };
  metarocqVersion = sourceOf (versionFor "[Mm]eta[Rr]ocq" "main");
in
with builtins; with (import <nixpkgs> {}).lib;
# let pkgs = <nixpkgs>; in
# let ocamlPackages = pkgs.ocaml-ng.ocamlPackages_4_14;
# in
{
  ## DO NOT CHANGE THIS
  format = "1.0.0";
  ## unless you made an automated or manual update
  ## to another supported format.

  ## The attribute to build from the local sources,
  ## either using nixpkgs data or the overlays located in `.nix/rocq-overlays`
  ## and `.nix/coq-overlays`
  ## Will determine the default main-job of the bundles defined below
  attribute = "equations";

  ## The attribute for coq compat shim, default to attribute
  ## set this when you need both to differ
  ## (for instance "rocq-elpi" and "coq-elpi")
  # coq-attribute = "equations";

  ## Set this when the package has no rocqPackages version yet
  ## (either in nixpkgs or in .nix/rocq-overlays)
  no-rocq-yet = true;

  ## If you want to select a different attribute (to build from the local sources as well)
  ## when calling `nix-shell` and `nix-build` without the `--argstr job` argument
  # shell-attribute = "{{nix_name}}";

  ## Maybe the shortname of the library is different from
  ## the name of the nixpkgs attribute, if so, set it here:
  # pname = "{{shortname}}";

  ## Lists the dependencies, phrased in terms of nix attributes.
  ## No need to list Coq, it is already included.
  ## These dependencies will systematically be added to the currently
  ## known dependencies, if any more than Coq.
  ## /!\ Remove this field as soon as the package is available on nixpkgs.
  ## /!\ Manual overlays in `.nix/rocq-overlays` or `.nix/coq-overlays`
  ##     should be preferred then.
  # buildInputs = [ ocamlPackages.dune_3 ];


  # ocamlNativeBuildInputs = [ dune_3 ];
  # buildInputs = [ mydune ];


  ## Indicate the relative location of your _CoqProject
  ## If not specified, it defaults to "_CoqProject"
  # coqproject = "_CoqProject";

  ## select an entry to build in the following `bundles` set
  ## defaults to "default"
  default-bundle = "default";


  ## write one `bundles.name` attribute set per
  ## alternative configuration
  ## When generating GitHub Action CI, one workflow file
  ## will be created per bundle
  bundles.default = {
    ## You can override Rocq and other Rocq rocqPackages
    ## through the following attribute
    rocqPackages.rocq-core.override.version = "master";
    ## Stdlib master depends on micromega-plugin master
    rocqPackages.micromega-plugin.override.version = "master";
    rocqPackages.stdlib.override.version = "master";
    coqPackages.coq.override.version = "master";
    coqPackages.stdlib.override.version = "master";
    ## You can override Coq and other Coq coqPackages
    ## through the following attribute
    # coqPackages.coq.override.version = "8.11";

    ## Reverse dependencies, built against the current Equations
    coqPackages.ExtLib.override.version = "master";
    ## MetaRocq's main branch, or the overlay that the PR's description
    ## chooses (see metarocqVersion above).
    coqPackages.metarocq.override.version = metarocqVersion;

    ## In some cases, light overrides are not available/enough
    ## in which case you can use either
    # rocqPackages.<rocq-pkg>.overrideAttrs = o: <overrides>;
    # coqPackages.<coq-pkg>.overrideAttrs = o: <overrides>;
    ## or a "long" overlay to put in `.nix/rocq-overlays` or `.nix/coq-overlays`
    ## you may use `nix-shell --run fetchOverlay <coq-pkg>`
    ## to automatically retrieve the one from nixpkgs
    ## if it exists and is correctly named/located

    ## You can override Coq and other coqPackages
    ## through the following attribute
    ## If <ocaml-pkg> does not support light overrides,
    ## you may use `overrideAttrs` or long overlays
    ## located in `.nix/ocaml-overlays`
    ## (there is no automation for this one)

    ## You can also override packages from the nixpkgs toplevel
    # <nix-pkg>.override.overrideAttrs = o: <overrides>;
    ## Or put an overlay in `.nix/overlays`

    ## you may mark a package as a main CI job (one to take deps and
    ## rev deps from) as follows
    # coqPackages.<main-pkg>.main-job = true;
    ## by default the current package and its shell attributes are main jobs

    ## you may mark a package as a CI job as follows
    #  rocqPackages.<another-pkg>.job = "test";
    #  coqPackages.<another-pkg>.job = "test";
    ## It can then built through
    ## nix-build --argstr bundle "default" --arg job "test";
    ## in the absence of such a directive, the job "another-pkg" will
    ## is still available, but will be automatically included in the CI
    ## via the command genNixActions only if it is a dependency or a
    ## reverse dependency of a job flagged as "main-job" (see above).

    ## Run on push on following branches (default [ "master" ])
    push-branches = [ "main" ];
    ## genNixActions makes the workflow run on pull_request when a pull
    ## request changes the workflow, and on pull_request_target otherwise,
    ## so that a pull request changing the workflow and other files ran the
    ## jobs twice.  After regenerating .github/workflows/nix-action-default.yml,
    ## edit it by hand:
    ## - triggers: unfiltered pull_request and pull_request_target, with the
    ##   types opened, synchronize and reopened;
    ## - a first job fork-pr-approval, which rocq-core needs (all the other
    ##   jobs depend on it), running on push, on pull_request for the
    ##   branches of this repository and on pull_request_target for forks,
    ##   in the environment fork-pr-ci (see the job in the current workflow).
    ## Pull requests from forks thus run the workflow of the base branch with
    ## the cachix secret, after a maintainer approves the deployment to the
    ## environment fork-pr-ci (Settings > Environments, with required
    ## reviewers); the others run their own workflow, with the secret.
    ## Also add back by hand its top-level env PR_BODY (the PR's description,
    ## which chooses the MetaRocq version: see metarocqVersion above) and
    ## the "edited" type of its pull_request and pull_request_target
    ## triggers.
  };

  ## Cachix caches to use in CI
  ## Below we list some standard ones
  cachix.coq = {};
  cachix.math-comp = {};
  cachix.coq-community = {};

  cachix.equations.authToken = "CACHIX_AUTH_TOKEN";

  ## If you have write access to one of these caches you can
  ## provide the auth token or signing key through a secret
  ## variable on GitHub. Then, you should give the variable
  ## name here. For instance, coq-community projects can use
  ## the following line instead of the one above:
  # cachix.coq-community.authToken = "CACHIX_AUTH_TOKEN";
  
  ## Or if you have a signing key for a given Cachix cache:
  # cachix.my-cache.signingKey = "CACHIX_SIGNING_KEY"
  
  ## Note that here, CACHIX_AUTH_TOKEN and CACHIX_SIGNING_KEY
  ## are the names of secret variables. They are set in
  ## GitHub's web interface.
}
