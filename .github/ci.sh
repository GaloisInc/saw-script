#!/usr/bin/env bash
set -Eeuxo pipefail

[[ "$RUNNER_OS" == 'Windows' ]] && IS_WIN=true || IS_WIN=false
BIN=$(pwd)/bin
EXT=""
$IS_WIN && EXT=".exe"
mkdir -p "$BIN"

is_exe() { [[ -x "$1/$2$EXT" ]] || command -v "$2" > /dev/null 2>&1; }

extract_exe() {
  exe="$(find "${3:-dist-newstyle}" -type f -name "$1$EXT" | sort -g | tail -1)"
  name="$(basename "$exe")"
  echo "Copying $name to $2"
  mkdir -p "$2"
  cp -f "$exe" "$2/$name"
  $IS_WIN || chmod +x "$2/$name"
}

setup_crux_dist_bins() {
  local dist_dir="${1:-dist}"
  extract_exe "crux-mir-comp" "${dist_dir}/bin"
}

setup_cryptol_dist_bins() {
  local dist_dir="${1:-dist}"
  extract_exe "cryptol" "${dist_dir}/bin"
}

setup_cryptol_to_isabelle_dist_bins() {
  local dist_dir="${1:-dist}"
  extract_exe "cryptol-to-isabelle" "${dist_dir}/bin"
}

setup_dist_bin_directory() {
  local dist_dir="${1:-dist}"
  export PATH="$PWD/${dist_dir}/bin:$PATH"
  echo "$PWD/${dist_dir}/bin" >> "$GITHUB_PATH"
  strip "${dist_dir}"/bin/saw* || echo "Strip failed: Ignoring harmless error"
  $IS_WIN || chmod +x "${dist_dir}"/bin/*
}

# Extract a subset of the compiled binaries into a location that will be
# included in a binary distribution. Currently, this subset consists of the
# following binaries:
#
# * saw and saw-remote-api: The main focus of the SAW bindist.
# * crux-mir-comp: While the connection to SAW is a bit looser, it is
#   nevertheless useful to build and bundle it alongside SAW.
# * cryptol: It is convenient to know exactly what Cryptol features are included
#   in a given SAW release, and having a standalone Cryptol executable allows
#   one to test it in isolation.
setup_dist_bins() {
  local dist_dir=${1:-dist}
  if $IS_WIN; then
    is_exe "${dist_dir}/bin" "saw" && return
  else
    is_exe "${dist_dir}/bin" "saw" && is_exe "${dist_dir}/bin" "saw-remote-api" && return
    extract_exe "saw-remote-api" "${dist_dir}/bin"
  fi
  extract_exe "saw" "${dist_dir}/bin"

  setup_cryptol_dist_bins "${dist_dir}"
  setup_cryptol_to_isabelle_dist_bins "${dist_dir}"
  setup_dist_bin_directory "${dist_dir}"
}

build() {
  ghc_ver="$(ghc --numeric-version)"
  cp cabal.GHC-"$ghc_ver".config cabal.project.freeze
  cabal v2-update
  # This prints nothing if the tree is clean
  git status --porcelain
  # Run build.sh to capture the git info so we can do plain cabal builds
  ./build.sh gitrev

  # Configure with --disable-documentation and --haddock-internal so
  # that the haddock run later, if enabled, doesn't recompile the
  # world by using those flags. (See haddock() below for discussion of
  # why those flags are used.) We could do this only for builds where
  # we're intending to do the haddock run, but it should have no
  # effect otherwise and unconditional is simpler.
  cabal v2-configure -j --enable-tests --disable-documentation --haddock-internal
  # cabal configure produces cabal.project.local.
  # Now adjust the config behind cabal's back.
  cat cabal.project.ci >> cabal.project.local
  if [[ "$ENABLE_HPC" == "true" ]]; then
    cat cabal.project.ci-hpc >> cabal.project.local
  fi

  if $IS_WIN; then
    pkgs=(saw crux-mir-comp cryptol-to-isabelle)
  else
    pkgs=(saw crux-mir-comp cryptol-to-isabelle saw-remote-api)
  fi
  # In the distant past, we had to retry the `cabal build` command to work
  # around issues with caching dylib files on macOS. These issues appear to
  # be less likely with modern GitHub Actions caching, so we have removed the
  # retry logic.
  cabal v2-build "$@" "${pkgs[@]}"
}

haddock() {
  # It seems that the secret sauce for getting cabal to _not_ go
  # through building docs for every single sublibrary is to pass
  # --disable-documentation, counterintuitive though that is.
  #
  # Note: there's a v2-haddock-project that runs haddock on all
  # packages in the project, which would avoid needing to list them
  # out. However, it doesn't support the --disable-documentation
  # option, so it won't currently serve. (Also for some reason it
  # currently demands --internal in place of --haddock-internal.)
  #
  # (Every component you want docs for needs to be listed explicitly,
  # not just every package.)
  #
  # We use --haddock-internal because the point of generating the
  # haddocks for SAW (which doesn't have an external-facing library
  # interface) is to serve as an internals reference.
  local COMPONENTS='
    saw:saw-version
    saw:saw-core
    saw:cryptol-saw-core
    saw:cryptol-to-isabelle
    saw:saw-core-what4
    saw:saw-core-sbv
    saw:saw-core-aig
    saw:saw-core-rocq
    saw:saw-core-isabelle
    saw:saw-central
    saw:saw-script
    saw:saw-server
    saw:saw
    saw:saw-remote-api
    saw:extcore-info
    saw:verif-viewer
    crucible-mir-comp
    crux-mir-comp
  '
  cabal v2-haddock --haddock-internal --disable-documentation $COMPONENTS
}

# Download HTML coverage reports and generate an index file linking to them
collect_all_html() {
  local HTML_DIR=all-html
  local API_URL='repos/{owner}/{repo}/actions/artifacts'
  mkdir -p ${HTML_DIR}
  cd ${HTML_DIR}

  local ARTIFACTS
  # Sort newest (highest id) first so the existence check below keeps the
  # most recent artifact for each name.
  ARTIFACTS=$(../.github/list-coverage-artifacts.sh "${GITHUB_REPOSITORY:-GaloisInc/saw-script}" | sort -rn)
  while read -r id name; do
    [ -z "$id" ] && continue
    # don't overwrite existing results, which are newer
    [ -d "$name" ] && continue
    mkdir -p "$name"
    gh api "${API_URL}/$id/zip" > artifact.zip
    unzip -q artifact.zip  -d "$name"
    rm artifact.zip
  done <<< "$ARTIFACTS"
  python3 ../.github/generate_index.py
}

build_cryptol() {
  # Although we don't include the cryptol-remote-api executables in binary
  # distributions, it is nevertheless worthwhile to build them here to ensure
  # that they are compatible with the particular submodule commits in use.
  cabal build exe:cryptol exe:cryptol-remote-api exe:cryptol-eval-server
}

bundle_files() {
  mkdir -p dist dist/{bin,deps,doc,examples,include,lib} dist/lib/isabelle
  mkdir -p dist/doc/{llvm-java-verification-with-saw,rust-verification-with-saw,saw-user-manual,isabelle}

  cp LICENSE README.md dist/

  (cd deps/cryptol-specs && git archive --prefix=cryptol-specs/ --format=tar HEAD) | (cd dist/deps && tar x)
  cp doc/pdfs/llvm-java-verification-with-saw.pdf dist/doc/llvm-java-verification-with-saw
  cp doc/pdfs/rust-verification-with-saw.pdf dist/doc/rust-verification-with-saw
  cp doc/pdfs/saw-user-manual.pdf dist/doc/saw-user-manual
  cp -r doc/llvm-java-verification-with-saw/code dist/doc/llvm-java-verification-with-saw
  cp -r doc/rust-verification-with-saw/code dist/doc/rust-verification-with-saw
  cp intTests/jars/galois.jar dist/lib
  cp -r deps/cryptol/lib/* dist/lib
  cp -r examples/* dist/examples
  cp saw-core-isabelle/README.md dist/doc/isabelle
  cp -r saw-core-isabelle/isabelle/theories dist/lib/isabelle
  cp saw-core-isabelle/isabelle/ROOT dist/lib/isabelle
}

sign() {
    # This is surrounded with `set +x; ...; set -x` to disable printing out
    # statements that could leak GPG-related secrets.
    set +x
    for f in "$@"; do
        gpg --batch --import <(echo "$SIGNING_KEY")
        fingerprint="$(gpg --list-keys | grep Galois -a1 | head -n1 | awk '{$1=$1};1')"
        echo "$fingerprint:6" | gpg --import-ownertrust
        gpg --yes --no-tty --batch --pinentry-mode loopback --default-key "$fingerprint" --detach-sign -o "$f".sig --passphrase-file <(echo "$SIGNING_PASSPHRASE") "$f"
    done
    set -x
}

zip_dist() {
  name="$1"
  dist_dir="${2:-dist}"
  cp -r "${dist_dir}" "$name"
  tar -czf "$name".tar.gz "$name"
}

zip_dist_with_solvers() {
  sname="${1}"
  # Because these binaries come from the what4-solvers repository, they
  # should be at least as portable (in terms of dynamic library
  # dependencies) as the SAW binaries.
  cp "$BIN/abc"        dist/bin/
  cp "$BIN/bitwuzla"   dist/bin/
  cp "$BIN/boolector"  dist/bin/
  cp "$BIN/cvc5"       dist/bin/
  cp "$BIN/yices"      dist/bin/
  cp "$BIN/yices-smt2" dist/bin/
  # Z3 4.8.14 has been known to nondeterministically time out with the AWSLC
  # and BLST proofs, so we include both 4.8.8 and 4.8.14 so that we can fall
  # back to 4.8.8 (a version known to work with the AWSLC and BLST proofs)
  # where necessary. See #1772.
  cp "$BIN/z3"         dist/bin/
  cp "$BIN/z3-4.8.8"   dist/bin/
  cp "$BIN/z3-4.8.14"  dist/bin/
  cp -r dist "$sname"
  tar -cvzf "$sname".tar.gz "$sname"
}

make_source_distribution() {
    # Ideally one makes source distributions with "git archive", but
    # "git archive" and submodules do not work together.
    #
    # We get a freshly checked out tree that's had all its submodules
    # cloned and checked out. Make a tarball that looks like it was
    # made with "git archive" but contains the submodules.
    #
    # Don't use -v with tar as there's some 12000 lines of output and
    # not much to be gained by collecting it, especially if something
    # goes wrong.
    #
    # Create the file in distrib/ so it doesn't try to include itself.
    #
    # Note: several of these options are almost certainly specific to
    # GNU tar. We'll accordingly be running this on Linux.
    #
    # FUTURE: instead of using "now" here, we should have a date stamp
    # for the release.
    mkdir distrib
    tar -czf distrib/"$1"-sources.tar.gz \
        --mtime=now --mode=go+rX --owner=0 --group=0 --sort=name \
        --exclude=".git" --exclude="distrib" \
        --transform="s,^./,$1/," \
        .
    mv distrib/"$1"-sources.tar.gz .
    rmdir distrib
}

output() { echo "$1=$2" >> "$GITHUB_OUTPUT"; }
saw_ver() { grep '^Version' saw.cabal | awk '{print $2}'; }
crux_ver() { grep '^version' crux-mir-comp/crux-mir-comp.cabal | awk '{print $2}'; }
set_saw_version() { output saw-version "$(saw_ver)"; }
set_files() { output changed-files "$(files_since "$1" "$2")"; }
files_since() {
  changed_since="$(git log -1 --before="@{$2}")"
  files="${changed_since:+"$(git diff-tree --no-commit-id --name-only -r "$1" | xargs)"}"
  echo "$files"
}

# Tell git to fetch a branch it might not have. By default, GH Actions
# does a depth-1 shallow clone. We want to be able to inspect the base
# of a pull request, and that means we need the clone to have that
# commit. Caution: this also needs to specify depth 1, or git forgets
# that you already requested that and pulls everything. So, don't run
# it against your own tree... in order to prevent doing this by
# accident, it won't run unless $GIT_IS_FROM_CI is nonempty.
#
# If the branch name is empty, don't do anything. This is expected
# when we aren't handling a pull request.
git_retrieve_branch() {
    local branch="$1"

    if [ -z "$GIT_IS_FROM_CI" ]; then
        echo "$0: git_retrieve_branch: GIT_IS_FROM_CI not set, bailing" 1>&2
        exit 1
    fi
    if [ -z "$branch" ]; then
        echo "$0: git_retrieve_branch: no branch"
        return 0
    fi

    # First we need to add the branch to the branch list, because it
    # most likely won't be there. If you don't do this, it fetches ok
    # but you can't see the results.
    git remote set-branches --add origin "$branch"

    # Now fetch one commit from that branch, and make it also a local
    # branch so we can refer to it directly.
    git fetch --depth 1 origin "$branch":"$branch"
}

# Check the diff of a subtree against the base reference of a pull
# request and set an output variable based on whether it's nonempty,
# the idea being that we want to run certain jobs only if there's
# something changed for them to chew on.
#
# If there is no such base reference, assume we should run the job.
#
# Also, check for diffs in the CI config, in case those changes
# affect the jobs we're trying to gate.
check_diff() {
    local baseref="$1"
    local subtree="$2"
    local varname="$3"

    case "$baseref" in
        "")
            # No ref, e.g. we are not running from a pull request
            echo "check_diff: $2: No ref to diff"
            output "$varname" true
            return 0
            ;;
        *)
            # Caution: git diff accepts -q, but ignores it. You need
            # to use --quiet.
            echo "check_diff: baseref is $baseref"
            if ! git diff --quiet -r "$baseref" -- .github; then
                echo "check_diff: $2: Diffs in .github"
                output "$varname" true
                return 0
            fi
            if git diff --quiet -r "$baseref" -- "$subtree"; then
                echo "check_diff: $2: Clean"
                output "$varname" false
            else
                echo "check_diff: $2: Has been changed"
                output "$varname" true
            fi
            ;;
    esac
}

# Check for whether the Isabelle exporter tests have changed, to see
# if we should build the exported files in Isabelle.
check_isabelle() {
    local baseref="$1"
    check_diff "$baseref" otherTests/saw-core-isabelle want-isabelle-run
}

# Check for whether the Rocq exporter tests have changed, to see
# if we should build the exported files in Rocq.
check_rocq() {
    local baseref="$1"
    check_diff "$baseref" otherTests/saw-core-rocq want-rocq-run
}

# Print either true or false if the argument $1 (the event tag from a
# GH Actions run in ci.yml) is a branch event from a stable branch
# matching the current SAW version. Branch events have the form
# "refs/heads/branch-name". Stable branches begin with "release-".
#
# The intended version matching logic is as follows:
#    branch    version
#    1.6        1.6	yes
#    1.6	1.6.1	yes
#    1.6.1	1.6	no
#    1.6.1	1.6.1	yes
#    1.6.1	1.6.2	no
#
# The idea is that if the branch has a point release version, the version
# must match it; however, if it doesn't, the version may still be a point
# release.
is_stable_branch_event() {
    # Prune the git bits from the branch version, assuming it matches
    # (if it doesn't, we'll not use this output)
    local branchver=$(echo "$1" | sed 's,^refs/heads/release-,,')

    # Get the SAW version from saw.cabal, and drop all but the first two
    # components of the version number to get the base version.
    local ver=$(saw_ver)
    local basever=$(echo "$ver" | sed 's,^\([^.]*\.[^.]*\)\..*,\1,')

    case "$1" in
        refs/heads/release-*.*.*)
            if [ "$branchver" = "$ver" ]; then
                echo true
            else
                echo "$0: wrong version: found $branchver, expected $ver" 1>&2
                echo false
            fi
        ;;
        refs/heads/release-*.*)
            if [ "$branchver" = "$basever" ]; then
                echo true
            else
                echo "$0: wrong version: found $branchver, expected $basever" 1>&2
                echo false
            fi
        ;;
        *)
            echo "$0: completely unexpected ref $1" 1>&2
            echo false
        ;;
    esac
}

# Figure out what triggered the build based on the git ref Actions
# gave us, and output the corresponding build config.
#
# Arguments:
#    $1 github.event_name
#    $2 github.ref
#    $3 $EVENT_IS_OURS (either 'true' or 'false')
#
# EVENT_IS_OURS is true if we are running in the main SAW repository
# and have access to secrets and upload permissions and such.
#
# Many of the cases fall back to issuing $3, because they should be
# done for certain event types but only in the main repo.
configure_for_event() {
    local name=$1
    local ref=$2
    local ours=$3

    local type
    local is_tag=false is_master=false is_scheduled=false
    local is_dispatch=false is_pr=false is_stable=false

    # There are six ways the build can be triggered; these cases
    # correspond to the dispatch entries in the "on" section of
    # ci.yml.
    #
    # Exactly one these of six cases should match.
    case "$name" in
        workflow_dispatch)
            type=dispatch
            is_dispatch=true
            ;;
        schedule)
            type=scheduled
            is_scheduled=true
            ;;
        pull_request)
            type=pr
            is_pr=true
            ;;
        push)
            case "$ref" in
                refs/tags/*)
                    type=tag
                    is_tag=true
                    ;;
                refs/heads/master)
                    type=master
                    is_master=true
                    ;;
                *)
                    if [ $(is_stable_branch_event "$ref") = true ]; then
                        type=stable
                        is_stable=true
                    else
                        type=unknown
                    fi
                    ;;
            esac
            ;;
        *)
            type=unknown
            ;;
    esac

    # output the type string
    output event-type $type

    # boolean outputs characterizing the build we're doing
    output event-is-tag $is_tag
    output event-is-master $is_master
    output event-is-stable-branch $is_stable
    output event-is-scheduled $is_scheduled
    output event-is-dispatch $is_dispatch
    output event-is-pr $is_pr

    # boolean outputs characterizing what we want to do in this build

    # Whether we want to publish the docs we build. This should
    # happen for `master` and for tagged releases, and not
    # otherwise. Also avoid running in forks. Note: this
    # specifically does not publish docs for untagged changes
    # merged to a stable branch. It is not immediately clear if
    # that's what we want, but it's what we've been doing.
    case $type in
        tag|master)
            output want-deploy-docs $ours
            ;;
        *)
            output want-deploy-docs false
            ;;
    esac

    # Whether to sign binaries.
    output want-signing $ours

    # Whether to notarize MacOS binaries.
    #
    # Note that Apple's documentation suggests that you
    # shouldn't notarize more than 75 times in one day
    # (https://developer.apple.com/documentation/security/customizing-the-notarization-workflow#Avoid-long-notarization-response-times-and-size-limits),
    # so as a precaution, we only perform this step for
    # scheduled events, workflow dispatches, or releases (and
    # not in pull requests or on merges to master).
    #
    # Use of this should also check want-signing.
    case $type in
        tag|stable|scheduled|dispatch)
            output want-apple-notarization true
            ;;
        *)
            output want-apple-notarization false
            ;;
    esac

    # Whether to build the Docker images.
    #
    # Do this only on scheduled runs, stable branch merges, and
    # explicit dispatch, and only when we have upload permission.
    #
    # Docker images produced by explicit dispatch aren't
    # uploaded; the explicit dispatch should be used to test the
    # Docker builds when that's needed, which is not often.
    case $type in
        stable|scheduled|dispatch)
            output want-docker-images $ours
            ;;
        *)
            output want-docker-images false
            ;;
    esac

    # Whether to test with coverage reporting. We do this on all
    # pull requests, but only for the main repo because
    # uploading the results needs permissions.
    case $type in
        pr)
            output want-coverage $ours
            ;;
        *)
            output want-coverage false
            ;;
    esac

    # Whether to build and upload a source archive. This is only
    # for tagged releases. (It seems reasonable that people who
    # want a release might want to download the source for the
    # release. Otherwise they'll presumably clone the repo.)
    # Restrict to the main repo because the upload requires
    # permission; also it isn't a useful thing to do in forks.
    case $type in
        tag)
            output want-source-archive $ours
            ;;
        *)
            output want-source-archive false
            ;;
    esac

    # other config outputs
    case $type in
        stable)
            output retention-days 90
            ;;
        *)
            output retention-days 5
            ;;
    esac
}


COMMAND="$1"
shift

"$COMMAND" "$@"
