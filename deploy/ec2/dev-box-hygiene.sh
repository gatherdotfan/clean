#!/usr/bin/env bash
# List each directory directly under ~/w and ~/scratch as a tab-separated row.
# GNU du reports allocated bytes and the latest mtime anywhere in each tree.
# The displayed main_ref is local: prefer the last observed origin/main, then main.
set -eu
export LC_ALL=C TZ=UTC GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_ALLOW_PROTOCOL=''
shopt -s nullglob dotglob

printf 'path\tallocated_bytes\tlast_modified_utc\tbranch\tlast_commit\tmain_ref\tin_main\n'
status=0
for root in "$HOME/w" "$HOME/scratch"; do
  [[ -d "$root" ]] || continue
  if [[ ! -r "$root" || ! -x "$root" ]]; then
    echo "cannot list $root" >&2
    status=1
    continue
  fi
  for dir in "$root"/*; do
    [[ -d "$dir" && ! -L "$dir" ]] || continue
    if usage=$(du -s --block-size=1 --time --time-style=+%Y-%m-%dT%H:%M:%SZ -- "$dir"); then
      IFS=$'\t' read -r bytes modified _ <<<"$usage"
    else
      bytes=unknown
      modified=unknown
      status=1
    fi

    branch=- commit=- ref=- included=-
    if [[ -e "$dir/.git" ]]; then
      # Address this directory explicitly so a surrounding checkout cannot supply HEAD.
      gitdir=(git --git-dir="$dir/.git")
      if branch=$("${gitdir[@]}" symbolic-ref -q HEAD); then
        branch=${branch#refs/heads/}
      else
        branch='(detached)'
      fi
      if ! commit=$("${gitdir[@]}" rev-parse --verify -q 'HEAD^{commit}'); then
        commit=-
        [[ $branch != '(detached)' ]] || branch=unknown
      fi
      included=unknown
      if main=$("${gitdir[@]}" rev-parse --verify -q 'refs/remotes/origin/main^{commit}'); then
        ref=origin/main
      elif main=$("${gitdir[@]}" rev-parse --verify -q 'refs/heads/main^{commit}'); then
        ref=main
      fi
      if [[ $commit != - && $ref != - ]]; then
        if "${gitdir[@]}" merge-base --is-ancestor "$commit" "$main"; then
          included=yes
        elif [[ $? -eq 1 && $("${gitdir[@]}" rev-parse --is-shallow-repository) == false ]]; then
          included=no
        fi
      fi
    fi
    path=${dir#"$HOME/"}
    # Keep one physical row per path, including unusual filesystem names.
    path=${path//\\/\\\\}
    path=${path//$'\t'/\\t}
    path=${path//$'\r'/\\r}
    path=${path//$'\n'/\\n}
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$path" "$bytes" "$modified" "$branch" "$commit" "$ref" "$included"
  done
done
exit "$status"
