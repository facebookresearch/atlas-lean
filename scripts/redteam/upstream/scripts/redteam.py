#!/usr/bin/env python3
"""Work queue, claims and scoreboard for /redteam (mathlib-quality).

  next      rank the ATLAS files a hunt should take next
  claim     acquire | renew | release a claim: file claims live under
            refs/atlas-redteam-claims/redteam/<path>; branch/<pr> claims a PR branch
  finding   record a finding, or a change to one (validated; a win needs its evidence)
  audit     record a finished file audit (every declaration needs all eight verdicts)
  sync      mark findings landed or rejected once their PRs merge or close
  whoami    this agent's id: its PRs carry it, so each agent tends and counts only its own
  astra     ask gpt-6-astra through the Codex CLI, for machines without the chatgpt-math MCP
  tally     the scoreboard: wins, losses, landed fixes, coverage, recurring patterns

The ledger is a directory: $REDTEAM_LEDGER, else ~/.atlas-redteam. Each agent appends
only to its own findings/<owner>.jsonl, audits/<owner>.jsonl and reviews/<owner>.jsonl,
so a ledger shared through git never conflicts. If the directory is a git clone with a remote, reads pull
first and writes are committed and pushed.

Exit codes: 0 done; 1 refused (claim held by another agent, or a record failed
validation, with the reason on stderr); 2 error.
"""
import argparse
import datetime
import fcntl
import glob
import json
import os
import re
import secrets
import socket
import subprocess
import sys
import tempfile
import time
import uuid

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import review_site  # noqa: E402  - checks an audit's yes as `review_site.py post` will, so none waits on a refusal

CATEGORIES = ["correctness", "generality", "reuse", "proof", "naming", "api", "docs", "hygiene"]
SEVERITIES = ["CRITICAL", "MAJOR", "MINOR", "NIT"]
STATUSES = ["suspected", "confirmed", "refuted", "pr-open", "landed", "superseded", "rejected",
            "needs-human"]
RUBRICS = ["correctness", "reuse", "scope", "attribution", "api-design", "generality",
           "placement", "naming", "documentation", "proof-quality", "none"]
WIN = {"CRITICAL", "MAJOR"}
LIVE = {"confirmed", "pr-open", "landed", "superseded"}   # confirmed and not since overturned
REPO_SLUG = "facebookresearch/atlas-lean"
SOURCE_ROOTS = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains")
SOURCE_GLOBS = tuple(root + "/*.lean" for root in SOURCE_ROOTS)
CLAIM_NAMESPACE = "refs/atlas-redteam-claims/"
CLAIM_PREFIX = CLAIM_NAMESPACE + "redteam/"
SKEW = 60
#: Reads the standard reviews on the Tau Ceti review site, and posts the red team's (R6 step 10).
REVIEW_SITE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "review_site.py")
# A model's family, not the model: "GPT-6", "Opus 5", "Claude" (as scripts/review_site.py, which refuses them too).
FAMILY = re.compile(r"^(gpt|claude|opus|sonnet|haiku|fable|gemini|codex)[-\s]?(\d+(\.\d+)?)?$", re.I)
#: The decisions an entry of an audit's yes makes on the declaration's standard review, and the keys of an entry of
#: each: approve the text the site shows (the value is its version), write the first one (the text), or edit it (the
#: parent version, with a note, what it drops and why, and the whole new text).
ENTRY_KEYS = {"approve": {"cells", "approve"}, "write": {"cells", "write"},
              "edit": {"cells", "edit", "note", "dropped", "text"}}
#: Why `reviews` drops the yeses of an audit recorded before 0.82.0, which were reasons.
OLD_FORM = "the site takes standard-review approvals now"
#: The audit's categories whose findings one of the site's eight checks covers, and the checks: while such a finding
#: stands against a declaration that check fails, and the red team leaves no no, so the declaration gets no review.
COVERED = {"correctness": "object, convention, edge-cases, junk, vacuous and choice", "generality": "generality",
           "naming": "naming", "docs": "naming"}
#: Why `yes` takes no new decision for a declaration of the audit that is not waiting for a re-review, by its state.
NOT_WAITING = {"posted": "its review was posted already", "left out": "the site has no page for it",
               "dropped": "its review was dropped", None: "its decision waits to be posted, not for a re-review"}

# git grep takes POSIX ERE, so no \s or \b there.
ERE_DEF = (r"^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|public|noncomputable|partial|"
           r"unsafe|nonrec|scoped|local)[[:space:]]+)*(def|abbrev|structure|class|inductive|opaque|"
           r"irreducible_def)[[:space:]]")
ERE_IMPORT = r"^(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?(" + "|".join(SOURCE_ROOTS) + r")\."


def die(msg, code=2):
    print(msg, file=sys.stderr)
    sys.exit(code)


def run(cmd, cwd=None, check=True, env=None):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env=env)
    if check and r.returncode != 0:
        die("command failed: %s\n%s" % (" ".join(cmd), r.stderr.strip()))
    return r


def now():
    return int(time.time())


def iso(t=None):
    return datetime.datetime.fromtimestamp(t if t is not None else now(), datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# --- ledger ---------------------------------------------------------------------------

def ledger_dir():
    d = os.path.expanduser(os.environ.get("REDTEAM_LEDGER", "~/.atlas-redteam"))
    for sub in ("findings", "audits", "checkpoints", "reviews"):
        os.makedirs(os.path.join(d, sub), exist_ok=True)
    return d


def is_git(d):
    return os.path.isdir(os.path.join(d, ".git")) and run(["git", "remote"], cwd=d, check=False).stdout.strip()


def ledger_endpoint(d):
    """Shared writes are opt-in and must use the same, explicitly named endpoint as reads."""
    endpoint = os.environ.get("REDTEAM_LEDGER_ENDPOINT")
    if not is_git(d):
        if endpoint:
            die("REDTEAM_LEDGER_ENDPOINT requires a dedicated private ledger clone")
        return None
    urls = [run(["git", "remote", "get-url", *flags, "--all", "origin"], cwd=d).stdout.splitlines()
            for flags in ([], ["--push"])]
    if not endpoint or any(values != [endpoint] for values in urls):
        die("explicitly set REDTEAM_LEDGER_ENDPOINT to the authorised private ledger's identical fetch/push URL")
    branch = run(["git", "symbolic-ref", "HEAD"], cwd=d).stdout.strip()
    return endpoint, branch


def pull(d):
    target = ledger_endpoint(d)
    if not target:
        return
    endpoint, branch = target
    run(["git", "fetch", "-q", "--no-tags", "--", endpoint, branch], cwd=d)
    r = run(["git", "merge-base", "--is-ancestor", "HEAD", "FETCH_HEAD"], cwd=d, check=False)
    if r.returncode:
        die("private ledger has unpublished or divergent commits; reconcile before running another round")
    run(["git", "merge", "-q", "--ff-only", "FETCH_HEAD"], cwd=d)


def push(d, msg):
    target = ledger_endpoint(d)
    if not target:
        return
    endpoint, branch = target
    entries = sorted(os.path.relpath(path, d) for sub in ("findings", "audits", "checkpoints", "reviews")
                     for path in glob.glob(os.path.join(d, sub, "*.jsonl")))
    if not entries:
        return
    run(["git", "add", "--", *entries], cwd=d)
    if not run(["git", "diff", "--cached", "--quiet", "--", *entries], cwd=d, check=False).returncode:
        return
    run(["git", "commit", "-q", "-m", msg, "--only", "--", *entries], cwd=d)
    r = run(["git", "push", "-q", "--", endpoint, "HEAD:" + branch], cwd=d, check=False)
    if r.returncode:
        die("private ledger update remains local; inspect and reconcile it before resuming.\n" + r.stderr)


def owner_id(repo):
    o = os.environ.get("REDTEAM_OWNER")
    if o:
        return o
    path = os.path.join(repo, ".mathlib-quality", "redteam-owner")
    if os.path.exists(path):
        return open(path).read().strip()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    o = str(uuid.uuid4())
    with open(path, "w") as f:
        f.write(o + "\n")
    return o


def read_jsonl(d, sub):
    rows = []
    for path in sorted(glob.glob(os.path.join(d, sub, "*.jsonl"))):
        with open(path) as f:
            for line in f:
                line = line.strip()
                if line:
                    try:
                        rows.append(json.loads(line))
                    except ValueError:
                        print("warning: unreadable line in %s" % path, file=sys.stderr)
    return rows


def append(d, sub, owner, row):
    if isinstance(row.get("id"), str) and sub == "findings":
        row = dict(row, event_ns=time.time_ns())
    with open(os.path.join(d, sub, owner + ".jsonl"), "a") as f:
        f.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")


def findings(d):
    """Fold the finding events into one record per id; a later event's fields win."""
    out = {}
    for row in sorted(read_jsonl(d, "findings"), key=lambda r: (r.get("at", ""), r.get("event_ns", 0))):
        out.setdefault(row["id"], {}).update(row)
    return out


def topic(f):
    """The PR a queued finding would ship in: a CRITICAL alone; nits and hygiene in the file's
    chore PR; otherwise one file and one category."""
    if f["severity"] == "CRITICAL":
        return (f["file"], "critical", f["id"])
    if f["severity"] == "NIT" or f["category"] == "hygiene":
        return (f["file"], "chore")
    return (f["file"], f["category"])


def cell_ids(v):
    """A matrix cell: "ok", "F:<id>", "F:<id>,<id>", or a list of "F:<id>" strings."""
    if v == "ok":
        return []
    items = v if isinstance(v, list) else [v]
    ids = []
    for item in items:
        if not (isinstance(item, str) and item.startswith("F:")):
            return None
        ids += [x.strip() for x in item[2:].split(",") if x.strip()]
    return ids or None


# --- validation -------------------------------------------------------------------------

def problems(f):
    p = []
    for k in ("id", "file", "decl", "category", "severity", "status", "claim", "pattern", "rubric"):
        if not f.get(k):
            p.append("missing field '%s'" % k)
    if f.get("category") not in CATEGORIES:
        p.append("category must be one of %s" % ", ".join(CATEGORIES))
    if f.get("severity") not in SEVERITIES:
        p.append("severity must be one of %s" % ", ".join(SEVERITIES))
    if f.get("status") not in STATUSES:
        p.append("status must be one of %s" % ", ".join(STATUSES))
    if f.get("rubric") not in RUBRICS:
        p.append("rubric must be one of %s" % ", ".join(RUBRICS))
    if f.get("pattern") and not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", f["pattern"]):
        p.append("pattern must be a kebab-case slug naming the kind of error")
    if f.get("status") in LIVE and f.get("severity") in WIN:
        ev = f.get("evidence") or {}
        results = ("compiles", "fails-as-expected") + (
            () if f.get("category") in ("correctness", "reuse", "generality") else ("measured",))
        if not ev.get("lean") or ev.get("result") not in results:
            p.append("a %s %s finding counts only with evidence.lean (the probe or measurement) and "
                     "evidence.result in %s" % (f.get("severity"), f.get("category"), "|".join(results)))
        a = f.get("astra") or {}
        if a.get("model") not in ("gpt-6-astra", "gpt-6.2-sol"):
            p.append("a serious finding needs the exact configured reviewer in astra.model")
        if a.get("verdict") not in ("agrees", "disagrees", "unsure") or not a.get("summary"):
            p.append("a %s finding needs astra.verdict (agrees|disagrees|unsure) and astra.summary"
                     % f.get("severity"))
        elif a["verdict"] != "agrees" and not f.get("resolution"):
            p.append("Astra did not agree: add 'resolution' saying why the Lean evidence stands")
    if f.get("status") in ("pr-open", "landed") and not f.get("pr"):
        p.append("status %s needs the PR number" % f.get("status"))
    if f.get("status") in ("refuted", "rejected", "superseded", "needs-human") and not f.get("resolution"):
        p.append("status %s needs 'resolution': what happened, with a link (for needs-human: what a "
                 "human must decide)" % f.get("status"))
    return p


def require_audit_checkout(repo, revision):
    if pinned_revision(repo, "HEAD") != revision or git_lines(repo, ["status", "--porcelain", "--untracked-files=normal"]):
        die("audit needs a clean checkout at pinned revision " + revision, 1)


def audit_inventory(repo, revision, path):
    """Read declaration ranges from Lake's verified build of the pinned module."""
    if not isinstance(path, str) or not path.startswith(tuple(r + "/" for r in SOURCE_ROOTS)) \
            or not path.endswith(".lean"):
        die("expected an ATLAS source path", 1)
    require_audit_checkout(repo, revision)
    spec = revision + ":" + path
    source = run(["git", "rev-parse", "--verify", spec], cwd=repo, check=False)
    if source.returncode or not os.path.isfile(os.path.join(repo, path)):
        die("%s is not checked out at %s" % (path, revision), 1)
    blob = source.stdout.strip()
    module = path[:-5].replace("/", ".")
    helper = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "inventory.lean"))
    env = {key: value for key, value in os.environ.items()
           if key not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "ELAN_TOOLCHAIN")}
    env["LAKE_ARTIFACT_CACHE"] = "false"
    with tempfile.TemporaryDirectory(prefix="atlas-redteam-inventory-") as tmp:
        output = os.path.join(tmp, "inventory.json")
        try:
            with open(os.path.join(repo, "lean-toolchain"), encoding="utf-8") as pin:
                version = pin.read().strip().rsplit(":", 1)[-1].removeprefix("v")
            with open(os.path.join(repo, "lake-manifest.json"), encoding="utf-8") as pin:
                manifest = json.load(pin)
            if os.path.lexists(os.path.join(repo, manifest["lakeDir"], "package-overrides.json")):
                raise ValueError("Lake package overrides are not allowed in an audit checkout")
            for package in manifest["packages"]:
                checkout = os.path.join(repo, manifest["packagesDir"], package["name"])
                if package["type"] != "git" or not os.path.lexists(os.path.join(checkout, ".git")):
                    raise ValueError("prepare the manifest-pinned dependency " + package["name"])
                require_audit_checkout(checkout, package["rev"])
            actual = run(["lake", "env", "lean", "--short-version"], cwd=repo, env=env, check=False)
            if actual.returncode or actual.stdout.strip() != version:
                raise ValueError("Lake did not select the pinned Lean toolchain " + version)
            build = run(["lake", "--no-cache", "--rehash", "--json", "query", "+" + module + ":olean"],
                        cwd=repo, env=env, check=False)
            if build.returncode:
                raise ValueError((build.stderr + build.stdout).strip())
            artifact = json.loads(build.stdout)
            result = run(["lake", "env", "lean", "--run", helper, module, artifact, output],
                         cwd=repo, env=env, check=False)
            if result.returncode:
                raise ValueError((result.stderr + result.stdout).strip())
            with open(output, encoding="utf-8") as result_file:
                keys = json.load(result_file)
        except (KeyError, OSError, TypeError, ValueError) as e:
            die("Lean could not verify the inventory of %s at %s: %s" % (path, revision, e), 1)
    require_audit_checkout(repo, revision)
    if not isinstance(keys, list) or not all(isinstance(key, str) and re.search(r"@L[1-9]\d*$", key)
                                              for key in keys) or len(set(keys)) != len(keys):
        die("invalid or ambiguous Lean inventory for " + path, 1)
    return blob, sorted(keys)


def pinned_revision(repo, ref):
    return git_lines(repo, ["rev-parse", "--verify", "--end-of-options", ref + "^{commit}"])[0]


def cmd_inventory(a):
    revision = pinned_revision(a.repo, a.ref)
    blob, keys = audit_inventory(a.repo, revision, a.file)
    print(json.dumps({"file": a.file, "main": revision, "blob": blob,
                      "matrix": {key: {} for key in ["(file)", *keys]}}, ensure_ascii=False, indent=2))


# --- next -------------------------------------------------------------------------------

def git_lines(repo, args):
    return run(["git"] + args, cwd=repo).stdout.splitlines()


def lease_expired(record, at):
    expires = record.get("expires_at")
    return type(expires) is int and expires + SKEW < at


def claim_record(repo, ref):
    try:
        record = json.loads(run(["git", "log", "-1", "--format=%B", ref], cwd=repo).stdout)
    except ValueError:
        return {}
    return record if isinstance(record, dict) else {}


def active_claims(remote, files):
    """Read lease bodies from a remote snapshot without touching remote refs."""
    with tempfile.TemporaryDirectory(prefix="atlas-redteam-claims-") as snapshot:
        run(["git", "init", "-q", "--bare", snapshot])
        r = run(["git", "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--", remote,
                 "+" + CLAIM_PREFIX + "*:" + CLAIM_PREFIX + "*"], cwd=snapshot, check=False)
        if r.returncode != 0:
            die("claim snapshot failed; stop the round.\n" + r.stderr)
        refs = git_lines(snapshot, ["for-each-ref", "--format=%(refname)", CLAIM_PREFIX])
        at = now()
        return {ref[len(CLAIM_PREFIX):] for ref in refs if ref[len(CLAIM_PREFIX):] in files
                and not lease_expired(claim_record(snapshot, ref), at)}


def pr_files_from_git(pr):
    """Use GitHub's exact merge base and Git trees when the file connection is unavailable."""
    base, head = pr["baseRefOid"], pr["headRefOid"]

    def sha(value):
        if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{40}", value):
            raise ValueError("missing or invalid commit SHA")
        return value

    def checked(args, cwd=None):
        result = run(args, cwd=cwd, check=False)
        if result.returncode:
            raise ValueError(result.stderr.strip() or "comparison command failed")
        return result.stdout

    comparison = json.loads(checked(["gh", "api", "repos/%s/compare/%s...%s?per_page=1" % (
        REPO_SLUG, sha(base), sha(head))]))
    merge_base = sha(comparison["merge_base_commit"]["sha"])
    if comparison["base_commit"]["sha"] != base:
        raise ValueError("comparison did not return the requested base")
    with tempfile.TemporaryDirectory(prefix="atlas-redteam-pr-diff-") as tmp:
        checked(["git", "init", "-q", "--bare", tmp])
        checked(["git", "remote", "add", "origin", "https://github.com/" + REPO_SLUG + ".git"], tmp)
        checked(["git", "config", "remote.origin.promisor", "true"], tmp)
        checked(["git", "config", "remote.origin.partialclonefilter", "blob:none"], tmp)
        checked(["git", "fetch", "-q", "--no-tags", "--depth=1", "--filter=blob:none", "origin",
                 *sorted({merge_base, head})], tmp)
        paths = checked(["git", "diff", "--no-ext-diff", "--no-renames", "--name-only", "-z",
                         merge_base, head, "--", *SOURCE_ROOTS], tmp)
    return set(paths.split("\0")) - {""}


def open_pr_files():
    """Enumerate open PRs and all of their files, or refuse to rank any candidates."""
    file_fields = "totalCount pageInfo { hasNextPage endCursor } nodes { path }"

    def pages(declaration, select, fields, variables, connection):
        query = ("query($endCursor: String" + declaration + ") { repository(owner: \"facebookresearch\", "
                 "name: \"atlas-lean\") { " + select + fields + " } } }")
        cursor, cursors, nodes = None, set(), []
        total = None
        while True:
            args = ["gh", "api", "graphql", "-f", "query=" + query, *variables]
            if cursor is not None:
                args += ["-f", "endCursor=" + cursor]
            r = run(args, check=False)
            if r.returncode:
                raise ValueError(r.stderr.strip() or "GitHub query failed")
            result = json.loads(r.stdout)
            if result.get("errors"):
                raise ValueError("GraphQL returned errors")
            page = connection(result["data"]["repository"])
            seen_count = page["totalCount"]
            if total is not None and total != seen_count:
                raise ValueError("the open PR or file count changed during enumeration")
            total = seen_count
            nodes.extend(page["nodes"])
            info = page["pageInfo"]
            if not info["hasNextPage"]:
                if len(nodes) != total:
                    raise ValueError("enumeration ended before all results were read")
                return nodes
            cursor = info["endCursor"]
            if not cursor or cursor in cursors:
                raise ValueError("pagination cursor is missing or repeated")
            cursors.add(cursor)

    def files_for_pr(pr):
        number = pr["number"]
        expected = (pr["baseRefOid"], pr["headRefOid"])

        def same_revision(current):
            if (current["baseRefOid"], current["headRefOid"]) != expected:
                raise ValueError("base or head changed during file enumeration")

        def file_page(repo):
            current = repo["pullRequest"]
            same_revision(current)
            return current["files"]

        try:
            files = pr["files"]
            if files is None:
                paths = pr_files_from_git(pr)
                response = run(["gh", "api", "repos/%s/pulls/%d" % (REPO_SLUG, number)], check=False)
                if response.returncode:
                    raise ValueError(response.stderr.strip() or "could not recheck PR revision")
                current = json.loads(response.stdout)
                same_revision({"baseRefOid": current["base"]["sha"], "headRefOid": current["head"]["sha"]})
                if current["state"] != "open":
                    raise ValueError("PR state changed during comparison")
                return paths
            if files["pageInfo"]["hasNextPage"]:
                nodes = pages(", $number: Int!", "pullRequest(number: $number) { baseRefOid headRefOid "
                              "files(first: 100, after: $endCursor) { ", file_fields + " }",
                              ["-F", "number=%d" % number], file_page)
            else:
                nodes = files["nodes"]
            paths = {node["path"] for node in nodes}
            if len(paths) != files["totalCount"]:
                raise ValueError("incomplete changed-file list")
            return paths
        except (KeyError, TypeError, ValueError, OSError) as e:
            raise ValueError("PR #%d: %s" % (number, e)) from e

    try:
        prs = pages("", "pullRequests(first: 100, states: OPEN, after: $endCursor, "
                    "orderBy: {field: CREATED_AT, direction: ASC}) { ",
                    "totalCount pageInfo { hasNextPage endCursor } nodes { number baseRefOid headRefOid "
                    "files(first: 20) { " + file_fields + " } }", [], lambda repo: repo["pullRequests"])
        if len({p["number"] for p in prs}) != len(prs):
            raise ValueError("duplicate PRs in enumeration")
        busy = set()
        for pr in prs:
            busy.update(files_for_pr(pr))
        return busy
    except (KeyError, TypeError, ValueError) as e:
        die("open PR file coverage is incomplete; stop the round: %s" % e)


def cmd_next(a):
    repo, d = a.repo, ledger_dir()
    pull(d)
    files = {}
    for line in git_lines(repo, ["ls-tree", "-r", "-l", a.ref, "--", *SOURCE_ROOTS]):
        meta, path = line.split("\t", 1)
        if not path.endswith(".lean") or (a.under and not path.startswith(a.under)):
            continue
        _, _, oid, size = meta.split()
        files[path] = {"blob": oid, "size": int(size), "defs": 0, "importers": 0}
    for line in run(["git", "grep", "-h", "-E", ERE_IMPORT, a.ref, "--", *SOURCE_GLOBS],
                    cwd=repo, check=False).stdout.splitlines():
        mod = re.sub(r"^.*import\s+(?:all\s+)?", "", line).split()[0]
        path = mod.replace(".", "/") + ".lean"
        if path in files:
            files[path]["importers"] += 1
    for line in run(["git", "grep", "-c", "-E", ERE_DEF, a.ref, "--", *SOURCE_GLOBS],
                    cwd=repo, check=False).stdout.splitlines():
        _, path, n = line.rsplit(":", 2) if line.count(":") >= 2 else ("", "", "0")
        if path in files:
            files[path]["defs"] = int(n)
    audited = {}
    for row in sorted(read_jsonl(d, "audits"), key=lambda r: r.get("audited_at", "")):
        audited[row["file"]] = row
    busy, claimed = set(), set()
    if not a.offline:
        busy = open_pr_files()
        claimed = active_claims(a.remote, files)
    suspected = {}
    for f in findings(d).values():
        if f.get("status") == "suspected":
            suspected.setdefault(f["file"], []).append(f["id"])
    cutoff = now() - a.cooloff_days * 86400
    ranked = []
    for path, f in files.items():
        if path in busy or path in claimed:
            continue
        prev = audited.get(path)
        if path in suspected:
            tier, why = 0, "suspected: " + ", ".join(suspected[path])
        elif prev is None:
            tier, why = 1, "never audited"
        else:
            t = datetime.datetime.strptime(prev["audited_at"], "%Y-%m-%dT%H:%M:%SZ").replace(
                tzinfo=datetime.timezone.utc).timestamp()
            if t > cutoff or prev.get("blob") == f["blob"]:
                continue
            tier, why = 2, "changed since its audit on %s" % prev["audited_at"][:10]
        score = 3 * f["defs"] + f["importers"] + min(f["size"] // 4000, 5)
        ranked.append((tier, -score, path, f, why))
    ranked.sort()
    if a.json:
        print(json.dumps([dict(file=p, tier=t, score=-s, why=w, **f) for t, s, p, f, w in ranked[:a.limit]], indent=1))
        return
    total = len(files)
    done = sum(1 for p in files if p in audited)
    print("%d of %d files audited; %d candidates%s" % (
        done, total, len(ranked), "" if a.offline else " (%d in open PRs, %d claimed, skipped)" % (
            len(busy & set(files)), len(claimed & set(files)))))
    for t, s, p, f, w in ranked[:a.limit]:
        print("%4d  %-3s defs %-3d importers %-3d %4d KB  %s  (%s)" % (
            -s, ("sus", "new", "re")[t], f["defs"], f["importers"], f["size"] // 1024, p, w))


# --- claim ------------------------------------------------------------------------------

def claims_git(d):
    g = os.path.join(d, "claims.git")
    if not os.path.isdir(g):
        run(["git", "init", "-q", "--bare", g])
    return g


def lease(g, key, owner, ttl, observed):
    body = {"schema": "tauceti-claim/v1", "owner": owner, "host": socket.gethostname(),
            "pid": os.getpid(), "acquired_at": now(), "expires_at": now() + ttl,
            "resource": key, "observed_branch_oid": observed}
    tree = run(["git", "hash-object", "-t", "tree", "-w", "--stdin"], cwd=g).stdout.strip()
    env = dict(os.environ, GIT_AUTHOR_NAME=owner, GIT_AUTHOR_EMAIL="redteam@invalid",
               GIT_COMMITTER_NAME=owner, GIT_COMMITTER_EMAIL="redteam@invalid")
    return run(["git", "commit-tree", tree, "-m", json.dumps(body, sort_keys=True)], cwd=g, env=env).stdout.strip()


def cmd_claim(a):
    d = ledger_dir()
    g = claims_git(d)
    owner = owner_id(a.repo)
    key = a.file if re.fullmatch(r"branch/\d+", a.file) else "redteam/" + a.file
    ref = CLAIM_NAMESPACE + key
    r = run(["git", "ls-remote", a.remote, ref], check=False)
    if r.returncode != 0:
        die("git ls-remote failed; the claim state is unknown.\n" + r.stderr)
    cur = r.stdout.split()[0] if r.stdout.strip() else ""
    held = {}
    if cur:
        if run(["git", "fetch", "-q", a.remote, ref], cwd=g, check=False).returncode != 0:
            die("could not fetch the current lease on %s" % ref)
        held = claim_record(g, cur)
    if not isinstance(held, dict):
        die("invalid lease on %s; have the claim operator inspect it" % ref)
    mine = held.get("owner") == owner
    expired = lease_expired(held, now())
    if a.action == "release":
        if not cur:
            print("released (no claim was held)")
            return
        if not mine:
            die("not released: %s holds it" % held.get("owner"), 1)
        r = run(["git", "push", "-q", "--force-with-lease=%s:%s" % (ref, cur), a.remote, ":" + ref], cwd=g, check=False)
        if r.returncode != 0:
            die("release lost a race; the claim moved.\n" + r.stderr, 1)
        print("released %s" % key)
        return
    if cur and not mine and not expired:
        die("held by %s until %s" % (held.get("owner"), iso(held.get("expires_at", 0))), 1)
    if a.action == "renew" and not mine:
        die("cannot renew: %s" % ("the claim is gone" if not cur else "held by %s" % held.get("owner")), 1)
    observed = (held["observed_branch_oid"] if cur and mine and not expired and held.get("observed_branch_oid")
                else pinned_revision(a.repo, a.ref))
    new = lease(g, key, owner, a.ttl, observed)
    r = run(["git", "push", "-q", "--force-with-lease=%s:%s" % (ref, cur), a.remote, "%s:%s" % (new, ref)], cwd=g, check=False)
    if r.returncode != 0:
        die("lost the race for %s; someone else moved the claim first" % key, 1)
    print("%s %s until %s (owner %s)" % ("renewed" if mine else "acquired", key, iso(now() + a.ttl), owner))


# --- finding / audit --------------------------------------------------------------------

def load_arg_json(s):
    if s.startswith("@"):
        with open(s[1:]) as f:
            s = f.read()
    try:
        return json.loads(s)
    except ValueError as e:
        die("not JSON: %s" % e)


def cmd_finding(a):
    d = ledger_dir()
    pull(d)
    owner = owner_id(a.repo)
    row = load_arg_json(a.json)
    known = findings(d)
    if not row.get("id"):
        row["id"] = "RT-%s-%s" % (datetime.date.today().strftime("%Y%m%d"), secrets.token_hex(3))
    previous = known.get(row["id"], {})
    if previous and previous.get("owner") != owner:
        die("only the finding owner may update %s" % row["id"], 1)
    if {"owner", "pr", "pr_head"} & row.keys() or row.get("status") in ("pr-open", "landed"):
        die("finding ownership is fixed; use track-pr and sync for PR transitions", 1)
    merged = dict(previous)
    merged.update(row)
    bad = problems(merged)
    if bad:
        die("finding %s not recorded:\n  - %s" % (row["id"], "\n  - ".join(bad)), 1)
    row["at"] = iso()
    row["owner"] = owner
    append(d, "findings", owner, row)
    push(d, "redteam: %s %s" % (row["id"], merged["status"]))
    print(row["id"])


def require_audit_claim(a, d, path, owner, revision):
    ref = CLAIM_PREFIX + path
    rows = run(["git", "ls-remote", "--", a.remote, ref]).stdout.splitlines()
    matches = [line.split("\t", 1)[0] for line in rows if line.endswith("\t" + ref)]
    if not matches:
        die("claim the file before saving coverage", 1)
    g = claims_git(d)
    run(["git", "fetch", "-q", "--", a.remote, ref], cwd=g)
    current = git_lines(g, ["rev-parse", "FETCH_HEAD"])[0]
    if matches != [current]:
        die("claim moved during validation; stop and check ownership", 1)
    held = claim_record(g, current)
    expires = held.get("expires_at")
    if held.get("owner") != owner or type(expires) is not int or expires <= now():
        die("only the current, unexpired claimant may save coverage", 1)
    if held.get("observed_branch_oid") != revision:
        die("the claim is pinned to a different revision", 1)
    return current


def cmd_checkpoint(a):
    """A partial audit receipt is not coverage and does not affect `next`."""
    d = ledger_dir()
    pull(d)
    revision = pinned_revision(a.repo, a.ref)
    rows = [row for row in read_jsonl(d, "checkpoints") if row["main"] == revision]
    if a.action == "load":
        rows = [row for row in rows if row["file"] == a.value]
        print(json.dumps(max(rows, key=lambda row: row.get("sequence", 0)) if rows else None, ensure_ascii=False))
        return
    row = load_arg_json(a.value)
    path, matrix = row.get("file"), row.get("matrix")
    if not isinstance(matrix, dict):
        die("checkpoint needs a partial matrix", 1)
    blob, keys = audit_inventory(a.repo, revision, path)
    if set(matrix) - {"(file)", *keys} or row.get("main") != revision or row.get("blob") != blob:
        die("checkpoint rows must come from the pinned inventory", 1)
    known = findings(d)
    for decl, cells in matrix.items():
        if not isinstance(cells, dict):
            die("invalid checkpoint cells for " + decl, 1)
        for category, value in cells.items():
            ids = cell_ids(value)
            if category not in CATEGORIES or ids is None or any(i not in known for i in ids):
                die("invalid checkpoint verdict at " + decl + "/" + category, 1)
    owner = owner_id(a.repo)
    require_audit_claim(a, d, path, owner, revision)
    sequence = 1 + max((row.get("sequence", 0) for row in rows if row["file"] == path), default=0)
    append(d, "checkpoints", owner, {
        "file": path, "matrix": matrix, "main": revision, "blob": blob,
        "owner": owner, "sequence": sequence,
    })
    push(d, "redteam: checkpoint %s" % path)
    print("checkpointed %s (not a completed audit)" % path)


def cmd_audit(a):
    d = ledger_dir()
    pull(d)
    owner = owner_id(a.repo)
    row = load_arg_json(a.json)
    path, matrix = row.get("file"), row.get("matrix")
    if not isinstance(matrix, dict):
        die("an audit needs a matrix of declaration -> {category: verdict}", 1)
    revision = pinned_revision(a.repo, a.ref)
    blob, keys = audit_inventory(a.repo, revision, path)
    if row.get("main") != revision or row.get("blob") != blob:
        die("audit must use the inventory for the pinned commit and blob", 1)
    known = findings(d)
    expected = {"(file)", *keys}
    bad = ["no verdicts for " + key for key in sorted(expected - matrix.keys())]
    bad.extend("unexpected row " + key for key in sorted(matrix.keys() - expected))
    for decl, cells in matrix.items():
        if not isinstance(cells, dict):
            bad.append(decl + ": expected category verdicts")
            continue
        for c in CATEGORIES:
            ids = cell_ids(cells.get(c))
            if ids is None:
                bad.append("%s: category '%s' needs \"ok\" or \"F:<finding id>[,<id>…]\"" % (decl, c))
            for i in ids or []:
                if i not in known:
                    bad.append("%s: %s cites %s, which is not in the ledger" % (decl, c, i))
    if row.get("yes"):
        die("ATLAS does not publish to the Tau Ceti review site; record this audit without 'yes'", 1)
    bad += yes_problems(row, matrix, known)
    if bad:
        die("audit of %s not recorded (%d problems):\n  - %s" % (path, len(bad), "\n  - ".join(bad[:60])), 1)
    ids = sorted({i for cells in matrix.values() for v in cells.values() for i in cell_ids(v) or []})
    current = require_audit_claim(a, d, path, owner, revision)
    row.update({"blob": blob, "main": revision, "claim": current,
                "audited_at": iso(), "owner": owner, "decls": len(keys), "findings": ids})
    append(d, "audits", owner, row)
    push(d, "redteam: audited %s" % path)
    print("recorded: %s, %d declarations and the file row, %d findings" % (path, len(keys), len(ids)))


def yes_problems(row, matrix, known):
    """An audit's yeses (R6 step 8): {full name: the site's eight cells and one decision on the declaration's standard
    review}, each for a declaration of the matrix whose correctness cell is `ok`, against which no CRITICAL finding
    stands, nor any finding one of the site's checks covers (COVERED) by its category or by the column whose cell cites
    it, and each one that `review_site.py post` takes (`entry_problems`); and the model that audited, which names the
    reviewer. A finding stands unless it was refuted; the correctness cell is `ok` all the same, and cites no finding,
    refuted or not."""
    yes, bad = row.get("yes") or {}, []
    if not isinstance(yes, dict):
        return ["'yes' maps each full name to the site's eight cells and one decision on its standard review"]
    if yes and not row.get("model"):
        bad.append("an audit with yeses needs 'model', the model that audited: the site names the reviewer by it")
    elif yes and FAMILY.match(str(row["model"]).strip()):
        bad.append("'model' is %r, a family, not a model: give the model exactly as your harness names it "
                   "(claude-opus-5-5, not Opus; GPT-6 Astra, not GPT-6)" % row["model"])
    for name, entry in yes.items():
        keys = [k for k in matrix if k == name or name.endswith("." + k)]
        cells = (matrix[keys[0]] or {}) if keys else None
        if cells is None:
            bad.append("yes for %s, which has no row in the matrix (give its full name)" % name)
        elif cells.get("correctness") != "ok":
            bad.append("yes for %s, whose correctness cell is not ok" % name)
        elif any((known.get(i) or {}).get("severity") == "CRITICAL" and known[i].get("status") != "refuted"
                 for v in cells.values() for i in cell_ids(v) or []):
            bad.append("yes for %s, which a CRITICAL finding stands against" % name)
        else:
            covered = {}  # the findings standing against it that a check of the site covers, and that check
            for column, v in cells.items():
                for i in cell_ids(v) or []:
                    f = known.get(i) or {}
                    check = COVERED.get(f.get("category")) or COVERED.get(column)
                    if check and f.get("status") != "refuted":
                        covered[i] = check
            if covered:
                bad.append("yes for %s, against which %s stands: the site checks for that (%s), so it gets no review "
                           "until its fix lands and a later audit finds it clean"
                           % (name, ", ".join(sorted(covered)), "; ".join(sorted(set(covered.values())))))
        if " " in name.strip():
            bad.append("yes for %s: give its full name" % name)
        bad += ["yes for %s: %s" % (name, p) for p in entry_problems(name, entry)]
    return bad


def decision(entry):
    """The decision an entry of an audit's yes makes, "approve", "write" or "edit"; None unless it makes exactly one."""
    kinds = [k for k in ENTRY_KEYS if k in entry]
    return kinds[0] if len(kinds) == 1 else None


def action_of(name, entry):
    """The action of `review_site.py post` for ``entry``, the yes of ``name``, which makes one decision: {"approve": name,
    "version", "cells"}, {"write": name, "cells", "text"} or {"edit": name, "parent", "cells", "note", "dropped",
    "text"}."""
    kind = decision(entry)
    if kind == "approve":
        return {"approve": name, "version": entry["approve"], "cells": entry.get("cells")}
    if kind == "write":
        return {"write": name, "cells": entry.get("cells"), "text": entry["write"]}
    return {"edit": name, "parent": entry["edit"], "cells": entry.get("cells"), "note": entry.get("note"),
            "dropped": entry.get("dropped", []), "text": entry.get("text")}


def post_action(name, entry):
    """``entry``, the yes of ``name``, which makes one decision, as `review_site.py`'s checks take an action of
    `post`: its line (none), its kind, its declaration and its other fields."""
    kind, row = decision(entry), action_of(name, entry)
    return {"line": 0, "kind": kind, "decl": name, "fields": {k: v for k, v in row.items() if k != kind}}


def tests_of(entry):
    """The tests the text of ``entry`` lists, a write's or an edit's: the bullets of its Part 2 that start with a Lean
    name in backticks, as the site reads them (`review_site.items`). None for an approval."""
    text = {"write": entry.get("write"), "edit": entry.get("text")}.get(decision(entry))
    return review_site.items(text).tests if isinstance(text, str) else []


def entry_problems(name, entry):
    """Why ``entry``, the yes of ``name``, is not one that `review_site.py post` takes, as `post` checks it: the eight
    cells, one decision with the keys it has (ENTRY_KEYS), a version of 8 to 16 hex digits, a text in the three parts,
    and an edit's note and what it drops. Whether the version is the one the site shows is for `reviews` to see when it
    posts."""
    if not isinstance(entry, dict):
        return ["reasons are the earlier form of a yes, which the site no longer takes: give the site's eight cells and "
                "one decision on its standard review (reference section 7)"]
    kind = decision(entry)
    if kind is None:
        given = [k for k in ENTRY_KEYS if k in entry]
        return ["give one decision on its standard review: approve (its version), write (the text) or edit (the "
                "parent's version, a note and the text), not %s" % (" and ".join(given) or "none")]
    bad = ["`%s` is not a key of %s, which has %s" % (k, kind, ", ".join(sorted(ENTRY_KEYS[kind])))
           for k in entry if k not in ENTRY_KEYS[kind]]
    act = post_action(name, entry)
    given = act["fields"].get("version", act["fields"].get("parent"))
    shown = given.strip().lower() if isinstance(given, str) else None  # any well-formed version passes here
    bad += review_site.action_problems(act, lambda n: "", lambda n: shown, {})
    if not bad and len(review_site.lines_of(act)) > review_site.COMMENT_CAP - review_site.ROOM:
        bad.append("its lines are %d characters, more than a comment on the site's bulk issue holds: shorten its text"
                   % len(review_site.lines_of(act)))
    return bad


# --- reviews ----------------------------------------------------------------------------

def newest_audits(d, owner):
    """This agent's newest audit of each file, by file: it stands for the file."""
    newest = {}
    for au in read_jsonl(d, "audits"):
        if au.get("owner") == owner and au.get("audited_at", "") >= newest.get(au["file"], {}).get("audited_at", ""):
            newest[au["file"]] = au
    return newest


def yes_states(au, rows):
    """The yeses of the audit ``au`` as they stand after ``rows``, its rows of the reviews ledger in the order written:
    {name: entry}, and {name: state}, where a state is None while the entry waits to be posted, else "posted",
    "re-review", "left out" or "dropped". A row of `yes` ("re-reviewed") replaces entries, which wait to be posted
    again; a row that names no declarations, as those before 0.82.0, settles them all."""
    entries = dict(au.get("yes") or {})
    states = dict.fromkeys(entries)
    for row in rows:
        if row.get("state") == "re-reviewed":
            entries.update(row.get("yes") or {})
            states.update(dict.fromkeys(row.get("yes") or {}))
        else:
            states.update(dict.fromkeys(row["decls"] if "decls" in row else list(states), row.get("state")))
    return entries, states


def standard_now(names):
    """The standard reviews the site shows for ``names``, as `review_site.py standard --json` gives them: {name: {"version":
    V or None, ...}, or None where the site has no page}; None, with why printed, when it cannot be read."""
    r = run([sys.executable, REVIEW_SITE, "standard", "--json", *names], check=False)
    try:
        shown = json.loads(r.stdout) if r.returncode in (0, 1) else None  # 1: a name the site has no page for
    except ValueError:
        shown = None
    if not isinstance(shown, dict):
        print("the site's standard reviews cannot be read; the reviews wait for a later round: %s"
              % (r.stderr.strip() or r.stdout.strip()))
        return None
    return shown


def stale(entry, version):
    """Why ``entry`` no longer fits the standard review the site shows now, of ``version`` (None: it shows none): it was
    decided against another text, or writes a first one where there is one now. "" when it fits."""
    if decision(entry) == "write":
        return "a standard review was written since, %s" % version if version else ""
    given = str(entry.get("approve") or entry.get("edit") or "").strip().lower()
    if not version:
        return "the site shows no standard review of it now"
    return "" if version.startswith(given) else "its standard review is now %s, not %s" % (version, given)


def counted(actions):
    """``actions`` counted by kind: "1 approval, 2 edits"."""
    kinds = [decision(x) for x in actions]
    word = {"approve": "approval", "write": "write", "edit": "edit"}
    return ", ".join("%d %s%s" % (kinds.count(k), word[k], "" if kinds.count(k) == 1 else "s")
                     for k in ENTRY_KEYS if k in kinds)


def cmd_reviews(a):
    """The yeses of this agent's audits go on the review site once it shows each file as it was audited: the site
    follows Tau Ceti's docgen commit, behind main, so a file added or changed since then waits. If the file changes
    again before the site reaches the audited commit, its yeses are dropped: they were about a version the site never
    shows. Each goes up as it was decided, against the standard review the site shows now: one decided against another
    text, a first text where there is one now, or one `post` would refuse (its fields, or what the site's check says of
    its text against the text the site shows: `review_site.site_problems`), is not posted, and waits for a re-review
    (`yes`). The comments `post` makes are printed, and kept in the ledger: the intake's reply to each, on the site's
    bulk issue, says what it recorded and what it refused."""
    d = ledger_dir()
    pull(d)
    owner = owner_id(a.repo)
    r = run([sys.executable, REVIEW_SITE, "site"], check=False)
    if r.returncode != 0:
        print("the review site cannot be read; the reviews wait for a later round: %s" % r.stderr.strip())
        return
    site = r.stdout.strip()
    if run(["git", "cat-file", "-e", site + "^{commit}"], cwd=a.repo, check=False).returncode != 0:
        run(["git", "fetch", "-q", "origin"], cwd=a.repo, check=False)
    rows = {}  # this agent's rows of the reviews ledger, by file and audited commit, in the order written
    for x in read_jsonl(d, "reviews"):
        if x.get("owner") == owner:
            rows.setdefault((x.get("file"), x.get("main")), []).append(x)
    def settle(au, state, names, **more):  # the state of ``names``, yeses of ``au``, in the reviews ledger
        append(d, "reviews", owner, dict(more, file=au["file"], main=au["main"], site=site, state=state,
                                         decls=sorted(names), at=iso(), owner=owner))

    posted = waiting = dropped = 0
    again = {}  # the declarations waiting for a re-review, by file
    for au in sorted(newest_audits(d, owner).values(), key=lambda x: x.get("audited_at", "")):
        entries, states = yes_states(au, rows.get((au["file"], au["main"]), []))
        again[au["file"]] = sorted(n for n, s in states.items() if s == "re-review")
        pending = {n: e for n, e in entries.items() if states[n] is None}
        old = [n for n, e in pending.items() if not isinstance(e, dict)]
        if old:
            settle(au, "dropped", old, why=OLD_FORM)
            print("%s: dropped, %s" % (au["file"], OLD_FORM))
            dropped += 1
            pending = {n: e for n, e in pending.items() if n not in old}
        if not pending:
            continue
        g = run(["git", "rev-parse", "%s:%s" % (site, au["file"])], cwd=a.repo, check=False)
        if g.returncode != 0 or g.stdout.strip() != au["blob"]:
            if run(["git", "merge-base", "--is-ancestor", au["main"], site], cwd=a.repo, check=False).returncode != 0:
                waiting += 1  # the site has not reached the audited commit yet
                continue
            why = ("the file changed on the site before these were posted" if "posted" in states.values()
                   else "the file changed after the audit, before the site showed it")
            settle(au, "dropped", pending, why=why)
            print("%s: dropped, %s" % (au["file"], why))
            dropped += 1
            continue
        # The tests the texts list are read too: the site has no page for one that is no declaration.
        shown = standard_now(sorted(set(pending).union(*(tests_of(e) for e in pending.values()))))
        if shown is None:
            waiting += 1
            continue
        actions, redo, left = [], {}, []
        for n, e in sorted(pending.items()):
            if shown.get(n) is None:
                left.append(n)
                continue
            # `post` refuses all of a file's actions for one it cannot take: one recorded under laxer checks waits too,
            # and so does one whose text the intake would refuse against the text the site shows.
            why = ("; ".join(entry_problems(n, e)) or stale(e, shown[n].get("version"))
                   or "; ".join(review_site.site_problems(post_action(n, e), shown[n], {},
                                                          lambda t: shown.get(t) is not None)))
            if why:
                redo[n] = why
            else:
                actions.append(action_of(n, e))
        if actions:
            fd, path = tempfile.mkstemp(prefix="redteam-reviews-", suffix=".jsonl")
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    f.write("".join(json.dumps(x, ensure_ascii=False) + "\n" for x in actions))
                p = run([sys.executable, REVIEW_SITE, "post", path, "--commit", site,
                         "--agent", "Tau Ceti red team, %s, session %s" % (au["model"], owner),
                         "--note", "Red-team audit of %s at Tau Ceti %s." % (au["file"], au["main"][:12])],
                        check=False)
            finally:
                os.remove(path)
            if p.returncode != 0:  # the site moved, or GitHub failed: try again next round
                print("%s: not posted, tried again next round: %s" % (au["file"], p.stderr.strip()))
                waiting += 1
            else:
                urls = p.stdout.split()  # `post` prints the url of each comment it made
                settle(au, "posted", [x[decision(x)] for x in actions], comments=urls)
                posted += 1
                print("%s: posted %s%s" % (au["file"], counted(actions), " in " + ", ".join(urls) if urls else ""))
        if redo:
            settle(au, "re-review", redo)
            again[au["file"]] += sorted(redo)
            for n, why in sorted(redo.items()):
                print("%s: %s waits for a re-review: %s" % (au["file"], n, why))
        if left:
            settle(au, "left out", left)
            print("%s: left out, the site has no page for %s" % (au["file"], ", ".join(left)))
    push(d, "redteam: reviews, %d posted" % posted)
    again = {f: sorted(ns) for f, ns in again.items() if ns}
    if again:
        print("To re-review: read each text (review_site.py standard --json NAME...), then record a decision on it, "
              "as the model that audited (redteam.py yes @update.json):")
        for f, ns in sorted(again.items()):
            print("  %s: %s" % (f, ", ".join(ns)))
    print("review site at %s: %d files posted, %d waiting, %d dropped, %d declarations to re-review"
          % (site[:12], posted, waiting, dropped, sum(len(ns) for ns in again.values())))


def cmd_yes(a):
    """New decisions for the yes of this agent's newest audit of a file, after a re-review (R0): `reviews` posts them
    once the site shows the file as audited. Each is for a declaration `reviews` holds for a re-review, and they are
    checked as the audit's are. They go up under the audit's model, so the update names the model that made it, exactly
    as its harness names it, and only the audit's is taken."""
    d = ledger_dir()
    pull(d)
    owner = owner_id(a.repo)
    row = load_arg_json(a.json)
    if not isinstance(row, dict) or not row.get("file") or not row.get("yes"):
        die('an update needs "file", "model" and "yes": {"file": "<path>", "model": "<the model that re-reviewed>", '
            '"yes": {"<full name>": {"cells": {...}, "approve" | "write" | "edit": ...}}}', 1)
    extra = sorted(set(row) - {"file", "model", "yes"})
    if extra:
        die("an update has only \"file\", \"model\" and \"yes\", not %s" % ", ".join(extra), 1)
    au = newest_audits(d, owner).get(row["file"])
    if au is None:
        die("no audit of %s by this agent (%s): a re-review replaces decisions of an audit" % (row["file"], owner), 1)
    rows = [x for x in read_jsonl(d, "reviews") if x.get("owner") == owner and (x.get("file"), x.get("main")) == (
        au["file"], au["main"])]
    _, states = yes_states(au, rows)
    bad = []
    model, audited = str(row.get("model") or "").strip(), str(au.get("model") or "").strip()
    if model != audited:
        bad.append("the update's \"model\" is %s, and the audit's is %r: the reviews go up under the audit's model, so "
                   "only that model re-reviews them, named exactly as its harness names it"
                   % (repr(model) if model else "missing", audited))
    for n in row["yes"] if isinstance(row["yes"], dict) else []:
        if states.get(n) != "re-review":
            why = (NOT_WAITING.get(states[n], "its state is %s" % states[n]) if n in states
                   else "the audit of %s has no review of it" % au["file"])
            bad.append("%s: %s; `yes` takes only a declaration `reviews` names to re-review" % (n, why))
    bad += yes_problems({"yes": row["yes"], "model": au.get("model")}, au.get("matrix") or {}, findings(d))
    if bad:
        die("re-review of %s not recorded (%d problems):\n  - %s" % (row["file"], len(bad), "\n  - ".join(bad[:60])), 1)
    append(d, "reviews", owner, {"file": au["file"], "main": au["main"], "state": "re-reviewed", "yes": row["yes"],
                                 "at": iso(), "owner": owner})
    push(d, "redteam: re-reviewed %s" % au["file"])
    print("recorded: %d decision%s for %s; `reviews` posts them" % (len(row["yes"]), "" if len(row["yes"]) == 1 else "s",
                                                                    au["file"]))


# --- sync -------------------------------------------------------------------------------

def pr_view(number):
    r = run(["gh", "pr", "view", str(number), "--repo", REPO_SLUG, "--json",
             "state,url,headRefOid,baseRefName,body,author"], check=False)
    if r.returncode != 0:
        die("gh pr view %s failed; stop the round.\n%s" % (number, r.stderr))
    pr = json.loads(r.stdout)
    if pr["baseRefName"] != "main":
        die("repair PR #%s does not target main" % number)
    return pr


def cmd_track_pr(a):
    """Record an already-published repair; this command never writes to GitHub."""
    d = ledger_dir()
    pull(d)
    owner = owner_id(a.repo)
    if a.number < 1 or len(a.ids) != len(set(a.ids)):
        die("supply a positive PR number and distinct finding IDs", 1)
    pr = pr_view(a.number)
    head = git_lines(a.repo, ["rev-parse", "HEAD"])[0]
    login = run(["gh", "api", "user", "--jq", ".login"]).stdout.strip()
    if not login or (pr.get("author") or {}).get("login") != login:
        die("repair PR must belong to the authenticated author", 1)
    if pr["state"] != "OPEN" or pr["headRefOid"] != head:
        die("repair PR must be open at the exact local HEAD", 1)
    markers = re.findall(r"<!--\s*redteam:v1\s+(\{.*?\})\s*-->", pr["body"] or "", re.S)
    marker = load_arg_json(markers[0]) if len(markers) == 1 else {}
    ids = marker.get("findings") if isinstance(marker, dict) else None
    if not isinstance(ids, list) or not all(isinstance(i, str) for i in ids) \
            or marker.get("owner") != owner or sorted(a.ids) != sorted(ids):
        die("repair PR must name this sweep owner and exactly the supplied finding IDs", 1)
    known = findings(d)
    if any(i not in known or known[i].get("owner") != owner or not (
            known[i]["status"] == "confirmed" or
            (known[i]["status"] == "pr-open" and known[i].get("pr") == a.number)) for i in a.ids):
        die("each finding must belong to this sweep owner and be confirmed or tracked on this PR", 1)
    for i in a.ids:
        if known[i]["status"] != "pr-open" or known[i].get("pr_head") != head:
            append(d, "findings", owner, {"id": i, "status": "pr-open", "pr": a.number,
                                          "pr_head": head, "at": iso(), "owner": owner})
    push(d, "redteam: track PR #%s" % a.number)
    print("tracking %s: %s" % (pr["url"], ", ".join(a.ids)))


def cmd_sync(a):
    d = ledger_dir()
    pull(d)
    owner = owner_id(a.repo)
    pending = []
    states = {}
    for f in findings(d).values():
        if f.get("status") != "pr-open" or f.get("owner") != owner:
            continue
        number = f["pr"]
        if number not in states:
            states[number] = pr_view(number)
        pr = states[number]
        head = f.get("pr_head")
        if not re.fullmatch(r"[0-9a-f]{40}", head or "") or pr["headRefOid"] != head:
            print("PR #%s head does not match the tracked repair; verify before updating the ledger" % number,
                  file=sys.stderr)
            continue
        landed = pr["state"] == "MERGED"
        if pr["state"] == "CLOSED":
            # ATLAS can land a squash and close without GitHub's merge flag.
            marker = "Squashes #%s at " % number
            subjects = git_lines(a.repo, ["log", "--first-parent", "--no-merges", "--format=%s",
                                           "--fixed-strings", "--grep=" + marker, "origin/main", "--"])
            landed = any(re.fullmatch(r"[0-9a-f]{7,40}", subject[len(marker):])
                         and head.startswith(subject[len(marker):])
                         for subject in subjects if subject.startswith(marker))
            if not landed:
                print("PR #%s closed without verified landing; inspect before recording a rejection" % number,
                      file=sys.stderr)
        if landed:
            pending.append((f["id"], number))
    # Complete the required reads before changing the ledger.
    for finding_id, number in pending:
        append(d, "findings", owner, {"id": finding_id, "status": "landed", "at": iso(), "owner": owner})
        print("%s landed (#%s)" % (finding_id, number))
    if pending:
        push(d, "redteam: sync %d" % len(pending))
    print("synced: %d changed" % len(pending))


# --- whoami / astra ----------------------------------------------------------------------

def cmd_whoami(a):
    print(owner_id(a.repo))


def cmd_astra(a):
    """The same model and effort the chatgpt-math MCP uses, through `codex exec`. The question is
    read from stdin, so its size is not limited by the command line; the answer is printed."""
    q = a.question[1:] if a.question.startswith("@") else a.question
    if not os.path.isfile(q):
        die("the question must be a file (write it to one first): %s" % q)
    # Use only the configured login. In particular, an access denial is not
    # permission to try the same model through another identity.
    with tempfile.TemporaryDirectory(prefix="atlas-redteam-review-") as temp:
        out = os.path.join(temp, "answer.txt")
        with open(q) as stdin:
            try:
                r = subprocess.run(["codex", "exec", "-m", a.model, "-c", 'model_reasoning_effort="%s"' % a.effort,
                                    "--ephemeral", "--skip-git-repo-check", "-s", "read-only", "-o", out, "-"],
                                   stdin=stdin, capture_output=True, text=True, timeout=2400, cwd=temp)
            except (OSError, subprocess.TimeoutExpired) as e:
                die("%s unavailable this round: %s" % (a.model, e))
        answer = open(out).read() if os.path.exists(out) else ""
        if r.returncode == 0 and answer.strip():
            print(answer)
            return
        tail = [ln for ln in r.stderr.splitlines() if ln.startswith("ERROR")][-1:] or r.stderr.splitlines()[-1:]
        die("%s unavailable this round (exit %d): %s" % (a.model, r.returncode, " ".join(tail)))


# --- tally ------------------------------------------------------------------------------

def cmd_tally(a):
    d = ledger_dir()
    pull(d)
    fs = list(findings(d).values())
    audits = {r["file"] for r in read_jsonl(d, "audits")}
    live = [f for f in fs if f.get("status") in LIVE]
    wins = [f for f in live if f.get("severity") in WIN]
    out = {
        "wins": len(wins),
        "critical": sum(1 for f in wins if f["severity"] == "CRITICAL"),
        "landed": sum(1 for f in fs if f.get("status") == "landed"),
        "open": sum(1 for f in fs if f.get("status") == "pr-open"),
        "queued": sorted((f for f in live if f.get("status") == "confirmed"),
                         key=lambda f: (SEVERITIES.index(f["severity"]), f.get("at", "")))[:a.limit],
        "queued_findings": sum(1 for f in live if f.get("status") == "confirmed"),
        "queued_topics": len({topic(f) for f in live if f.get("status") == "confirmed"}),
        "losses": sum(1 for f in fs if f.get("status") in ("refuted", "rejected")),
        "needs_human": sum(1 for f in fs if f.get("status") == "needs-human"),
        "suspected": sum(1 for f in fs if f.get("status") == "suspected"),
        "files_audited": len(audits),
        "patterns": {},
    }
    for f in live:
        p = out["patterns"].setdefault(f["pattern"], {"count": 0, "wins": 0, "rubric": f["rubric"], "examples": []})
        p["count"] += 1
        p["wins"] += f["severity"] in WIN
        if len(p["examples"]) < 3:
            p["examples"].append("%s %s%s" % (f["file"], f["decl"], " #%s" % f["pr"] if f.get("pr") else ""))
    if a.json:
        print(json.dumps(out, indent=1, ensure_ascii=False))
        return
    print("Wins %d (%d critical) · landed %d · PRs open %d · queued %d topics (%d findings) · suspected %d · "
          "losses %d · needs a human %d · files audited %d" % (
              out["wins"], out["critical"], out["landed"], out["open"], out["queued_topics"],
              out["queued_findings"], out["suspected"], out["losses"], out["needs_human"],
              out["files_audited"]))
    if out["queued"]:
        print("\nQueued (confirmed, no PR yet), worst first:")
        for f in out["queued"]:
            print("  %-8s %s  %s %s — %s  [topic: %s]" % (f["severity"], f["id"], f["file"], f["decl"], f["claim"],
                                                       "/".join(topic(f)[1:2])))
    if out["patterns"]:
        print("\nPatterns (confirmed and since), most frequent first:")
        for name, p in sorted(out["patterns"].items(), key=lambda kv: (-kv[1]["count"], kv[0])):
            print("  %3d  %-40s rubric: %-13s e.g. %s" % (p["count"], name, p["rubric"], "; ".join(p["examples"])))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default=".", help="the ATLAS checkout (default: current directory)")
    ap.add_argument("--remote", help="where claims live (default: this checkout's local Git common directory)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    n = sub.add_parser("next", help="rank the files to hunt next")
    n.add_argument("--ref", default="origin/main")
    n.add_argument("--under", default="", help="only files under this path prefix")
    n.add_argument("--limit", type=int, default=10)
    n.add_argument("--cooloff-days", type=int, default=30)
    n.add_argument("--offline", action="store_true", help="skip the open-PR and claim lookups")
    n.add_argument("--json", action="store_true")
    c = sub.add_parser("claim", help="acquire | renew | release a claim on a file or a PR branch")
    c.add_argument("action", choices=["acquire", "renew", "release"])
    c.add_argument("file", help="an ATLAS source file, or branch/<pr>")
    c.add_argument("--ttl", type=int, default=1500)
    c.add_argument("--ref", default="origin/main", help="pin a new claim to this revision")
    inv = sub.add_parser("inventory", help="print a blank audit matrix for the pinned file")
    inv.add_argument("file")
    inv.add_argument("--ref", default="origin/main")
    f = sub.add_parser("finding", help="record a finding or an update to one")
    f.add_argument("json", help="the record as JSON, or @path to a JSON file")
    au = sub.add_parser("audit", help="record a finished file audit")
    au.add_argument("json", help="the audit as JSON, or @path to a JSON file")
    au.add_argument("--ref", default="origin/main")
    cp = sub.add_parser("checkpoint", help="save or load a partial audit for the exact commit")
    cp.add_argument("action", choices=["save", "load"])
    cp.add_argument("value", help="audit JSON or @file to save; ATLAS source path to load")
    cp.add_argument("--ref", default="origin/main")
    pr = sub.add_parser("track-pr", help="record an already opened ATLAS repair PR at local HEAD")
    pr.add_argument("number", type=int)
    pr.add_argument("ids", nargs="+", help="the confirmed finding IDs in the PR's redteam:v1 marker")
    sub.add_parser("sync", help="record verified repair landings")
    sub.add_parser("whoami", help="print this agent's id (kept in <checkout>/.mathlib-quality/redteam-owner)")
    q = sub.add_parser("astra", help="ask the selected reviewer through the Codex CLI (Astra by default)")
    q.add_argument("question", help="a file holding the question (or @file)")
    q.add_argument("--model", choices=["gpt-6-astra", "gpt-6.2-sol"], default="gpt-6-astra")
    q.add_argument("--effort", default="max")
    t = sub.add_parser("tally", help="the scoreboard")
    t.add_argument("--json", action="store_true")
    t.add_argument("--limit", type=int, default=10)
    a = ap.parse_args()
    a.repo = os.path.abspath(os.path.expanduser(a.repo))
    if a.remote is None and (a.cmd in ("claim", "audit") or (a.cmd == "next" and not a.offline)
                             or (a.cmd == "checkpoint" and a.action == "save")):
        a.remote = git_lines(a.repo, ["rev-parse", "--path-format=absolute", "--git-common-dir"])[0]
    dispatch = {"next": cmd_next, "claim": cmd_claim, "finding": cmd_finding, "audit": cmd_audit,
                "inventory": cmd_inventory,
                "sync": cmd_sync, "checkpoint": cmd_checkpoint, "track-pr": cmd_track_pr,
                "whoami": cmd_whoami, "astra": cmd_astra, "tally": cmd_tally}
    if a.cmd == "astra":
        dispatch[a.cmd](a)
        return
    # Serialize operations on a local ledger. Separate shared ledger clones
    # use fast-forward-only publication instead of rebasing stale mutations.
    with open(os.path.join(ledger_dir(), ".atlas-redteam.lock"), "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        dispatch[a.cmd](a)


if __name__ == "__main__":
    main()
