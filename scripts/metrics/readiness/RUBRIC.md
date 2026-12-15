# Landmark benchmark readiness rubric (atlas-readiness-v2)

The benchmark is a fixed list of 89 target theorems, each with a proof that has been published or posted as a
preprint ([`targets.json`](targets.json)); `targets.json` records each target's source kind, date and status. For
each theorem a judge reads the frozen ATLAS sources and the pinned Mathlib, CSLib and Physlib, and estimates how far
the stack is from formalizing the exact statement and its proof. Effort means the Lean work needed to formalize that
proof in the current stack, never new mathematics. This is a measurement. Judges never formalize, port, build or run
anything, and every rating is an AI-agent estimate, not measured effort.

## One row per theorem

- `statement`
  - `native`: the exact required proposition is already expressible as an existing declared definition or
    statement. A matching `theorem_wanted` is a statement, never a proof.
  - `wrapper`: existing mathematical vocabulary suffices for a small bookkeeping wrapper.
  - `new_model`: a meaningful new domain object, operation, semantics or comparison is needed.
- `effort`: the new Lean code needed to formalize the proof of the exact endpoint: new definitions, lemmas
  and proofs at roughly Mathlib density, excluding anything already in ATLAS or its pinned dependencies.
  - `existing` (Already formalized): an exact proof body is in the pinned stack, with no admitted proof or new
    axioms apparent in the material checked. Report it as source-based, not as an independent kernel or axiom
    check. It requires `statement` = `native`.
  - `small` (Easy): under about 1,000 new lines.
  - `project` (Medium): about 1,000–10,000 new lines.
  - `major` (Hard): about 10,000–50,000 new lines.
  - `program` (Very hard): over about 50,000 new lines.

  Calibrate against the size of comparable developments in the pinned stack. For example, at ATLAS a318749c the
  Y-fast trie development is 787 lines, the multigraded Hilbert syzygy file is 1,316 lines, and the Kadison–Singer
  paving development is about 4,500 lines across six files. Rate the endpoint in the ATLAS stack: outside work is a
  separate port or integration route, never by itself a reason to improve this rating. If the evidence is weak, say
  so with `confidence` = `low`, and do not infer proof readiness from terminology, imports, topic counts, raw graph
  reach, proof wrappers that weaken the claim, or failed searches.
- `outside`: `exact_lean`, `related_lean`, `other_prover` or `none_found` (in this screen only). Keep exactness and
  compatibility explicit. Reclassifying an external proof artifact as in-stack is never progress.
- `confidence`: `high`, `medium` or `low`, for the specific evidence.
- `ready`, `statement_gap`, `blocker`, `next`, each at least 16 characters: the actual reusable theorem or
  limitation, the exact statement mismatch, the main mathematical blocker, and a concrete first milestone.
  Distinguish fewer dependencies, easier wrapping and an easier proof.
- `links`: one to six objects with `label` and `url`. Cite positive findings at the pinned commits with line
  ranges, naming the actual intermediate bridge rather than a guessed name or an import. An exact match needs
  direct, named, pinned source evidence.
- `outside_note` (optional): what the outside screen found, at which pinned commit or archived copy, and how
  compatible it is with the ATLAS stack.

## Changed ratings

Every change of `statement`, `effort` or `outside` from the previous automated score is checked by a separate
reviewer against the cited sources. A move is accepted only when the current sources, or a clearly identified error
in the previous score (an audit correction), support it under this rubric; an unsupported move is rejected and the
previous rating stays. Scores from different judges, models or rubric versions are never compared as one series.
