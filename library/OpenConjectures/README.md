# OpenConjectures

Open conjectures whose Lean statement has been compared with its mathematical source. Each conjecture
is a closed `def` of type `Prop`: importing it supplies no proof of the claim, and no conjecture is
assumed or proved here. The library holds no `theorem_wanted`, `sorry` or axiom. Supporting
definitions in a statement's file are fully implemented, and lemmas about them (small cases checked
by proof, for example) are proved; they are not conjectures and need no record of their own.

- Only `OpenConjecturesTest` imports this library; it may import `MathlibExt`, `CSLibExt`,
  `PhyslibExt` and `Domains` ([Library roles](../../docs/contributing/reviewing.md#library-roles)).
- It is built, audited and checked for declaration collisions with the other libraries, but it is not
  a default target. Wiki generation and dependency extraction exclude both conjecture libraries, and
  the compiled dependency dump does not include them. A conjecture can have a source-cited graph page,
  but its Lean definition does not generate a page or earn proof credit. The source scan that validates
  existing page links can still read these files; resolving a reference does not establish a conjecture.
- Every Lean file has a record in [`library/OpenConjectures/provenance.json`](provenance.json),
  checked by `scripts/checks/check_open_conjectures_provenance.py` in `scripts/check.sh preflight`. A record
  pins the file's SHA-256, the immutable public upstream code it was copied from (repository, commit,
  path, file hash, license file under `LICENSES/` and the notice kept in the file), and a source review
  of the conjectures it states: the sources compared and a clause-by-clause summary, with status
  `faithful`. The record lists exactly the closed propositions the file defines: after the build,
  `scripts/check.sh build` compares, module by module, the definitions Lean compiled whose type is
  `Prop` with the record (preflight checks only explicit `: Prop` signatures).
  Historical status or adequacy labels from an upstream are informational and never replace the
  review. Statements that are unreviewed, refuted, degenerate or a different claim are left out.

The library starts empty; each conjecture arrives in its own small pull request with its record. With
its first Lean file, add `library/OpenConjectures` and `library/tests/OpenConjecturesTest` to the source-diagnostic scanner
roots (`.github/workflows/source-diagnostics.yml`, `scripts/checks/test_week2_ci.py`): the scanners reject a
root with no Lean file, and a test requires the roots once the library has one.
