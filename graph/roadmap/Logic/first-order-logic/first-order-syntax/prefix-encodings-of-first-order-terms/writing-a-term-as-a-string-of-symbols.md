# Writing a term as a string of symbols

A term in a first-order language is encoded as a finite list whose entries are either variable names or function symbols tagged with their arities. A variable is encoded by its single variable entry. An application is encoded by the entry for its function symbol followed by the encodings of its arguments in increasing order of argument position.

## Sources

- Mathlib, [`FirstOrder.Language.Term.listEncode`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Encoding.lean#L56 "FirstOrder.Language.Term.listEncode").
