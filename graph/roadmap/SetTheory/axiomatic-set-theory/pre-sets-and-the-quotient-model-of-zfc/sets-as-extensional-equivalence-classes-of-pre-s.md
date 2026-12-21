# Sets as extensional equivalence classes of pre-sets

At universe level $u$, pre-sets are built inductively. To construct one, choose an index type in that universe and, for each index, an already-built pre-set as its child. Thus no pre-set starts an infinite descending chain of children. The type of sets at level $u+1$ is the quotient by extensional equivalence, defined recursively: each child of either pre-set must have an equivalent child in the other.

## Sources

- Mathlib, [`ZFSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean#L48 "ZFSet").
