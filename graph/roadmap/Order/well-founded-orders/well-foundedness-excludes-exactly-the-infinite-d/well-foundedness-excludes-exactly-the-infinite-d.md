# Well-foundedness excludes exactly the infinite descending chains

A binary relation $r$ is well-founded if and only if there is no function $f$ from the natural numbers to its carrier such that $r(f(n+1),f(n))$ holds for every $n$.

## Sources

- Mathlib, [`wellFounded_iff_isEmpty_descending_chain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/WellFounded.lean#L51 "wellFounded_iff_isEmpty_descending_chain").
