# p-group

Let $p$ be a prime and $G$ a group with identity $1$. The group $G$ is a *$p$-group* if for every $g\in G$ there is a nonnegative integer $k$ such that $g^{p^k}=1$. Equivalently, each $g\in G$ has order $p^n$ for some nonnegative integer $n$ that may depend on $g$.

## Sources

- [Thomas W. Judson, *Abstract Algebra: Theory and Applications*, edition dated 4 August 2026 (§13.1)][judsonAata20260804] (not read; unverified).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsPGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L45-L46) and [`IsPGroup.iff_orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L67-L69).

[judsonAata20260804]: https://judsonbooks.org/
