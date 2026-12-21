# Strict comparison in an ultrapower

Let $U$ be an ultrafilter on a type $X$ and let $f,g$ map $X$ into a preorder. Write $[f]$ for the class of $f$ under equality on a member of $U$. The order on classes has $[f]\le[g]$ when $f(x)\le g(x)$ eventually along $U$; strict comparison means $[f]\le[g]$ but not $[g]\le[f]$. Then $[f]<[g]$ exactly when $f(x)<g(x)$ eventually along $U$.

## Sources

- Mathlib, [`Filter.Germ.coe_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/FilterProduct.lean#L69 "Filter.Germ.coe_lt").
