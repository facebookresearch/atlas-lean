# Growth bounds for modular forms

Let $\Gamma$ be an arithmetic subgroup of $\mathrm{GL}_2(\mathbb R)$: its intersection with $\mathrm{SL}_2(\mathbb Z)$ has finite index in both groups. Let $f$ be a modular form of nonnegative integral weight $k$ for $\Gamma$. There is a real constant $C$ such that for every $z=x+iy$ in the upper half-plane ($x,y\in\mathbb R$, $y>0$),

$$|f(z)|\le C\max\{1,y^{-k}\}.$$

## Idea

The maximum separates two regions. Above height one, the estimate is uniform in both $x$ and $y$. Below height one, the same constant works after multiplying $|f(x+iy)|$ by $y^k$; the bound allows growth near the real axis but does not assert that the form actually grows there.

## Statements

- [A height bound on the upper half-plane](a-height-bound-on-the-upper-half-plane.md) — `ModularFormClass.exists_bound`.

## In Mathlib

- [`CuspFormClass.exists_bound`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/Bounds.lean#L219 "CuspFormClass.exists_bound") — for a cusp form, which vanishes at the cusps, a constant times $y^{-k/2}$ bounds its norm at height $y$.
