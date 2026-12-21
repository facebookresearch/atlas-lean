# Homomorphisms from the additive natural numbers

For a monoid $M$, its elements correspond bijectively to maps $f:\mathbb N\to M$ satisfying $f(0)=1$ and $f(m+n)=f(m)f(n)$ for all natural numbers $m,n$. An element $x$ gives the map $n\mapsto x^n$; the inverse correspondence evaluates $f$ at $1$.

## Idea

The source has a generator but the target need not be commutative: a homomorphism only has to take repeated sums of that one generator to powers of its chosen image.

Sources:

- [Mathlib, `powersHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Nat/Hom.lean#L74 "powersHom").
- [Mathlib, `powersHom_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Nat/Hom.lean#L77 "powersHom_apply").
- [Mathlib, `powersHom_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Nat/Hom.lean#L80 "powersHom_symm_apply").

## Statements

- [Classifying power maps by a single element](classifying-power-maps-by-a-single-element.md)
