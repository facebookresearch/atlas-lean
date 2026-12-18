# Isomorphism of groups

Let $M$ and $N$ be sets, each with a binary operation written as multiplication. A *multiplicative equivalence* from $M$ to $N$ is a bijection $\varphi \colon M \to N$ with $\varphi(xy) = \varphi(x)\varphi(y)$ for all $x, y \in M$; it is recorded together with its inverse bijection. When $M = G$ and $N = H$ are groups, these are the *isomorphisms* $G \to H$: the bijective [group homomorphisms](../../semigroups-and-monoids/group-homomorphism.md). The groups $G$ and $H$ are *isomorphic*, written $G \cong H$, when such a map exists.

Not part of the definition: the inverse of an isomorphism is again a homomorphism, so it is an isomorphism $H \to G$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Definition 1.20, and p. 8 (isomorphic groups).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Equiv/Defs.lean#L73 "MulEquiv"), in `Mathlib.Algebra.Group.Equiv.Defs`.
