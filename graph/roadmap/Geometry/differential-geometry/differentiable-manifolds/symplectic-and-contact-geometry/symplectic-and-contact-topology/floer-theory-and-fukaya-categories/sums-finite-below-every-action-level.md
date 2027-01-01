# Sums that are finite below every action level form a free module over the Novikov ring

Let $\mathbb K$ be a field, and let $\Gamma$ be an abelian group, written additively, with homomorphisms $\omega \colon \Gamma \to \mathbb R$ and $c \colon \Gamma \to \mathbb Z$. The *Novikov ring* $\Lambda$ of $(\Gamma, \omega)$ over $\mathbb K$ is the set of the formal sums $\sum_{A \in \Gamma} a_A e^A$ with $a_A \in \mathbb K$ for which

$$
\#\{A \in \Gamma : a_A \ne 0,\ \omega(A) \le C\} < \infty \qquad \text{for every } C \in \mathbb R ,
$$

with the product given by $e^A e^B = e^{A + B}$. For $\Gamma = \pi_2(M) / (\ker \omega \cap \ker c_1)$ it is the [spherical Novikov ring](novikov-rings-and-novikov-fields.md) of a closed symplectic manifold $(M, \omega)$.

A *graded action set* over $(\Gamma, \omega, c)$ is a set $X$ with a free action $(A, x) \mapsto e^A x$ of $\Gamma$ that has only finitely many orbits, a function $\mathcal A \colon X \to \mathbb R$ and a degree $|\cdot| \colon X \to \mathbb Z$ such that

$$
\mathcal A(e^A x) = \mathcal A(x) + \omega(A), \qquad |e^A x| = |x| - 2 c(A) \qquad (A \in \Gamma,\ x \in X) .
$$

Let $C(X)$ be the vector space of the formal sums $\sum_{x \in X} c_x x$ with $c_x \in \mathbb K$ for which $\{x : c_x \ne 0,\ \mathcal A(x) \le C\}$ is finite for every $C \in \mathbb R$, and let $C_k(X)$ be the subspace of the sums over elements of degree $k$.

1. $\Lambda$ is a commutative ring, and $C(X)$ is a $\Lambda$-module with $e^A \cdot x = e^A x$.
2. $C(X)$ is free, and its rank is the number of orbits of $\Gamma$ on $X$: one element of each orbit gives a basis.
3. If $c \ne 0$ and $X$ is not empty, then no $C_k(X)$ that is not zero is a $\Lambda$-submodule; $e^A$ maps $C_k(X)$ to $C_{k - 2 c(A)}(X)$. The direct sum of the $C_k(X)$ is contained in $C(X)$, and it can be smaller: a sum in $C(X)$ may have terms of infinitely many degrees.

## Depends on

- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md), for the special case

## Proof depends on

- For a nonzero sum, the support elements at or below the level of one support element form a nonempty finite set; its least element (Mathlib, `Finset.min'_mem`, `Finset.min'_le`) is the least value on the whole support.
- [Reindexing a finite sum by a bijection](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): reindexing a finite sum along a bijection, for the triple sums in associativity.
- Exchanging two finite sums (Mathlib, `Finset.sum_comm`).
- A linear equivalence with $\Lambda^r$ gives a basis indexed by $\{1,\ldots,r\}$ (Mathlib, `Module.Basis.ofEquivFun`).
- [Free module](../../../../../../LinearAlgebra/bases-and-dimension/free-module.md): a module with a basis is free.
- [Nonzero commutative rings have invariant basis number](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/invariant-basis-number-of-nontrivial-of.md): a nonzero commutative ring has invariant basis number, so the rank is well defined.

## Expansion

- Formalize the statement, derived here.

## Sources

- ATLAS, [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md), for the spherical Novikov ring only. Graded action sets are defined here, and the statements are derived here.
