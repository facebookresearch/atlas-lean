# Linear independence of cluster monomials

Let $\mathcal A$ be a cluster algebra with skew-symmetric integer exchange matrix $B$ and arbitrary coefficient semifield $\mathbb P$. Here $\mathbb P$ is an abelian multiplicative group with an auxiliary commutative, associative addition over which multiplication distributes. The coefficient ring $\mathbb Z\mathbb P$ is the integral group ring of that multiplicative group. A cluster monomial is a product of nonnegative powers of mutable variables from a single cluster; coefficients are scalars, not additional variables in this product.

Fix two clusters $\mathbf u=(u_1,\ldots,u_r)$ and $\mathbf v=(v_1,\ldots,v_r)$. Consider a monomial $M=\prod_{j=1}^r v_j^{a_j}$, with $a_j\ge0$. Suppose at least one $v_j$ with $a_j>0$ does not belong to $\mathbf u$. Then $M$ is a finite $\mathbb Z\mathbb P$-linear combination of monomials

$$
u_1^{e_1}\cdots u_r^{e_r},\qquad (e_1,\ldots,e_r)\in\mathbb Z^r,
$$

in each of which at least one exponent is negative. This is the **proper Laurent monomial property**; the negative exponent need not occur in the same position in every term.

Consequently, the distinct cluster monomials in $\mathcal A$, taken over all clusters, are linearly independent over $\mathbb Z\mathbb P$. In other words, if $M_1,\ldots,M_s$ are distinct such elements and $\sum_i c_iM_i=0$ with $c_i\in\mathbb Z\mathbb P$, then every $c_i$ is zero.

## Depends on

- [Cluster variables of a seed pattern](seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) and [Matrix mutation](seed-mutation-and-the-laurent-phenomenon/matrix-mutation.md) provide the seed terminology; §2.1 and Definition 2.3 (v4, pp. 2–3) distinguish mutable variables from coefficients.
- [Laurent polynomials in the initial cluster](seed-mutation-and-the-laurent-phenomenon/laurent-subalgebra.md) gives the integer-coefficient convention; Definition 3.1 (v4, p. 4) uses Laurent monomials in the chosen cluster with scalars in the coefficient ring.
- For the coefficient convention of §5 (v4, p. 11), the scalar ring consists of finite integral linear combinations of elements of $\mathbb P$, with multiplication induced by the group operation rather than by the auxiliary addition.
- [Linearly independent family](../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), applied to the family of distinct monomials over $\mathbb Z\mathbb P$.

## Proof depends on

- Corollary 3.4 (v4, pp. 6–7) gives the proper Laurent monomial property for geometric type, which includes the algebra with principal coefficients.
- Theorem 5.1 (v4, p. 11) recalls Fomin–Zelevinsky's separation formula expressing a cluster variable with the chosen coefficients in terms of principal-coefficient data.
- Corollary 5.2 (v4, p. 12) transfers the proper Laurent monomial property from principal coefficients to the given semifield without changing the exchange matrix.
- Theorem 3.2 (v4, p. 4) gives the implication from proper Laurent expansions to linear independence in geometric type; the proof of Corollary 5.3 (p. 12) uses the same argument for arbitrary coefficients.
- [Proper Laurent expansions of rigid cluster characters](proper-laurent-expansions-of-rigid-cluster-characters.md)

## Expansion


The cluster-character criterion explains why a rigid object outside the initial summands gives only proper Laurent terms when its associated module vanishes at frozen vertices. The remaining steps are to realize cluster monomials by reachable rigid objects as in Corollary 3.4, transfer the Laurent support condition to arbitrary coefficients using Theorem 5.1 and Corollary 5.2, and deduce linear independence over the coefficient ring from the proper Laurent monomial property via Theorem 3.2 (v4, p. 4), using the same argument for arbitrary coefficients as indicated in the proof of Corollary 5.3 (v4, p. 12).

## Sources

- Giovanni Cerulli Irelli, Bernhard Keller, Daniel Labardini-Fragoso and Pierre-Guy Plamondon, [*Linear independence of cluster monomials for skew-symmetric cluster algebras*](https://doi.org/10.1112/S0010437X1300732X), *Compositio Mathematica* **149** (2013), no. 10, 1753–1764. Locators for [arXiv:1203.1307v4](https://arxiv.org/abs/1203.1307v4): §2.1, pp. 2–3; Definition 3.1 and Theorem 3.2, p. 4; Corollary 3.4, pp. 6–7; Theorem 5.1 and Corollaries 5.2–5.3, pp. 11–12.
- Mathlib, [`MonoidAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L71-L81), for the group-ring construction with integer scalars and basis indexed by the multiplicative group of $\mathbb P$.
