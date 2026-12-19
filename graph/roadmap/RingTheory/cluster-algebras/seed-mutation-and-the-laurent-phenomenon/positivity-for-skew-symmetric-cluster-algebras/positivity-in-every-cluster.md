# Nonnegative Laurent coefficients in every cluster

Let $\mathbb P$ be a coefficient semifield: its multiplication makes it an abelian group, and it has a commutative, associative operation $\oplus$ over which multiplication distributes. The ground ring is the ordinary group ring $\mathbb Z[\mathbb P]$. Write $\mathbb Z_{\ge0}[\mathbb P]$ for its subsemiring of finite formal sums $\sum_{p\in\mathbb P} n_p[p]$ with $n_p\in\mathbb Z_{\ge0}$. The addition in these sums is **not** the semifield operation $\oplus$.

Consider a cluster algebra of finite rank $N$ over this ground ring. A labeled seed $(\mathbf x,\mathbf y,B)$ has a cluster $\mathbf x=(x_1,\ldots,x_N)$ of algebraically independent generators of the ambient rational function field over $\operatorname{Frac}(\mathbb Z[\mathbb P])$, a coefficient tuple $\mathbf y\in\mathbb P^N$, and an integer exchange matrix. Assume $B$ is **skew-symmetric**, so $B^{\mathsf T}=-B$. Seeds at adjacent vertices of the labeled tree are related by mutation in the edge direction. A cluster variable is a component of the cluster at any vertex.

For **every** cluster $\mathbf x_t=(x_{1;t},\ldots,x_{N;t})$ and **every** cluster variable $u$, the Laurent expansion in those variables satisfies

$$
u=\sum_{\alpha\in\mathbb Z^N} c_\alpha\prod_{i=1}^N x_{i;t}^{\alpha_i},\qquad
c_\alpha\in\mathbb Z_{\ge0}[\mathbb P],\qquad
\#\{\alpha:c_\alpha\ne0\}<\infty.
$$

Nonnegativity concerns the integer multiplicities in each $c_\alpha$, not the signs of the exponents $\alpha_i$. The coefficient semifield need not be tropical. Fomin and Zelevinsky established the Laurent phenomenon and posed the coefficient-positivity conjecture, as recalled by Lee–Schiffler in §2; Theorem 4.2 proves it under the skew-symmetry hypothesis above.

## Depends on

- [Coefficient semifields and geometric type](coefficient-semifields.md)
- [Seed patterns with a coefficient tuple](seed-patterns-with-coefficients.md)
- [Matrix mutation](../matrix-mutation.md)
- [Cluster variables of a seed pattern](../cluster-variables.md), for the all-seeds convention, here with the coefficient tuple retained.
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the exponent convention, here with coefficients in the group ring.
- [Laurent positivity along two mutation directions](two-mutation-directions.md)
- [Four summands in neighboring clusters](four-neighboring-expansions.md)

## Proof depends on

See the two geometric-type inputs above. The reduction to geometric type is described under Expansion.

## Expansion

Express the conclusion as membership in the Laurent semiring for a freely chosen cluster. Formalize the reduction to geometric type by separation of additions. Treat paths of length zero or one and paths using only two directions separately. For a longer path from a nearest occurrence of $u$, identify its maximal final two-direction segment and the intermediate vertex for the four summands. Check the orientation and endpoint labels for the two-direction expansions, then substitute using that only common variables may be inverted.

## Related results

- [Laurent phenomenon (coefficient-free)](../laurent-phenomenon.md) gives integer Laurent coefficients in its coefficient-free setting; the sign of each coefficient is additional information.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://arxiv.org/pdf/1306.2415v3), arXiv:1306.2415v3 (11 October 2014), Theorem 1.1, p. 2; §2, Definitions 2.1–2.4 and Conjecture 2.6, pp. 3–5, including the attribution to Fomin and Zelevinsky; Theorem 4.2 and proof, pp. 15–16. The use of Fomin and Zelevinsky’s separation formula is reported from p. 15.
- The [arXiv record](https://arxiv.org/abs/1306.2415) identifies v3 as the final version accepted for *Annals of Mathematics* (listing read 19 December 2026). Journal edition: [*Ann. of Math.* (2) **182** (2015), no. 1, 73–125](https://doi.org/10.4007/annals.2015.182.1.2) (not read; unverified).
