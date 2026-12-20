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

- [Matrix mutation](../matrix-mutation.md), for the change of exchange matrix along a labeled edge.
- [Cluster variables of a seed pattern](../cluster-variables.md), for taking cluster entries over all mutation sequences; Lee–Schiffler’s Definitions 2.1–2.4 (pp. 4–5) use seeds with a coefficient tuple.
- Lee–Schiffler, §2 (pp. 3–5), for the coefficient semifield, its group ring and the coefficient condition in Conjecture 2.6.

## Proof depends on

- Fomin–Zelevinsky’s separation formula, invoked in the proof of Theorem 4.2 (p. 15), reduces the assertion for general coefficients to geometric type.
- In geometric type, Theorem 4.1 (pp. 14–15) supplies a decomposition into four polynomials with nonnegative coefficients in suitable neighboring cluster variables, allowing inverses only in the common directions specified there.
- Theorem 3.15 (pp. 11–12) gives nonnegative Laurent expansions along the two mutation directions used at the end of the proof of Theorem 4.2 (pp. 15–16).

## Expansion

Formalize membership in the Laurent semiring over $\mathbb Z_{\ge0}[\mathbb P]$ with respect to a freely chosen cluster of the pattern.

## Related results

- [Laurent phenomenon (coefficient-free)](../laurent-phenomenon.md) gives integer Laurent coefficients in its coefficient-free setting; the sign of each coefficient is additional information.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://doi.org/10.4007/annals.2015.182.1.2), *Ann. of Math.* (2) **182** (2015), no. 1, 73–125. Locators refer to [arXiv:1306.2415v3](https://arxiv.org/pdf/1306.2415v3): §2, Definitions 2.1–2.4 and Conjecture 2.6, pp. 3–5; Theorem 4.2 and proof, pp. 15–16 (also Theorem 1.1, p. 2); Theorem 3.15, pp. 11–12, and Theorem 4.1, pp. 14–15.
