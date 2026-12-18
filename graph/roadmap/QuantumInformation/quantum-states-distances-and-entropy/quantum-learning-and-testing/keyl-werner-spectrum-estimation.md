# Keyl–Werner: spectrum estimation by the empirical Young diagram

Keyl and Werner showed that measuring many copies of a density operator in its Schur–Weyl decomposition and normalizing the observed Young diagram estimates the sorted spectrum consistently, with exponentially small error probabilities governed by the relative entropy rate function.

**Theorem (Keyl–Werner, 2001).** Let $d \ge 2$ and let $\rho$ be a density operator on $\mathbb{C}^d$ with eigenvalues $r_1 \ge \cdots \ge r_d \ge 0$. For $n \ge 1$ decompose $(\mathbb{C}^d)^{\otimes n} = \bigoplus_{\lambda} \mathcal{V}_\lambda \otimes \mathcal{S}_\lambda$ over Young diagrams $\lambda \vdash n$ with at most $d$ rows (Schur–Weyl duality), let $P_\lambda$ be the projector onto the $\lambda$-component, and identify $\lambda$ with the vector $(\lambda_1, \dots, \lambda_d)$ padded by zeros. Let $K_n$ be the law of $\lambda/n$ when $\lambda$ has probability $\mathrm{tr}(P_\lambda \rho^{\otimes n})$; it is supported on the ordered simplex $\Sigma = \{s \in \mathbb{R}^d : s_1 \ge \cdots \ge s_d \ge 0, \sum_j s_j = 1\}$. Define, with natural logarithms and the conventions $0 \ln(0/r) = 0$ for every $r \ge 0$ and $s \ln(s/0) = +\infty$ for $s > 0$,

$$
I(s) = \sum_{j=1}^{d} s_j \ln\frac{s_j}{r_j} \in [0, +\infty] \qquad (s \in \Sigma),
$$

the relative entropy of $s$ with respect to $r$; it vanishes only at $s = r$.

(a) If $\rho$ is invertible ($r_d > 0$), then for every measurable $\Delta \subseteq \Sigma$ whose interior relative to $\Sigma$ is dense in its closure,

$$
\lim_{n \to \infty} \frac{1}{n} \ln K_n(\Delta) = -\inf_{s \in \Delta} I(s),
$$

and $K_n$ converges weakly to the point mass at $r$.

(b) If $\rho$ has rank $q < d$, then $\mathrm{tr}(P_\lambda \rho^{\otimes n}) = 0$ unless $\lambda$ has at most $q$ nonzero rows, and the law of $\lambda/n$ coincides with that obtained from the invertible restriction of $\rho$ to its support, with diagrams padded by zeros. Hence $K_n$ is supported on the face $\Sigma_q = \{s \in \Sigma : s_{q+1} = \cdots = s_d = 0\}$, (a) applies on $\Sigma_q$ to sets whose intersection with $\Sigma_q$ has interior (relative to $\Sigma_q$) dense in its closure, the limit is again $-\inf_\Delta I$ with the conventions above ($I = +\infty$ off $\Sigma_q$), and $K_n$ converges weakly to the point mass at $r$.

## Expansion

By Schur–Weyl duality, $\mathrm{tr}(P_\lambda \rho^{\otimes n}) = \dim \mathcal{S}_\lambda \cdot s_\lambda(r_1, \dots, r_d)$, where $s_\lambda$ is the Schur polynomial, the character of the irreducible $GL(d)$-representation $\mathcal{V}_\lambda$. The highest weight of $\mathcal{V}_\lambda$ is $\lambda$ itself, so for sorted $r$ the dominant monomial $r^\lambda = \prod_j r_j^{\lambda_j}$ controls $s_\lambda(r)$ up to the polynomial factor $\dim \mathcal{V}_\lambda$, and $\dim \mathcal{S}_\lambda$ is a multinomial coefficient up to polynomial factors; together these give $\mathrm{tr}(P_\lambda \rho^{\otimes n}) = \exp(-n I(\lambda/n) + O(\log n))$ uniformly. The source derives the limit through the scaled cumulant generating function, computed from group-theoretic data following Duffield, and the Gärtner–Ellis theorem; its sketch assumes $\rho$ invertible. For (b), $s_\lambda(r_1, \dots, r_q, 0, \dots, 0)$ vanishes when $\lambda$ has more than $q$ rows and equals $s_\lambda(r_1, \dots, r_q)$ otherwise, while $\dim \mathcal{S}_\lambda$ does not depend on $d$, which reduces (b) to (a) in dimension $q$.

Key unstated prerequisites needed before this node is ready for formalization:

- Schur–Weyl duality for $(\mathbb{C}^d)^{\otimes n}$, dimensions of the irreducible representations and Schur polynomials as characters.
- Highest-weight and dominant-monomial bounds for Schur polynomials.
- Large deviation estimates from polynomially accurate exponential asymptotics, or the Gärtner–Ellis theorem.

## Depends on

- [Schur–Weyl decomposition of a tensor power](../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/tensor-space-decomposition.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Schur–Weyl decomposition of a tensor power](../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/tensor-space-decomposition.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Sources

- M. Keyl and R. F. Werner, “Estimating the spectrum of a density operator”, *Physical Review A* 64(5) (2001), 052311, [doi:10.1103/physreva.64.052311](https://doi.org/10.1103/physreva.64.052311) (Section II, the Theorem with the rate function of Eq. (13) for sets with small boundary; Section III, sketch of proof for invertible $\rho$).
