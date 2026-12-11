# Rasmussen invariants s_min, s_max, and s(K)

For an oriented smooth knot $K$, the minimum and maximum filtration degrees $s_{\min}(K)$ and $s_{\max}(K)$ of nonzero classes in $H_{\mathrm{Lee}}^0(K)$ are link invariants whose average defines Rasmussen's invariant $s(K)$.

Let $K$ be an oriented smooth knot in $\mathbb{R}^3$. For any nonzero homology class $\alpha \in H_{\mathrm{Lee}}^0(K) \setminus \{0\}$, define its *Lee filtration degree* by

$$
s(\alpha) = \max\bigl\{p \in \mathbb{Z} : \alpha \in F^p H_{\mathrm{Lee}}^0(K)\bigr\},
$$

which is finite because the quantum filtration on $C_{\mathrm{Lee}}(D)$ is bounded above and below and $H_{\mathrm{Lee}}^0(K) \cong \mathbb{Q}^2$ is nonzero. Define

$$
s_{\min}(K) = \min\bigl\{s(\alpha) : \alpha \in H_{\mathrm{Lee}}^0(K) \setminus \{0\}\bigr\}, \qquad s_{\max}(K) = \max\bigl\{s(\alpha) : \alpha \in H_{\mathrm{Lee}}^0(K) \setminus \{0\}\bigr\}.
$$

Equivalently, $s_{\min}(K)$ and $s_{\max}(K)$ are the two quantum degrees $j$ (counted with multiplicity, which in fact are always distinct) in which $E_\infty^{0, j}(K) \cong \operatorname{gr}_j H_{\mathrm{Lee}}^0(K)$ is nonzero. *Rasmussen's $s$-invariant* of $K$ is defined as their average:

$$
s(K) = \frac{s_{\min}(K) + s_{\max}(K)}{2}.
$$

Because the filtered isomorphism class of $H_{\mathrm{Lee}}^0(K)$ is an ambient-isotopy invariant of $K$, the quantities $s_{\min}(K)$, $s_{\max}(K)$, and $s(K)$ are ambient-isotopy invariants of $K$.

## Depends on

- [Lee's theorem on the dimension and canonical basis of Lee homology](lee-homology-dimension-and-basis-theorem.md)
- [Oriented smooth knot](../knots-links-and-ambient-isotopy/knot.md)

## Proof depends on

- [Lee's theorem on the dimension and canonical basis of Lee homology](lee-homology-dimension-and-basis-theorem.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 3.1, Definition 3.1, Proposition 3.3, and Definition 3.4, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
- A. Beliakova and S. Wehrli, *Categorification of the colored Jones polynomial and Rasmussen invariant of links*, Canad. J. Math. 60 (2008), no. 6, 1240-1266, Section 7.1, [doi:10.4153/CJM-2008-053-1](https://doi.org/10.4153/CJM-2008-053-1).
