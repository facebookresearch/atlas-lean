# Combinatorial proof of Milnor's conjecture on torus knots

For all coprime positive integers $p, q \ge 1$, the smooth four-ball slice genus, the Seifert genus, and the unknotting number of the torus knot $T_{p,q}$ all equal $(p - 1)(q - 1) / 2$, giving a purely combinatorial proof of Milnor's conjecture.

**Theorem (Milnor's conjecture; Kronheimer-Mrowka 1993; Rasmussen 2010, Theorem 1, Corollary 1, and Section 5.2).** Let $p, q \ge 1$ be coprime positive integers ($\gcd(p, q) = 1$). Then the torus knot $T_{p,q}$ satisfies

$$
g_4(T_{p,q}) = g_3(T_{p,q}) = u(T_{p,q}) = \frac{(p - 1)(q - 1)}{2}.
$$

**Proof architecture via Rasmussen's $s$-invariant:**

1. **Lower bound:** Combining $s(T_{p,q}) = (p - 1)(q - 1)$ with Rasmussen's slice-genus bound $|s(K)| \le 2 g_4(K)$ and the elementary inequality $g_4(K) \le u(K)$ yields

$$
\frac{(p - 1)(q - 1)}{2} \le g_4(T_{p,q}) \le \min\bigl(g_3(T_{p,q}),\, u(T_{p,q})\bigr).
$$

2. **Matching upper bounds:** Seifert's algorithm on the positive braid diagram $D_{p,q}$ yields $g_3(T_{p,q}) \le \frac{(p-1)(q-1)}{2}$ (Rasmussen 2010, Corollary 1 and Section 5.2), and the classical crossing-change upper bound gives $u(T_{p,q}) \le \frac{(p-1)(q-1)}{2}$ (Kronheimer-Mrowka 1993, Section 1 and Corollary 1.3), forcing equality throughout without gauge theory.

## Depends on

- [Rasmussen's s-invariant of positive torus knots](positive-torus-knot-s-invariant.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)

## Proof depends on

- [Rasmussen's s-invariant of positive torus knots](positive-torus-knot-s-invariant.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)

## Sources

- J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies 61, Princeton University Press (1968), Section 10 (conjecture), [doi:10.1515/9781400881819](https://doi.org/10.1515/9781400881819).
- P. B. Kronheimer and T. S. Mrowka, *Gauge theory for embedded surfaces, I*, Topology 32 (1993), no. 4, 773-826, Corollary 1.3, [doi:10.1016/0040-9383(93)90051-V](https://doi.org/10.1016/0040-9383(93)90051-V).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Theorem 1, Corollary 1, and Section 5.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
