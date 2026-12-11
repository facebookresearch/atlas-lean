# Combinatorial proof of Milnor's conjecture on torus knots

For all coprime positive integers $p, q \ge 1$, the smooth four-ball slice genus, the Seifert genus, and the unknotting number of the torus knot $T_{p,q}$ all equal $(p - 1)(q - 1) / 2$, giving a purely combinatorial proof of Milnor's conjecture.

**Theorem (Milnor's conjecture; Kronheimer-Mrowka 1993; Rasmussen 2010, Theorem 1 and Section 5.2).** Let $p, q \ge 1$ be coprime positive integers ($\gcd(p, q) = 1$). Then the torus knot $T_{p,q}$ satisfies

$$
g_4(T_{p,q}) = g_3(T_{p,q}) = u(T_{p,q}) = \frac{(p - 1)(q - 1)}{2}.
$$

**Proof architecture via Rasmussen's $s$-invariant:**

1. **Lower bound:** Combining $s(T_{p,q}) = (p - 1)(q - 1)$ with Rasmussen's slice-genus bound $|s(K)| \le 2 g_4(K)$ and the unknotting-number bound $|s(K)| \le 2 u(K)$ yields

$$
\frac{(p - 1)(q - 1)}{2} \le g_4(T_{p,q}) \le g_3(T_{p,q}), \qquad \frac{(p - 1)(q - 1)}{2} \le u(T_{p,q}).
$$

2. **Upper bound for $g_3$:** Seifert's algorithm applied to the positive braid diagram $D_{p,q}$ ($c = (p-1)q$, $O = p$) constructs an explicit Seifert surface of genus $g(F_{D_{p,q}}) = \frac{(p-1)q - p + 1}{2} = \frac{(p-1)(q-1)}{2}$, forcing $g_4(T_{p,q}) = g_3(T_{p,q}) = \frac{(p-1)(q-1)}{2}$.
3. **Upper bound for $u$:** An explicit elementary induction on $(p, q)$ (using Euclidean division to switch $(p-1)(q-1)/2$ crossings of the torus braid; see Cromwell 2004 and Murasugi 2008) unknots $T_{p,q}$, proving $u(T_{p,q}) \le \frac{(p-1)(q-1)}{2}$ and matching the lower bound without gauge theory.

## Depends on

- [Rasmussen's s-invariant of positive torus knots](positive-torus-knot-s-invariant.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)
- [Crossing-change inequality and unknotting-number bound for Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-crossing-change-bound.md)

## Proof depends on

- [Rasmussen's s-invariant of positive torus knots](positive-torus-knot-s-invariant.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)
- [Crossing-change inequality and unknotting-number bound for Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-crossing-change-bound.md)

## Sources

- J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies 61, Princeton University Press (1968), Section 10 (conjecture), [doi:10.1515/9781400881819](https://doi.org/10.1515/9781400881819).
- P. B. Kronheimer and T. S. Mrowka, *Gauge theory for embedded surfaces, I*, Topology 32 (1993), no. 4, 773-826, Corollary 1.3, [doi:10.1016/0040-9383(93)90051-V](https://doi.org/10.1016/0040-9383(93)90051-V).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Theorem 1 and Section 5.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
- P. R. Cromwell, *Knots and Links*, Cambridge University Press (2004), [doi:10.1017/CBO9780511809767](https://doi.org/10.1017/CBO9780511809767).
- K. Murasugi, *Knot Theory and Its Applications*, Birkhäuser (2008), [doi:10.1007/978-0-8176-4719-3](https://doi.org/10.1007/978-0-8176-4719-3).
