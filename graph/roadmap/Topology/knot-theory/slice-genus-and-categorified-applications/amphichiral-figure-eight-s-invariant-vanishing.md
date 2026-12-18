# Hypothesis-removal check: vanishing of s(4_1) on the amphichiral figure-eight knot

Switching from the chiral trefoil $T_{2,3}$ to the amphichiral figure-eight knot $4_1 = \overline{4_1}$ forces $s(4_1) = -s(4_1) = 0$, proving that Rasmussen's $s$-invariant cannot obstruct the sliceness of any amphichiral knot even when its slice genus is positive.

**Theorem.** Let $4_1$ be the figure-eight knot, which is ambient isotopic to its mirror image ($4_1 \simeq \overline{4_1}$, so $4_1$ is amphichiral). Then:

1. **Forced vanishing from amphichirality:** By mirror symmetry of Rasmussen's invariant, $s(4_1) = s(\overline{4_1}) = -s(4_1)$, hence

$$
s(4_1) = 0 \qquad (s_{\min}(4_1) = -1, \quad s_{\max}(4_1) = +1).
$$

2. **Spectral-sequence confirmation:** In the Lee spectral sequence for $4_1$, $d_1^{\mathrm{Lee}}$ cancels $(-2, -5) \to (-1, -1)$ and $(1, 1) \to (2, 5)$, leaving $E_2 = E_\infty$ supported in $(0, -1)$ and $(0, 1)$, confirming $s_{\min}(4_1) = -1$ and $s_{\max}(4_1) = 1$.
3. **Obstruction boundary:** Rasmussen's slice-genus bound $|s(4_1)|/2 = 0 \le g_4(4_1)$ is vacuous for $4_1$ (and for every amphichiral knot), even though $4_1$ is not smoothly or topologically slice (its knot determinant $\det(4_1) = |V_{4_1}(-1)| = 5$ is not a perfect square, obstructing sliceness by the Fox-Milnor condition and forcing $g_4(4_1) = g_3(4_1) = 1$). This demonstrates that non-vanishing of $s(K)$ requires broken mirror symmetry (chiral knots) and explains why indirect constructions such as Piccirillo's trace-equivalence bridge are needed when $s(K) = 0$.

## Depends on

- [Mirror symmetry of Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-mirror-symmetry.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Worked companion: Jones polynomial and Khovanov homology of the figure-eight knot 4_1](figure-eight-knot-jones-and-khovanov-computation.md)
- [Chiral knot](../knots-links-and-ambient-isotopy/chiral.md)

## Proof depends on

- [Mirror symmetry of Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-mirror-symmetry.md)
- [Worked companion: Jones polynomial and Khovanov homology of the figure-eight knot 4_1](figure-eight-knot-jones-and-khovanov-computation.md)
- [Lee spectral sequence from Khovanov homology to Lee homology](../lee-deformation-and-rasmussen-invariant/lee-spectral-sequence.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 3.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
- R. H. Fox and J. W. Milnor, *Singularities of 2-spheres in 4-space and cobordism of knots*, Osaka J. Math. 3 (1966), no. 2, 257-267, Theorem 2; see also W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 8, Theorem 8.18, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
