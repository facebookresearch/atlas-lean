# If TWJ⁺ does not derive the tiling formula of a finite set of Wang tiles, the set tiles every octant

A finite set of Wang tiles whose tiling formula is not a theorem of $\mathsf{TWJ}^+$ tiles the octant $\{(m, n) : 0 \le m \le n \le k\}$ for every $k$: a frame refuting the formula that satisfies the frame conditions of hypothetical syllogism, prefixing and suffixing contains, for each $k$, a grid of points indexed by the octant, each carrying one tile.

Let $\mathcal W \subseteq \mathbb N^4$ be a finite set of [Wang tiles](wang-tilings-of-regions.md) and $\psi_{\mathcal W}$ its [tiling formula](tiling-formula.md), and let $\mathsf{TWJ}^+$ be the [positive relevant logic](../positive-relevant-logics-and-routley-meyer-frames.md) $\mathsf{TWJ}^+$, a set of formulas of the language $\mathcal L$ over the letters $p_0, p_1, \dots$. If $\psi_{\mathcal W} \notin \mathsf{TWJ}^+$, then $\mathcal W$ [tiles](wang-tilings-of-regions.md) the octant

$$
\mathbb O(k) = \{(m, n) \in \mathbb Z^2 : 0 \le m \le n \le k\}
$$

for every $k \in \mathbb N$.

## Remarks

The source states: "**Lemma 5.1.** *If $\mathsf{TWJ}^+ \nvdash \psi_{\mathcal W}$, then $\mathcal W$ tiles $\mathbb O(k)$ for all $k \in \mathbb N$.*" (p. 15), where "the $k$-octant $\mathbb O(k) := \{(m, n) \mid 0 \le m \le n \le k\}$" (p. 8). Its proof begins: "Let $\mathcal W$ be an arbitrary finite tile set, and suppose $\mathsf{TWJ}^+ \nvdash \psi_{\mathcal W}$. Then by completeness, there is an (h), (p), and (s) frame $\mathfrak F = (K, \cdot, N)$ that refutes $\psi_{\mathcal W}$." (p. 15), where "$\mathsf{TWJ}^+$ is sound and complete for the frames $\mathfrak F = (K, \cdot, N)$ satisfying (h) $x \cdot y \subseteq x \cdot (x \cdot y)$, (p) $(x \cdot y) \cdot z \subseteq x \cdot (y \cdot z)$, (s) $(x \cdot y) \cdot z \subseteq y \cdot (x \cdot z)$." (p. 6).

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [Tilings of a region of the plane by a finite set of Wang tiles](wang-tilings-of-regions.md)
- [The positive tiling formula of a finite set of Wang tiles](tiling-formula.md)

## Proof depends on

- [Complete of ne e](../complete-of-ne-e.md)
- [Valid imp iff](../valid-imp-iff.md)
- [A chain of products from a point g in a frame with conditions (h) and (p) has a copy whose points g sends to the chain](product-chains-in-h-p-frames.md)
- [A finite set of Wang tiles tiles every strict octant iff it tiles every octant](strict-octants-and-octants.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.2, the frame conditions (h), (p) and (s), p. 6; Section 2.3, the definition of $\mathbb O(k)$, p. 8; Section 5.1, Lemma 5.1 with its proof, pp. 15–20. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
