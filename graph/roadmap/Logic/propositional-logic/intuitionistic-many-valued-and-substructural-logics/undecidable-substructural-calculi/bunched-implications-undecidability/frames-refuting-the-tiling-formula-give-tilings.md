# If a disjointive associative frame refutes the tiling formula of a finite set of Wang tiles, the set tiles ℕ × ℕ

A nonempty finite set of Wang tiles whose tiling formula fails in some disjointive associative frame tiles the quadrant: the failure yields a grid of points, built by associativity, each of which carries exactly one tile.

Let $\mathcal W$ be a nonempty finite set of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t = (t_1, t_2, t_3, t_4) \in \mathbb N^4$, with edge colours $U(t) = t_1$, $D(t) = t_2$, $L(t) = t_3$ and $R(t) = t_4$, and with [tiling formula](tiling-formula.md) $\varphi_{\mathcal W}$. Say that $\mathcal W$ *tiles* $\mathbb N^2$ when there is a map $\tau : \mathbb N^2 \to \mathcal W$ such that, for all $(m, n) \in \mathbb N^2$,

$$
U(\tau(m, n)) = D(\tau(m, n + 1)) \qquad \text{and} \qquad R(\tau(m, n)) = L(\tau(m + 1, n)),
$$

that is, when the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $\mathcal W$ with the matching relations $H = \{(s, t) \in \mathcal W^2 : R(s) = L(t)\}$ and $V = \{(s, t) \in \mathcal W^2 : U(s) = D(t)\}$ has a solution.

If some [disjointive associative frame](disjointive-associative-frames.md) [refutes](satisfaction-in-disjointive-associative-models.md) $\varphi_{\mathcal W}$, then $\mathcal W$ tiles $\mathbb N^2$.

## Remarks

The statement is Lemma 23 of the source (p. 46:12), with tilings as in its Definition 6 (p. 46:5). Its proof leaves out a point $\langle 0, 0\rangle$, which a more complicated $\phi_{\mathcal W}$ or another naming convention could have supplied, and notes that tiling the quadrant without $(0, 0)$ is equivalent to tiling all of it (footnote 4, p. 46:12). The page states the lemma for nonempty $\mathcal W$, for which the source's tiling formula is defined.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [Disjointive associative frames and models](disjointive-associative-frames.md)
- [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 6 (p. 46:5); Section 3, Lemma 23 with its proof and footnote 4 (pp. 46:12–46:17).
