# If a disjointive distributive residuated lattice refutes the tiling formula of a finite set of Wang tiles, the set tiles ℕ × ℕ

A nonempty finite set of Wang tiles whose tiling formula fails in some disjointive distributive residuated lattice tiles the quadrant.

Let $\mathcal W$ be a nonempty finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t = (t_1, t_2, t_3, t_4) \in \mathbb N^4$, with edge colours $U(t) = t_1$, $D(t) = t_2$, $L(t) = t_3$ and $R(t) = t_4$, and with [tiling formula](tiling-formula.md) $\varphi_{\mathcal W}$. Say that $\mathcal W$ *tiles* $\mathbb N^2$ when there is a map $\tau : \mathbb N^2 \to \mathcal W$ such that, for all $(m, n) \in \mathbb N^2$,

$$
U(\tau(m, n)) = D(\tau(m, n + 1)) \qquad \text{and} \qquad R(\tau(m, n)) = L(\tau(m + 1, n)),
$$

that is, when the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $\mathcal W$ with the matching relations $H = \{(s, t) \in \mathcal W^2 : R(s) = L(t)\}$ and $V = \{(s, t) \in \mathcal W^2 : U(s) = D(t)\}$ has a solution.

Let $A$ be a [disjointive distributive residuated lattice](disjointive-distributive-residuated-lattices.md) that refutes $\varphi_{\mathcal W}$: some assignment $h$ of elements of $A$ to the letters, extended to formulas through the operations of $A$, gives $h(\varphi_{\mathcal W}) \ne \top$. Then $\mathcal W$ tiles $\mathbb N^2$.

## Remarks

The source states: "Lemma 9. Let $\mathcal W$ be a finite set of tiles, and $\mathbf A$ a disjointive distributive residuated lattice. If $\mathbf A \nvDash \phi_{\mathcal W}$, then $\mathcal W$ tiles $\mathbb N^2$." (p. 46:6), where "Given a finite set $\mathcal W$ of tiles, we say that a function $\tau : \mathbb N^2 \to \mathcal W$ is a tiling (of $\mathbb N^2$ with $\mathcal W$), if $\tau$ assigns matching colors to the common sides of adjacent tiles, i.e., if for all $(m, n) \in \mathbb N^2$, $U(\tau(m, n)) = D(\tau(m, n + 1))$ and $R(\tau(m, n)) = L(\tau(m + 1, n))$." (Definition 6, p. 46:5), and "To prove Lemma 9, it therefore suffices to show that for every set of tiles $\mathcal W$, if $\phi_{\mathcal W}$ fails in a disjointive associative frame, then $\mathcal W$ tiles $\mathbb N^2$. This is precisely the content of Lemma 23." (p. 46:8). The page states the lemma for nonempty $\mathcal W$, for which the source's tiling formula is defined.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)

## Proof depends on

- [A formula refuted by a disjointive distributive residuated lattice fails in a disjointive associative frame](refutations-in-disjointive-distributive-residuated-lattices-give-refuting-frames.md)
- [If a disjointive associative frame refutes the tiling formula of a finite set of Wang tiles, the set tiles ℕ × ℕ](frames-refuting-the-tiling-formula-give-tilings.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 6 (p. 46:5) and Lemma 9 (p. 46:6); Section 3, the paragraph after Lemma 19 (p. 46:8).
