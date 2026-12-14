# If a finite set of Wang tiles tiles ℕ × ℕ, the algebra of sets of finite sets of natural numbers refutes its tiling formula

If a nonempty finite set of Wang tiles tiles the quadrant, then its tiling formula fails in the algebra $\mathcal P_\omega(\mathbb N)^+$, read as a disjointive distributive residuated lattice.

Let $\mathcal W$ be a nonempty finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t = (t_1, t_2, t_3, t_4) \in \mathbb N^4$, with edge colours $U(t) = t_1$, $D(t) = t_2$, $L(t) = t_3$ and $R(t) = t_4$, and with [tiling formula](tiling-formula.md) $\varphi_{\mathcal W}$. Say that $\mathcal W$ *tiles* $\mathbb N^2$ when there is a map $\tau : \mathbb N^2 \to \mathcal W$ such that, for all $(m, n) \in \mathbb N^2$,

$$
U(\tau(m, n)) = D(\tau(m, n + 1)) \qquad \text{and} \qquad R(\tau(m, n)) = L(\tau(m + 1, n)),
$$

that is, when the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $\mathcal W$ with the matching relations $H = \{(s, t) \in \mathcal W^2 : R(s) = L(t)\}$ and $V = \{(s, t) \in \mathcal W^2 : U(s) = D(t)\}$ has a solution.

Read $\mathcal P_\omega(\mathbb N)^+$ as the disjointive distributive residuated lattice $(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \mathcal P_\omega(\mathbb N), \varnothing, \neg, \ast, \backslash, /)$ with $\neg X = X \to \varnothing$, $X \backslash Y = X \mathrel{-\!\!\ast} Y$ and $Y / X = X \mathrel{-\!\!\ast} Y$, the [complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md), where $\to$, $\ast$ and $\mathrel{-\!\!\ast}$ are the operations of the algebra $\mathcal P_\omega(\mathbb N)^+$ of [sets of finite sets of natural numbers](finite-union-algebra.md). If $\mathcal W$ tiles $\mathbb N^2$, then $\mathcal P_\omega(\mathbb N)^+$ refutes $\varphi_{\mathcal W}$: some assignment $h$ of elements of $\mathcal P(\mathcal P_\omega(\mathbb N))$ to the letters, extended to formulas through these operations, gives $h(\varphi_{\mathcal W}) \ne \mathcal P_\omega(\mathbb N)$.

## Remarks

The source states: "Lemma 8. Let $\mathcal W$ be a finite set of tiles. If $\mathcal W$ tiles $\mathbb N^2$, then $\mathcal P_\omega(\mathbb N)^+ \nvDash \phi_{\mathcal W}$." (p. 46:6), where "Given a finite set $\mathcal W$ of tiles, we say that a function $\tau : \mathbb N^2 \to \mathcal W$ is a tiling (of $\mathbb N^2$ with $\mathcal W$), if $\tau$ assigns matching colors to the common sides of adjacent tiles, i.e., if for all $(m, n) \in \mathbb N^2$, $U(\tau(m, n)) = D(\tau(m, n + 1))$ and $R(\tau(m, n)) = L(\tau(m + 1, n))$." (Definition 6, p. 46:5), and "Hence, to prove Lemma 8, it is enough to show that if $\mathcal W$ tiles $\mathbb N^2$ then $(\mathcal P_\omega(\mathbb N), \cup, {}^c) \nvDash \phi_{\mathcal W}$. We show this in Lemma 22 (which thereby is an equivalent, relational formulation of Lemma 8)." (p. 46:8). The page states the lemma for nonempty $\mathcal W$, for which the source's tiling formula is defined.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [The algebra of sets of finite sets of natural numbers under union](finite-union-algebra.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)

## Proof depends on

- [A disjointive associative frame and its complex algebra refute the same formulas](frames-and-complex-algebras-refute-the-same-formulas.md)
- [If a finite set of Wang tiles tiles ℕ × ℕ, the union frame refutes its tiling formula](tilings-refute-the-tiling-formula-on-the-union-frame.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 6 (p. 46:5) and Lemma 8 (p. 46:6); Section 3, Remark 17 (p. 46:8).
