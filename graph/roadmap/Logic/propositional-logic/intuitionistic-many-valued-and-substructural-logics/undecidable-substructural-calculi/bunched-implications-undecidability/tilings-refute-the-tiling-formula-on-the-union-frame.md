# If a finite set of Wang tiles tiles ℕ × ℕ, the union frame refutes its tiling formula

If a nonempty finite set of Wang tiles tiles the quadrant, then its tiling formula fails in the frame of finite sets of natural numbers under union, with complementation as negation.

Let $\mathcal W$ be a nonempty finite set of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t = (t_1, t_2, t_3, t_4) \in \mathbb N^4$, with edge colours $U(t) = t_1$, $D(t) = t_2$, $L(t) = t_3$ and $R(t) = t_4$, and with [tiling formula](tiling-formula.md) $\varphi_{\mathcal W}$. Say that $\mathcal W$ *tiles* $\mathbb N^2$ when there is a map $\tau : \mathbb N^2 \to \mathcal W$ such that, for all $(m, n) \in \mathbb N^2$,

$$
U(\tau(m, n)) = D(\tau(m, n + 1)) \qquad \text{and} \qquad R(\tau(m, n)) = L(\tau(m + 1, n)),
$$

that is, when the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $\mathcal W$ with the matching relations $H = \{(s, t) \in \mathcal W^2 : R(s) = L(t)\}$ and $V = \{(s, t) \in \mathcal W^2 : U(s) = D(t)\}$ has a solution.

If $\mathcal W$ tiles $\mathbb N^2$, then the [union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md) $(\mathcal P_\omega(\mathbb N), \cup, {}^c)$ [refutes](satisfaction-in-disjointive-associative-models.md) $\varphi_{\mathcal W}$: some valuation $V$ on it gives $(\mathcal P_\omega(\mathbb N), \cup, {}^c, V), \varnothing \nVdash \varphi_{\mathcal W}$.

## Remarks

The statement is Lemma 22 of the source (p. 46:10), with tilings as in its Definition 6 (p. 46:5); its proof shows that, for a suitable valuation $V$, the point $\varnothing$ of $(\mathcal P_\omega(\mathbb N), \cup, {}^c, V)$ does not satisfy $\phi_{\mathcal W}$ (p. 46:11). The page states the lemma for nonempty $\mathcal W$, for which the source's tiling formula is defined.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 6 (p. 46:5); Section 3, Remark 17 (p. 46:8) and Lemma 22 with its proof (pp. 46:10–46:12).
