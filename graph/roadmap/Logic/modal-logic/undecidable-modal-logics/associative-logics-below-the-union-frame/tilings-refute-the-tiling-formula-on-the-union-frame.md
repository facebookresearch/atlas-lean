# If the tiling formula of a finite set of Wang tiles is valid on the powerset-union frame, the set does not tile ℕ × ℕ

Let $\mathcal W$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t = (t_u, t_d, t_l, t_r)$, listed as on the page on its [tiling formula](tiling-formula-of-a-set-of-wang-tiles.md) $\varphi_{\mathcal W}$. Suppose that $\varphi_{\mathcal W}$ belongs to $\mathrm{Log}(\mathcal P(\mathbb N), \cup)$, the [logic of the powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-logic.md): it is true at every point of every model on the [frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md) whose points are the subsets of $\mathbb N$ and whose ternary relation $R$ is given by $RXYZ$ if and only if $X = Y \cup Z$. Then $\mathcal W$ does not tile $\mathbb N \times \mathbb N$: there is no map $\tau : \mathbb N \times \mathbb N \to \mathcal W$ such that

$$
\tau(m, n)_r = \tau(m + 1, n)_l, \qquad \tau(m, n)_u = \tau(m, n + 1)_d
$$

for all $m, n \in \mathbb N$, that is, the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $\mathcal W$ with the matching relations $H = \{(s, t) \in \mathcal W \times \mathcal W : s_r = t_l\}$ and $V = \{(s, t) \in \mathcal W \times \mathcal W : s_u = t_d\}$ has no solution.

## Remarks

The source states: "Lemma 3.4. If $\phi_{\mathcal W}$ is valid in $(\mathcal P(\mathbb N), \cup)$ (i.e., $(\mathcal P(\mathbb N), \cup)^+ \models \phi_{\mathcal W} \approx \top$), then $\mathcal W$ does not tile $\mathbb N^2$." (p. 7), where "Given a finite set of tiles $\mathcal W$, a *tiling* of the quadrant $\mathbb N^2$ is a function $\tau : \mathbb N^2 \to \mathcal W$ such that for all $(m, n) \in \mathbb N^2$: $\tau(m, n)_r = \tau(m + 1, n)_l$ (adjacent tiles match on horizontal edges); $\tau(m, n)_u = \tau(m, n + 1)_d$ (adjacent tiles match on vertical edges)." (Definition 3.1, p. 7). It reads frames given by a function as "When $\cdot : X^2 \to \mathcal P(X)$ is functional (in that $y \cdot z$ is always a singleton), we may treat it as a map $\cdot : X^2 \to X$ and write $x = y \cdot z$ instead of $x \in y \cdot z$." (Remark 2.7, p. 5), and its proof begins: "Suppose, contrapositively, that $\tau : \mathbb N^2 \to \mathcal W$ is a tiling. We have to show that $\phi_{\mathcal W}$ is refuted by $(\mathcal P(\mathbb N), \cup)$, that is, $\phi_{\mathcal W} \notin \mathrm{Log}(\mathcal P(\mathbb N), \cup)$" (p. 21).

## Depends on

- [The tiling formula of a finite set of Wang tiles](tiling-formula-of-a-set-of-wang-tiles.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The logic of the powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-logic.md)
- [The powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md)

## Proof depends on

- [Truth conditions of the hooked arrows in models on associative frames](truth-conditions-of-the-hooked-arrows.md)
- [Truth condition of the box in models on associative frames](truth-condition-of-the-box.md)
- [The powerset-union frame is associative](powerset-union-frame-is-associative.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.6 and Remark 2.7, p. 5; Section 3, Definition 3.1 and Lemma 3.4, p. 7; Section 4, the proof of Lemma 3.4, pp. 20–22.
