# If a finite set of Wang tiles does not tile ℕ × ℕ, its tiling formula is valid in every associative frame

Let $\mathcal W$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t = (t_u, t_d, t_l, t_r)$, listed as on the page on its [tiling formula](tiling-formula-of-a-set-of-wang-tiles.md) $\varphi_{\mathcal W}$. Suppose that $\mathcal W$ does not tile $\mathbb N \times \mathbb N$: there is no map $\tau : \mathbb N \times \mathbb N \to \mathcal W$ such that

$$
\tau(m, n)_r = \tau(m + 1, n)_l, \qquad \tau(m, n)_u = \tau(m, n + 1)_d
$$

for all $m, n \in \mathbb N$, that is, the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $\mathcal W$ with the matching relations $H = \{(s, t) \in \mathcal W \times \mathcal W : s_r = t_l\}$ and $V = \{(s, t) \in \mathcal W \times \mathcal W : s_u = t_d\}$ has no solution. Then $\varphi_{\mathcal W}$ belongs to [$\mathbf{AK}_2$](../ak2.md), the set of formulas valid in every [associative frame](../is-associative.md): for every set $X$ and ternary relation $R \subseteq X^3$ such that, for all $x, a, b, c \in X$, there is $y$ with $Rxyc$ and $Ryab$ if and only if there is $z$ with $Rxaz$ and $Rzbc$, the formula $\varphi_{\mathcal W}$ is true at every point of every model $(X, R, V)$, where $\varphi \circ \psi$ is true at $x$ if and only if $Rxyz$ for some $y$ at which $\varphi$ is true and some $z$ at which $\psi$ is true.

## Remarks

The source states: "Lemma 3.3. If $\mathcal W$ does not tile $\mathbb N^2$, then $\phi_{\mathcal W}$ is valid in the least associative normal modal logic (i.e., $\mathsf{BSg} \models \phi_{\mathcal W} \approx \top$)." (p. 7), where "Given a finite set of tiles $\mathcal W$, a *tiling* of the quadrant $\mathbb N^2$ is a function $\tau : \mathbb N^2 \to \mathcal W$ such that for all $(m, n) \in \mathbb N^2$: $\tau(m, n)_r = \tau(m + 1, n)_l$ (adjacent tiles match on horizontal edges); $\tau(m, n)_u = \tau(m, n + 1)_d$ (adjacent tiles match on vertical edges)." (Definition 3.1, p. 7). It identifies that logic with validity in associative frames: "For completeness, denoting the class of associative frames by $\mathsf A$, let us make explicit that $\mathbf{AK}_2 = \mathrm{Log}(\mathsf A)$, which, as noted earlier, is a consequence of the canonicity of the associativity axiom." (p. 5). Its proof begins: "By contraposition, suppose that $\phi_{\mathcal W}$ is not valid in the least associative normal modal logic, that is, $\phi_{\mathcal W} \notin \mathbf{AK}_2$ (or algebraically, $\mathsf{BSg} \not\models \phi_{\mathcal W} \approx \top$). We are then to show that $\mathcal W$ tiles $\mathbb N^2$. By canonicity it follows that there is some associative model $\mathbb M = (X, R, V)$ and point $z \in X$ such that $\mathbb M, z \not\Vdash \phi_{\mathcal W}$" (p. 16). The page reads "valid in the least associative normal modal logic" as validity in every associative frame, the form $\mathrm{Log}(\mathsf A)$ of $\mathbf{AK}_2$ that the source names on p. 5.

## Depends on

- [The tiling formula of a finite set of Wang tiles](tiling-formula-of-a-set-of-wang-tiles.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [AK2](../ak2.md)
- [Is Associative](../is-associative.md)
- [Frame](../frame.md)
- [Satisfies binary Diamond](../satisfies-binary-diamond.md)

## Proof depends on

- [Truth conditions of the hooked arrows in models on associative frames](truth-conditions-of-the-hooked-arrows.md)
- [Truth condition of the box in models on associative frames](truth-condition-of-the-box.md)
- [The relation S of an associative frame is transitive](relation-s-is-transitive.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definitions 2.4 and 2.6 and the identification $\mathbf{AK}_2 = \mathrm{Log}(\mathsf A)$, pp. 4–5; Section 3, Definition 3.1 and Lemma 3.3, p. 7; Section 4, the proof of Lemma 3.3, pp. 16–20.
