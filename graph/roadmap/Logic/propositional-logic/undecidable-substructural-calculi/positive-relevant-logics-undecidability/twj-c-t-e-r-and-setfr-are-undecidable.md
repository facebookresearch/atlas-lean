# TWJ⁺, C⁺, T⁺, E⁺, R⁺ and SetFr are undecidable

The positive relevant logics $\mathsf{TWJ}^+$, $\mathsf{C}^+$, $\mathsf{T}^+$, $\mathsf{E}^+$ and $\mathsf{R}^+$, and the logic $\mathsf{SetFr}$ of Routley–Meyer set frames, are undecidable.

Let $\mathcal L$ be the set of formulas built from the propositional letters $p_0, p_1, \dots$ by $\wedge$, $\vee$ and $\to$. Let $\mathsf{TWJ}^+, \mathsf C^+, \mathsf T^+, \mathsf E^+, \mathsf R^+ \subseteq \mathcal L$ be the [positive relevant logics](../positive-relevant-logics-and-routley-meyer-frames.md) of these names, and let $\mathsf{SetFr} \subseteq \mathcal L$ be the set of formulas valid on every Routley–Meyer set frame, an $\mathsf R^+$-frame $(K, \cdot, N)$ with $x \cdot x \subseteq N \cdot x$ for every $x \in K$. Then none of the six sets $\mathsf{TWJ}^+$, $\mathsf C^+$, $\mathsf T^+$, $\mathsf E^+$, $\mathsf R^+$ and $\mathsf{SetFr}$ is decidable: for each of them, the set of codes of its members is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that formulas of $\mathcal L$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "**Theorem 6.4.** $\mathsf{TWJ}^+$, $\mathsf C^+$, $\mathsf T^+$, $\mathsf E^+$, $\mathsf R^+$, *and* $\mathsf{SetFr}$ *are all undecidable.*" (p. 24), introduced by "Theorem 6.1 further furnishes a new, tiling-based proof of the undecidability of $\mathsf T$, $\mathsf E$, $\mathsf R$, and of their $\{\to, \wedge, \vee\}$-fragments, and likewise for $\mathsf{TWJ}$, $\mathsf C$, $\mathsf{SetFr}$." (p. 24), and earlier "In particular, every logic whose $\mathcal L$-fragment contains $\mathsf{TWJ}^+$ and is sound for the frame $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$ is undecidable; this, of course, includes each of $\mathsf{TWJ}^+$, $\mathsf C^+$, $\mathsf T^+$, $\mathsf E^+$, $\mathsf R^+$, $\mathsf S$, and $\mathsf{SetFr}$" (p. 9). It defines: "by a Routley–Meyer set frame, we mean an $\mathsf R^+$-frame $\mathfrak F = (K, \cdot, N)$ that additionally satisfies $x \cdot x \subseteq N \cdot x$. The logic of set frames $\mathsf{SetFr}$ is the set of formulas valid in the class of Routley–Meyer set frames" (p. 6). The page adds the letters $p_0, p_1, \dots$ and the coding above.

The source's claims beyond the statement above. "The logics $\mathsf{TWJ}^+$, $\mathsf C^+$, $\mathsf T^+$, $\mathsf E^+$, $\mathsf R^+$, and $\mathsf{SetFr}$ are, like $\mathsf S$, recursively enumerable, and so are their respective classes of finite frames. Hence Theorem 6.1 also entails that none of these logics has the finite model property." (p. 24).

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Positive relevant logics between TWJ⁺ and the logic of finite sets are undecidable](logics-between-twj-and-finite-sets-are-undecidable.md)
- [System inclusions](../system-inclusions.md)
- [Sound](../sound-2.md)
- [Logic inclusions](../logic-inclusions.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.2, the definition of $\mathsf{SetFr}$, p. 6; Section 2.3, the paragraph after Lemma 2.13, p. 9; Section 6, Theorem 6.4 and the paragraphs before and after it, p. 24. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
