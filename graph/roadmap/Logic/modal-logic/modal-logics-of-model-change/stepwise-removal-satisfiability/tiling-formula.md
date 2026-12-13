# The stepwise removal tiling formula of a set of tile types

Let $\mathcal T = \{T_1, \dots, T_n\}$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), and write $u(T_i)$, $r(T_i)$, $d(T_i)$ and $l(T_i)$ for the colors of the upper, right, lower and left edges of $T_i$ (its north, east, south and west colors). Take the formulas of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md) with the two relation indices $u$ and $r$, with diamonds $\Diamond_u$ and $\Diamond_r$ and [boxes](../box.md) $\Box_u = \neg\Diamond_u\neg$ and $\Box_r = \neg\Diamond_r\neg$, and fix distinct proposition letters $t_1, \dots, t_n$, the letter $t_i$ for the tile $T_i$. The tiling formula $\varphi_{\mathcal T}$ is the conjunction of the following six formulas, where $\mathsf U$ is the [universal modality](universal-modality.md):

$$
\begin{aligned}
&(\mathit{Func}) && \mathsf U\langle -\top\rangle(\Box_u\bot \wedge \Diamond_r\top), \\
& && \mathsf U\langle -\top\rangle(\Box_r\bot \wedge \Diamond_u\top), \\
&(\mathit{Conf}) && \mathsf U\langle -\top\rangle(\Diamond_r\Box_u\bot \wedge \Diamond_u\Box_r\bot), \\
&(\mathit{Unique}) && \mathsf U\Big(\bigvee_{1 \le i \le n} t_i \wedge \bigwedge_{1 \le i < j \le n} (t_i \to \neg t_j)\Big), \\
&(\mathit{Vert}) && \mathsf U\bigwedge_{1 \le i \le n}\Big(t_i \to \Diamond_u\bigvee_{1 \le j \le n,\ u(T_i) = d(T_j)} t_j\Big), \\
&(\mathit{Horiz}) && \mathsf U\bigwedge_{1 \le i \le n}\Big(t_i \to \Diamond_r\bigvee_{1 \le j \le n,\ r(T_i) = l(T_j)} t_j\Big).
\end{aligned}
$$

Here $\top$ is $\neg\bot$, $\alpha \wedge \beta$ abbreviates $\neg(\neg\alpha \vee \neg\beta)$ and $\alpha \to \beta$ abbreviates $\neg\alpha \vee \beta$. The page assumes that an empty disjunction is $\bot$ and an empty conjunction is $\top$, and that the six formulas, and the terms of each indexed conjunction and disjunction, are joined in the order shown, the indices increasing (the pairs $(i, j)$ in lexicographic order), and bracketed to the right.

## Remarks

The source defines the formula in the proof of its Theorem 5.3: "Let $\mathcal{T}= \{T_1, ..., T_n\}$ be a finite set of tile types. Given a tile type $T_i$, $u(T_i), r(T_i)$, $d(T_i)$ and $l(T_i)$ will represent the colors of the upper, right, lower and left edges of $T_i$, respectively. For each tile type $T_i$, we fix a proposition letter $t_i$ that is going to encode $T_i$." and "The formula $\varphi_\mathcal{T}$ is the conjunction of the following $\mathsf{MLSR}$ formulas. The first three describe the relational structure of a grid, the last three encode the behavior of a tiling of the grid" (Section 5.2, p. 23), followed by the six formulas above.

The source's language (Definition 2.1, p. 4) has neither $\bot$ nor $\top$ as a primitive and does not define $\wedge$ and $\to$; the page adds their readings, the reading of the source's tile types as Wang tiles, the readings of empty conjunctions and disjunctions, the order and bracketing of the conjuncts, and the requirement that the letters $t_i$ be distinct.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Formula](../formula-2.md)
- [Box](../box.md)
- [Top](../top.md)
- [The universal modality of stepwise removal logic](universal-modality.md)

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: the proof of Theorem 5.3, Section 5.2, p. 23.
