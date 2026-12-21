# Some single-axiom normal unimodal logic is Kripke incomplete

Let $i$ be a positive integer and $\mathcal L_{\{i\}}$ the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{i\}$, with the one box $\Box_i$. There is a formula $\gamma \in \mathcal L_{\{i\}}$ such that $\mathbf K_{\{i\}} \oplus \{\gamma\}$, the least normal modal logic in this signature that contains $\gamma$, is [Kripke incomplete](kripke-completeness-of-polymodal-logics.md).

## Remarks

The source's claims beyond the statement above. Holliday and Litak recall that the first Kripke incomplete logic to be found was bimodal [Thomason, 1972] and that complicated unimodal examples soon followed [Fine, 1974, Thomason, 1974a] (p. 2), and they give van Benthem's theorem that the logic vB, [van Benthem's logic](../completeness-undecidability/van-benthem-logic.md), is Kripke incomplete (Theorem 2.4, p. 10).

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)

## Proof depends on

None.

## Expansion

A good expansion links a page for one such formula $\gamma$ and the proof of its Kripke incompleteness. Thomason cites the logics of K. Fine and of S. K. Thomason in *Theoria* 40 (1974), which were not read. Holliday and Litak prove that [van Benthem's logic](../completeness-undecidability/van-benthem-logic.md) is Kripke incomplete (Theorem 2.4, p. 10), from Lemma 2.1 (p. 8: $\Box\Diamond\top \to \Box\bot$ is valid on each Kripke frame on which vB is valid) and Lemma 2.3 (p. 10: on the [van Benthem general frame](../completeness-undecidability/van-benthem-frame-logic.md) the vB-axiom is valid and $\Box\Diamond\top \to \Box\bot$ is not); they define Kripke completeness as $L = \mathrm{Log}(\mathcal F)$ for some class $\mathcal F$ of Kripke frames (p. 7).

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 344 (the formula $\gamma$ in the proof of part (b) of the Theorem) and p. 345 (its references [1] and [5]).
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors' copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §1, p. 2, §2, pp. 7–10 (Kripke completeness, Lemmas 2.1 and 2.3, Theorem 2.4).
