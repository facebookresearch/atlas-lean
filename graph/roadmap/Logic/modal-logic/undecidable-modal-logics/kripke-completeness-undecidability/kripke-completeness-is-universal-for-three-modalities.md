# Every recursively enumerable set reduces to Kripke completeness of single-axiom logics with m ≥ 3 modalities

Let $m \geq 3$, let $\mathcal L_m$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1, \ldots, m\}$, and write $\mathbf K_m \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_m$. Let $B_m$ be the set of formulas $\beta \in \mathcal L_m$ such that $\mathbf K_m \oplus \{\beta\}$ is [Kripke complete](kripke-completeness-of-polymodal-logics.md). Every recursively enumerable set $C$ of positive integers is [many-one reducible](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $B_m$: there is a computable function $f$ from the positive integers to $\mathcal L_m$ such that, for every positive integer $n$, $n \in C$ if and only if $f(n) \in B_m$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a function from the positive integers to $\mathcal L_m$ is *computable* when it is computed on codes by a multi-stack machine, as on [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md).

## Remarks

The source states: "Let $A_m = \{\beta \in \mathrm{Fla}_m \mid K_m(\beta) \text{ is consistent}\}$ and $B_m = \{\beta \in \mathrm{Fla}_m \mid K_m(\beta) \text{ is complete}\}$. Our main result is the following. THEOREM. (a) $A_1$ is recursive, but $A_m$ is co-universal for all $m \geqslant 2$. (b) $B_m$ is universal for all $m \geqslant 3$." (Thomason, p. 343), where "A set $C$ is *reducible* (or *many-one reducible*, in the usual terminology) to another set $D$ if there is a recursive (that is, effectively calculable) function $f$ such that $(\forall n)(n \in C \Leftrightarrow f(n) \in D)$, and $D$ is *universal* (respectively, *co-universal*) if every recursively enumerable set is reducible to $D$ (respectively, to the complement of $D$)." (p. 342), and "We identify formulas with natural numbers via a suitable Gödel numbering of $\mathrm{Fla}_N$." (p. 343). Its proof of part (b) ends: "Thus we have $n \in C \Leftrightarrow (\beta \wedge \neg\alpha_n \wedge \gamma) \in B_m$, and $C$ is reducible to $B_m$." (p. 344). The page states part (b); part (a) for $m \geqslant 2$ is [consistency of finitely axiomatized polymodal logics is undecidable](../completeness-undecidability/consistency-of-finitely-axiomatized-logics.md).

The page adds the coding of formulas and the readings of "recursively enumerable" and "recursive function" through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)
- [A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set](bimodal-coding-of-recursively-enumerable-sets.md)
- [Under the coding conditions, n ∈ C exactly when β ∧ ¬αₙ axiomatizes an inconsistent logic](coded-membership-is-inconsistency.md)
- [Some single-axiom normal unimodal logic is Kripke incomplete](kripke-incomplete-unimodal-logic.md)
- [Adding unused modalities is conservative](../completeness-undecidability/adding-unused-modalities-is-conservative.md)
- [A consistent axiom in the other modalities keeps a logic Kripke incomplete](consistent-axiom-keeps-incompleteness.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 342 (reducibility and universal sets), p. 343 (Gödel numbering, the sets $B_m$ and the Theorem, part (b)), and p. 344 (the proof of part (b)).
