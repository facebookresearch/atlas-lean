# Every recursively enumerable set reduces to Kripke completeness of single-axiom logics with m ≥ 3 modalities

Let $m \geq 3$, let $\mathcal L_m$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1, \ldots, m\}$, and write $\mathbf K_m \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_m$. Let $B_m$ be the set of formulas $\beta \in \mathcal L_m$ such that $\mathbf K_m \oplus \{\beta\}$ is [Kripke complete](kripke-completeness-of-polymodal-logics.md). Every recursively enumerable set $C$ of positive integers is [many-one reducible](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $B_m$: there is a computable function $f$ from the positive integers to $\mathcal L_m$ such that, for every positive integer $n$, $n \in C$ if and only if $f(n) \in B_m$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a function from the positive integers to $\mathcal L_m$ is *computable* when it is computed on codes by a multi-stack machine, as on [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md).

## Remarks

The source's claims beyond the statement above. Part (a) of the same Theorem says that $A_1$ is recursive while $A_m$ is co-universal for every $m \geqslant 2$, where $A_m$ is the set of $\beta \in \mathcal L_m$ with $\mathbf K_m \oplus \{\beta\}$ consistent (Thomason, p. 343); for $m \geqslant 2$ this is [consistency of finitely axiomatized polymodal logics is undecidable](../completeness-undecidability/consistency-of-finitely-axiomatized-logics.md). The source identifies formulas with natural numbers through a Gödel numbering that it leaves unspecified (p. 343).

The page adds the coding of formulas and the readings of recursive enumerability and of recursive functions through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)
- [A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set](bimodal-coding-of-recursively-enumerable-sets.md)
- [Under the coding conditions, n ∈ C exactly when β ∧ ¬αₙ axiomatizes an inconsistent logic](coded-membership-is-inconsistency.md)
- [Some single-axiom normal unimodal logic is Kripke incomplete](kripke-incomplete-unimodal-logic.md)
- [Adding unused modalities is conservative](../completeness-undecidability/adding-unused-modalities-is-conservative.md)
- [A consistent axiom in the other modalities keeps a logic Kripke incomplete](consistent-axiom-keeps-incompleteness.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 342 (reducibility and universal sets), p. 343 (Gödel numbering, the sets $B_m$ and the Theorem, part (b)), and p. 344 (the proof of part (b)).
