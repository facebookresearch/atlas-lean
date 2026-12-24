# Undecidability of definability in freeze LTL and in unary TPTL

**Proposition (Carapelle, Feng, Fernández Gil and Quaas).** Consider a TPTL formula $\varphi$ over a finite set $P$ of propositions. Each of the following questions is undecidable in its own right:

1. Is there a freeze LTL formula over $P$ with the same language of $\omega$-data words as $\varphi$?
2. Is there a unary TPTL formula over $P$ with the same language of $\omega$-data words as $\varphi$?

Under a standard effective encoding of $(P,\varphi)$, for each of these two choices of fragment $\mathcal C$ the definability predicate $D_{\mathcal C}(\varphi)$ is not decidable by a multi-stack machine.

## Depends on

- [TPTL formulas with registers](tptl-formulas.md)
- [Freeze LTL as a fragment of TPTL](freeze-ltl.md)
- [Unary TPTL](unary-tptl.md)
- [Definability over ω-data words](definability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Expansion

The missing prerequisites are the Alur–Henzinger encoding of recurring two-counter computations in TPTL and the Ehrenfeucht–Fraïssé game results for freeze LTL and unary TPTL.

## Sources

Proposition 8:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
