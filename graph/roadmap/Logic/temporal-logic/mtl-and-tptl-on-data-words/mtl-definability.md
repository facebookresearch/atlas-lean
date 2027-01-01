# Undecidability of definability in MTL

**Theorem (Carapelle, Feng, Fernández Gil and Quaas).** No algorithm decides, given a TPTL formula $\varphi$ over a finite set $P$ of propositions, whether there is an MTL formula $\psi$ over $P$ such that

$$
\forall w\in (2^P\times\mathbb N)^\omega,\qquad
w\models\varphi\ \longleftrightarrow\ w\models\psi.
$$

That is, under a standard effective encoding of $(P,\varphi)$, the predicate $D_{\mathrm{MTL}}(\varphi)$ of definability over $\omega$-data words is not decidable by a multi-stack machine.

## Depends on

- [MTL formulas with integer intervals](mtl-formulas.md)
- [TPTL formulas with registers](tptl-formulas.md)
- [Definability over ω-data words](definability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Expansion

The missing prerequisites are the Alur–Henzinger encoding of recurring two-counter computations in TPTL and the Ehrenfeucht–Fraïssé game result for non-definability in MTL.

## Sources

Theorem 3:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
