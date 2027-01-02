# Undecidability of lowering the until-rank

**Propositions (Carapelle, Feng, Fernández Gil and Quaas).** There exists $m\in\mathbb N$ such that for each fixed $k\ge m$ and each $\mathcal L\in\{\mathrm{MTL},\mathrm{TPTL}\}$ the following decision problem is undecidable:

- **Input:** a formula $\varphi\in\mathcal L_{k+1}$ over a finite set $P$ of propositions.
- **Question:** does some $\psi\in\mathcal L_k$ over $P$ define the same language of $\omega$-data words as $\varphi$?

Here $\mathcal L_j$ bounds the until-rank by $j$. Under a standard effective encoding of $(P,\varphi)$, no multi-stack machine decides $D_{\mathcal L_k}(\varphi)$ on these inputs, even when the machine may depend on $k$ and on $\mathcal L$.

## Depends on

- [MTL formulas with integer intervals](mtl-formulas.md)
- [TPTL formulas with registers](tptl-formulas.md)
- [Until-rank in MTL and TPTL](until-rank.md)
- [Definability over ω-data words](definability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Expansion

The missing prerequisites are the counter-machine encodings with the required until-rank bounds and the Ehrenfeucht–Fraïssé game results separating adjacent ranks in MTL and TPTL.

## Sources

Propositions 5 and 12:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
