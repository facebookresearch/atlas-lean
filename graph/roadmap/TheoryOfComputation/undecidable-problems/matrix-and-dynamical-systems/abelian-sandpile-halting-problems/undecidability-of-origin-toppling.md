# Undecidability of origin toppling on the cubic lattice

No algorithm decides the following problem on every input. The input gives three positive periods, the integer chip counts on one period box in $\mathbb Z^3$, and a finite list of extra chips to add at specified lattice vertices. Does the origin ever topple? A toppling sends one chip to each of the six neighbors of a vertex holding at least six chips. The question asks whether the origin topples **at least once**, not whether it topples infinitely often or there are infinitely many topplings in total.

## Proof sketch

Cairns transforms a write-and-move machine and its initial tape into such finite sandpile data. An alarm wire through the origin topples exactly when the machine reaches a final state. A terminating yes-or-no test would decide halting even for a fixed machine in this model whose halting language is undecidable.

## Depends on

- [Finite data for a periodic-plus-finite sandpile](periodic-plus-finite-sandpile.md)
- [Vertex prediction](vertex-prediction.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reducing machine halting to a toppling at the origin](halting-reduces-to-origin-toppling.md)
- [A fixed write-and-move machine with an undecidable halting language](undecidable-halting-for-a-fixed-write-and-move-machine.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §§1.2, 1.4 and 1.6 (lattice, finite data and prediction problem) and §4, Theorem 2 and its proof.
