# Vertex count, degree and transition probabilities of the labeled product

On finite vertex sets $V,W$ with decidable equality, let $f,g$ be neighbor maps with finite
label sets $D,E$. When both sets are nonempty, sample their labels independently and uniformly. The
paired neighbor map has $|V||W|$ vertices and $|D||E|$ labels per vertex. For any ordered pair
of product vertices, the fraction of labels realizing that transition is the product of the
two component fractions (division by zero gives zero). Repeated neighbors retain multiplicity.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.2.2, Definitions 4.31–4.32, pp. 106–107: a pair of labels moves both coordinates independently; sizes and degrees multiply. Here the transition fractions are computed with multiplicities; their probability interpretation requires nonempty label sets (division by zero is totalized).
