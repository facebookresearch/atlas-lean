# Time of an accepted input

Let $M$ be a Turing machine with binary input words, and let $X\subseteq\{0,1\}^*$ be the [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) set of words that $M$ accepts. To each $w\in X$ attach the number $\operatorname{cost}_M(w)$: among all runs of $M$ that start on $w$ and end in acceptance, take the smallest number of transitions.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Expansion

- Define multi-tape Turing machines and their accepting computations (Sapir, appendix to arXiv:1104.1476v1, §14).

## Sources

- A. Yu. Olshanskii, with an appendix by M. V. Sapir, "Groups with undecidable word problem and almost quadratic Dehn function", Journal of Topology 5 (2012), no. 4, 785–886, https://doi.org/10.1112/jtopol/jts020; arXiv:1104.1476v1, §14.
