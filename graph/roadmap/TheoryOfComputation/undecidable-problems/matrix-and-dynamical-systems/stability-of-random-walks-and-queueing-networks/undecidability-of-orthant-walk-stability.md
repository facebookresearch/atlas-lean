# Undecidability of orthant-walk stability from a given point

No algorithm decides the following problem. The input consists of a dimension $d\ge0$, a finite table of rational transition probabilities for a constrained homogeneous random walk in $\mathbb N^d$, and a starting point $a\in\mathbb N^d$. For each set of positive coordinates the table gives a distribution on increments in $\{-1,0,1\}^d$ that do not leave the orthant; the probabilities are given as fractions of integers. The question is whether there is a finite $C>0$ such that the walk started at $a$ visits the set $\{z:\sum_{i=1}^d z_i<C\}$ infinitely often with probability one.

Gamarnik's result holds even on inputs for which every probability is either zero or one: the walk is then deterministic. The dimension and starting point are part of the input, not parameters fixed in advance.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks.md)
- [Stability of an orthant walk from a given point](stability-from-a-given-point.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of two-counter halting](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [From halting to boundedness with the zero-counter start as halting target](halting-to-counter-boundedness.md)
- [Transferring stability along the counter-machine simulation](stability-transfer-for-encoded-runs.md)

## Sources

- B. Poonen, “Undecidable problems: a sampler,” in *Interpreting Gödel: Critical Essays*, Cambridge University Press (2014), 211–241, [doi:10.1017/CBO9780511756306.015](https://doi.org/10.1017/CBO9780511756306.015). [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §11, “Stability of random walks,” including the deterministic restriction and Turing-machine simulation.
- D. Gamarnik, “On deciding stability of constrained homogeneous random walks and queueing systems,” *Mathematics of Operations Research* 27 (2002), 272–293, [doi:10.1287/moor.27.2.272.321](https://doi.org/10.1287/moor.27.2.272.321). Result as stated in Poonen's survey; see also Gamarnik, [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §4, Theorem 1 (halting remains undecidable for positive return to the zero-counter start) and §5, pp. 8–10 (the same configuration is encoded as the origin).
