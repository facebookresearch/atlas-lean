# Synthesis for $\mathsf{AB\bar{B}}$ over the natural numbers is undecidable

Consider the [interval synthesis game](../interval-temporal-logics/synthesis-problem-for-interval-temporal-logic.md) on all intervals $[x,y]$ with $x,y \in \mathbb{N}$ and $x \le y$. The input consists of a formula $\varphi$ of $\mathsf{AB\bar{B}}$ and the set of proposition letters and temporal requests controlled by the spoiler. The formula may use meets, begun by and begins, but neither met by nor the equivalence letter $\sim$.

**Theorem (Montanari and Sala).** No algorithm decides whether the duplicator has a response strategy that makes every infinite play successful. In the structure induced by each such play, $\varphi$ must hold at $[0,0]$ and every temporal request at every interval must have its declared truth value.

## Depends on

- [Synthesis problem for interval temporal logic with an equivalence over points](../interval-temporal-logics/synthesis-problem-for-interval-temporal-logic.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The remaining prerequisites are the undecidability of satisfiability for $\mathsf{AB\bar{B}}{\sim}$ over $\mathbb{N}$ and the correctness of the corresponding synthesis encoding without the equivalence letter.

## Sources

Theorem 5:

- Angelo Montanari and Pietro Sala, "Interval-based synthesis", in *Proceedings Fifth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, 2014, pp. 102–115, doi:10.4204/EPTCS.161.11; read as arXiv:1408.5960v1, <https://arxiv.org/abs/1408.5960v1>: Corollary 1, Theorems 1, 3, 4 and 5, Table 1 and Section 4 of arXiv:1408.5960v1.
