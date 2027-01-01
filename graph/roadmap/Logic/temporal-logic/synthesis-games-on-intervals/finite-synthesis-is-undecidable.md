# Finite synthesis for $\mathsf{A\bar{A}B\bar{B}}$ is undecidable

The input to the [interval synthesis game](../interval-temporal-logics/synthesis-problem-for-interval-temporal-logic.md) is a formula $\varphi$ and the set of proposition letters and temporal requests controlled by the spoiler. In $\mathsf{A\bar{A}B\bar{B}}$, the formula may use meets, met by, begun by and begins, but not the equivalence letter $\sim$.

**Theorem (Montanari and Sala).** No algorithm decides whether the duplicator has a response strategy under which every play has a successful finite prefix. For each play, the prefix must cover exactly the intervals $[x,y]$ with $x,y \in \{0,\ldots,m-1\}$ and $x \le y$ for some positive integer $m$ that may depend on the play. In the resulting finite structure, $\varphi$ must hold at $[0,0]$ and every temporal request at every interval must have its declared truth value.

## Depends on

- [Synthesis problem for interval temporal logic with an equivalence over points](../interval-temporal-logics/synthesis-problem-for-interval-temporal-logic.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The remaining prerequisites are the undecidability of $0$-$0$ reachability for Minsky counter machines (Theorem 1) and the correctness of its encoding as a finite synthesis instance (Theorem 3).

## Sources

Corollary 1 (with Theorems 1 and 3):

- Angelo Montanari and Pietro Sala, "Interval-based synthesis", in *Proceedings Fifth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, 2014, pp. 102–115, doi:10.4204/EPTCS.161.11; read as arXiv:1408.5960v1, <https://arxiv.org/abs/1408.5960v1>: Corollary 1, Theorems 1, 3, 4 and 5, Table 1 and Section 4 of arXiv:1408.5960v1.
