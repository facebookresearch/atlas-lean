# A fixed Minsky machine with nonrecursive acceptance on powers of two

There are an integer $N \ge 1$ and a deterministic two-register program $M$ with labels $0,\ldots,N$, start label $1$ and stop label $0$, with the following properties. Each positive label has one instruction: increment either register and jump, or test either register and jump to one of two labels, leaving a zero register alone and decrementing a positive one. All targets belong to $\{0,\ldots,N\}$, and label $0$ has no instruction.

For every $m \in \mathbb N$, including $m=0$, the run from $(1;2^m,0)$ either reaches $(0;0,0)$ or continues forever. In the latter case each register goes from $1$ to $0$ infinitely often. No multi-stack Turing machine decides membership in

$$
X_M = \{m \in \mathbb N : M \text{ reaches } (0;0,0) \text{ from } (1;2^m,0)\}.
$$

The input to the decision problem is the exponent $m$; neither the program nor the target configuration varies.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Binary encoding, least significant bit first](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/encode-nat-eq-cons.md)
- [Relevant symbols of a stack](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/relevant.md)
- [Minsky's prime-exponent simulation of several counters by two](../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- Mark Sapir, *Minsky Machines and Algorithmic Problems*, LNCS 9300, Springer, 2015, pp. 273–292, read as [arXiv:1504.07736v1](https://arxiv.org/abs/1504.07736v1), §2.2, pp. 3–4, especially Theorem 2.3(a) for the input and stop conventions, and §5, p. 9 for the choice of a nonrecursive language. The fixed-program result with the stated register behavior on infinite input runs is derived here; it does not assert the bound of Theorem 2.3(b) from arbitrary configurations.
