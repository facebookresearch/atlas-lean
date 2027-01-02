# Halting as boundedness on the natural numbers

Use finite transition tables of deterministic single-tape Turing machines as indices. Let $M_j$ be the machine of table $j$, run on the empty word. Write $H_j(n)$ for the assertion that $M_j$ halts within $n$ steps, including a halt at step $n$.

The system $T_j$ has state space $\mathbb N$ with its usual order, initial state $0$ and one label. Its transitions are the graph of the total map

$$
s_j(n)=\begin{cases}n&\text{if }H_j(n),\\ n+1&\text{otherwise}.\end{cases}
$$

These systems are [branch-effective branch-WSTS](branch-wsts.md) with a well-quasi-order and strong monotony. The successor map is computable uniformly in $j$, and

$$
T_j\text{ is bounded}\quad\Longleftrightarrow\quad M_j\text{ halts}.
$$

## Depends on

- [Branch-WSTS, branch-effectiveness and boundedness](branch-wsts.md)
- [Codes for single-tape machines](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md)
- [The machine of a single-tape code](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Bounded halting](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/halts-within.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Primitive recursiveness of the clocked evaluator](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/primrec-eval-steps.md)
- [Agreement of the clocked evaluator with bounded halting](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/is-some-eval-steps-iff.md)
- [Monotonicity of bounded halting in the time bound](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/mono.md)
- [Halting as halting within some bound](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/dom-eval-iff-exists-halts-within.md)

## Expansion

- Source check: compare with the use of boundedness in Proposition 3.16 of the source below.

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024, doi:10.46298/lmcs-20(2:12)2024, Proposition 3.16, for the undecidability of boundedness, as background. The construction and its proof are derived here, in the manner of the [construction for coverability](halting-as-coverability.md).
