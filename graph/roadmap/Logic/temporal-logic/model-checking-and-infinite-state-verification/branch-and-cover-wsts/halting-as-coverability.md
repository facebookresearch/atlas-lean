# Halting as coverability on pairs of natural numbers

Use finite transition tables of deterministic single-tape Turing machines as indices. Let $M_j$ be the machine of table $j$, run on the empty word. Write $H_j(n)$ for the assertion that $M_j$ halts within $n$ steps, including a halt at step $n$.

The system $S_j$ has state space $\mathbb N^2$ with the componentwise order, initial state $(0,0)$ and two labels. Their transitions are the graphs of the total maps

$$
\begin{aligned}
g(n,k)&=(n+1,k),\\
f_j(n,k)&=\begin{cases}
(n,0) & \text{if } k=0 \text{ and } H_j(n) \text{ is false},\\
(n,n+k) & \text{otherwise}.
\end{cases}
\end{aligned}
$$

These systems are [branch-effective branch-WSTS](branch-wsts.md) with a well-quasi-order and strong monotony. Both successor maps are computable uniformly in $j$, and

$$
(1,1)\text{ is coverable from }(0,0)\text{ in }S_j
\quad\Longleftrightarrow\quad M_j\text{ halts}.
$$

## Depends on

- [Branch-WSTS, branch-effectiveness and coverability](branch-wsts.md)
- [Codes for single-tape machines](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md)
- [The machine of a single-tape code](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Bounded halting](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/halts-within.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Dickson's lemma for finite products](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)
- [Primitive recursiveness of the clocked evaluator](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/primrec-eval-steps.md)
- [Agreement of the clocked evaluator with bounded halting](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/is-some-eval-steps-iff.md)
- [Monotonicity of bounded halting in the time bound](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/mono.md)
- [Halting as halting within some bound](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/dom-eval-iff-exists-halts-within.md)

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024; [arXiv:2211.15913v4](https://arxiv.org/abs/2211.15913v4), Theorem 5.2 with its proof.
