# A halting computation gives a model of the two-counter formula

Let $M$ be a two-counter machine with instructions $I_1, \ldots, I_n$ and [counting CTL formula](two-counter-machine-cctl-formula.md) $\Phi_M$, and suppose that $M$, started at $I_1$ with both counters $0$, halts. So its computation is a finite sequence of configurations $(i_0, c_0, d_0) = (1, 0, 0), (i_1, c_1, d_1), \ldots, (i_N, c_N, d_N)$, each made of an instruction index and the values of $C$ and $D$, with $N \ge 0$, in which each later configuration comes from the one before it by executing that one's instruction, $I_{i_N}$ is a halt instruction and no $I_{i_m}$ with $m \lt N$ is.

Let $L_M$ have the states $0, 1, \ldots, N$, the transitions $m \to m + 1$ for $m \lt N$ and the self-loop $N \to N$, which makes the transition relation total, and the labels $\ell(m) = \{q_{i_m}, o_m\}$. Here, for $X \in \{C, D\}$, the operation $o_m$ is $X^{\oplus}$ if $I_{i_m}$ is an increment of $X$; $X^{0}$ if $I_{i_m}$ is a test of $X$ and $X$ is $0$ in the configuration $(i_m, c_m, d_m)$; $X^{\ominus}$ if $I_{i_m}$ is a test of $X$ and $X$ is positive there; and $\mathit{halt}$ if $m = N$.

Then $L_M$ is a [Kripke structure](counting-ctl.md) and its state $0$ satisfies $\Phi_M$.

## Depends on

- [Counting CTL formula of a two-counter machine](two-counter-machine-cctl-formula.md)
- [Counting CTL](counting-ctl.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the counts of the prefixes of the run of $L_M$ from the state $0$, and a page for each conjunct of $\Phi_M$ at the state $0$.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, Logical Methods in Computer Science 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Section 5, proof of Theorem 5.1, p. 20, where the formula describes a linear Kripke structure whose states carry the current instruction of $M$ and the operation it performs, and is satisfiable by a finite Kripke structure if $M$ halts, for its formulas (1) to (5) without the conjunct $q_1$ added here; Section 2.1, Definition 2.1, p. 3, for Kripke structures. The source supplies the base construction; the modification is derived here.
