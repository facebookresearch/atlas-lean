# Universality with nondecreasing rational timestamps

The universality premise in Monitor-owned synthesis concerns the following decision problem. Given a finite alphabet $S$ and a nondeterministic one-clock Büchi automaton $A$ with integer guard constants, does $A$ accept every infinite word $(a_i,t_i)_{i\geq1}$ with $a_i\in S$ and $0\leq t_1\leq t_2\leq\cdots$ in $\mathbb Q$? Equal successive timestamps are allowed; time need not diverge. Acceptance means that at least one run visits accepting locations infinitely often. No single sampling grid is prescribed for a word.

The proof obligation is to supply undecidability in precisely this convention, as invoked by Lasota, Lehaut, Parreaux and Piórkowski. When using the infinite-word theorem of Lasota and Walukiewicz, account for the change from strictly increasing real timestamps to nondecreasing rational timestamps, keeping one clock and Büchi acceptance.

## Depends on

- [One-clock automata on rational timed words](rational-one-clock-specifications.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality for one-clock timed Büchi automata with strictly increasing timestamps](../decision-problems-for-timed-languages/universality-of-one-clock-timed-automata-with-si.md) (the infinite-word result to be transferred).

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §2, p. 64:4 (rational timestamps and universality), and §3, Theorem 4, pp. 64:7–8 (the premise used in the singleton-alphabet game).
- S. Lasota and I. Walukiewicz, [“Alternating Timed Automata”](https://doi.org/10.1145/1342991.1342994), *ACM Transactions on Computational Logic* 9(2), 2008; [arXiv:cs/0512031v2](https://arxiv.org/abs/cs/0512031v2), §2 (time domain), §6, opening definition of a timed infinite word and Theorem 7 (strictly increasing timestamps).
