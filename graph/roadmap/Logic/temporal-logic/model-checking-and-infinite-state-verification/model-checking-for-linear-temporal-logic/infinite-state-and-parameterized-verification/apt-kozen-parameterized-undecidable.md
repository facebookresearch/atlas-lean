# Apt–Kozen undecidability of parameterized verification

Verifying that a temporal property holds for every member of a parameterized family of finite-state concurrent systems is undecidable in general, even though each individual member can be model checked.

**Theorem (Apt and Kozen, 1986).** Consider parameterized families $\{P_n\}_{n \ge 1}$ of finite-state concurrent programs given by a uniform effective description: a finite text from which the finite-state program $P_n$ can be computed for every $n$, where $P_n$ is a parallel composition of $n$ instances of finite-state processes generated from the description. The syntax of descriptions is such that every description yields a finite-state program for every $n$ and that the simulation of a Turing machine on a tape of $n$ cells can be described. There is no algorithm that, given such a description and a temporal-logic property (already a reachability or safety property), decides whether $P_n$ satisfies the property for all $n \ge 1$. More precisely, the set of descriptions for which the property holds for all $n$ is $\Pi^0_1$-complete.

## Expansion

Given a Turing machine $M$, one constructs a family whose $n$-th member simulates $M$ for $n$ steps on a tape of $n$ cells, each process storing one cell and communicating with neighbours, so that a designated error state is reachable in $P_n$ iff $M$ halts within $n$ steps. Hence the safety property that the error state is never reached holds for all $n$ iff $M$ never halts. Membership in $\Pi^0_1$ follows because, for each $n$, the finite-state program $P_n$ can be computed and checked.

Key unstated prerequisites needed before this node is ready for formalization:

- Uniform effective descriptions of parameterized families of finite-state programs
- Simulation of bounded Turing-machine computations by arrays of finite-state processes

## Depends on

None.

## Proof depends on

- [The halting problem is undecidable by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- K. R. Apt and D. C. Kozen, "Limits for automatic verification of finite-state concurrent systems", Information Processing Letters 22(6) (1986), 307–309, [doi:10.1016/0020-0190(86)90071-2](https://doi.org/10.1016/0020-0190%2886%2990071-2) (main theorem).
