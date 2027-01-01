# Parameterized synthesis over data words

A population is finite, but its size need not be fixed in advance. Each event names a process
as well as an action. System chooses a strategy for one population and must meet the
specification on all compatible fair executions of that population.

## The model

- [Processes, events and executions](process-executions.md)
- [First-order logic on processes and event positions](first-order-specifications.md)
- [Compatible and fair executions of a System strategy](fair-executions.md)
- [The parameterized synthesis problem](synthesis-problem.md)

## When every process is mixed

Both players can act on every process. The two undecidability results impose different
restrictions on the specification. One limits the number of variable names; the other
removes order and successor. Both proofs start from two-counter halting.

- [Two-counter reduction using repeating values](repeating-values-reduction.md)
- [Two-variable synthesis with order and successor is undecidable](two-variable-undecidability.md)
- [Undecidability via the mixed-process vector game](mixed-vector-game-reduction.md)
- [First-order synthesis with the same-process relation alone is undecidable](same-process-undecidability.md)

## Other population choices

With only System processes and any finite number of them, the problem is satisfiability.
For $\mathrm{FO}^2[\sim, <, +1]$ this is decidable. For $\mathrm{FO}[\sim]$, synthesis is
decidable when the numbers of Environment-only and mixed processes are fixed and only the
number of System-only processes varies.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Synthesis, Theorem and the comparison following it, and Expansion),
  citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
  fragments of first-order logic over data words*, FoSSaCS 2020, Lecture Notes in Computer
  Science, Springer, 2020, pp. 97–118, doi:10.1007/978-3-030-45231-5_6,
  [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1), §§2–3 and 5,
  Theorems 5 and 17 (not read; unverified). The comparison attributes the two-variable
  satisfiability result to earlier work cited there (not read; unverified).
