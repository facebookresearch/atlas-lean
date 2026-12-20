# Transferring the four-counter reduction to old-value guards

What is needed to transfer the four-counter reduction with a crash on overflow to a machine whose guards test the **old** valuation and whose bound must hold at **every** reachable configuration?

## Expansion

A transfer would have to preserve both directions of the halting-to-final-state reduction, using exactly four purely dense-choice, $1$-testable counters. It would also have to establish the bound $1$ on every prefix from the all-zero start, including prefixes with no accepting continuation. This is a proof obligation, not an assertion that such a transfer exists.

## Depends on

- [From two-counter halting to four-counter reachability with a crash on overflow](bounded-four-counter-simulation-of-halting.md)
- [Dense-choice counter machines](dense-choice-counter-machines.md)

## Proof depends on

- [When a label has a successor](exists-fires-iff.md)
- [The bound at every occurrence along a run](le-of-mem.md)

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, [“Dense-choice counter machines revisited”](https://doi.org/10.4204/EPTCS.10.1), *INFINITY 2009*, EPTCS 10, 3–22; [open text](https://arxiv.org/pdf/0911.3405v1), §2.2, Definition 2.5 (guards on the old valuation), and §3.1, pp. 13–14 (the upper-bound crash convention and the reduction in the proof of Proposition 3.1).
