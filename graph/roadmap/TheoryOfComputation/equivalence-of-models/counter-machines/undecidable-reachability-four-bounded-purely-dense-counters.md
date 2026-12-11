# Undecidability of state reachability with four bounded purely dense-choice counters

Given a dense-choice counter machine and a control state $s$, no algorithm decides whether $s$ occurs on some finite run from the all-zero initial valuation that ends in the designated final state. This remains undecidable when the machine has exactly four counters, all purely dense-choice, $1$-bounded and $1$-testable: every counter stays in $[0,1]$ on every run, and guards compare counters only with $0$ or $1$.

## Depends on

- [Dense-choice counter machines](dense-choice-counter-machines.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From two-counter halting to reachability with four bounded counters](bounded-four-counter-simulation-of-halting.md)
- [Two-counter machines are universal](two-counter-machines-are-universal.md)

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, [“Dense-choice counter machines revisited”](https://doi.org/10.4204/EPTCS.10.1), *INFINITY 2009*, EPTCS 10, 3–22; [open text](https://arxiv.org/pdf/0911.3405v1), §2.2, pp. 7–9 (machine, reachability and counter restrictions), and §3.1, Proposition 3.1 and its proof, pp. 13–14 (four $1$-bounded, $1$-testable counters). See also the [journal version](https://doi.org/10.1016/j.tcs.2014.04.029), *Theoretical Computer Science* 542 (2014), 17–31, §3.1, Proposition 3.1, pp. 24–25.
