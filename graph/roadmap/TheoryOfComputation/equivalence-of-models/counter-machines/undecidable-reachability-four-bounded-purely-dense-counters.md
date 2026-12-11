# Undecidability of four-counter state reachability with a crash on overflow

Consider a machine with exactly four purely dense-choice counters, all $1$-bounded and $1$-testable. Use the convention of Bouchy, Finkel and San Pietro, §3.1: an attempted update below $0$ or above $1$ crashes rather than reaching the proposed valuation. The guards compare counters only with $0$ or $1$.

No algorithm decides, given such a machine and a control state $s$, whether $s$ occurs on some finite run from the initial state with all four counters zero that ends in the designated final state.

## Depends on

- [Dense-choice counter machines](dense-choice-counter-machines.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From two-counter halting to four-counter reachability with a crash on overflow](bounded-four-counter-simulation-of-halting.md)
- [Two-counter machines are universal](two-counter-machines-are-universal.md)

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, [“Dense-choice counter machines revisited”](https://doi.org/10.4204/EPTCS.10.1), *INFINITY 2009*, EPTCS 10, 3–22; [open text](https://arxiv.org/pdf/0911.3405v1), §2.2, pp. 7–9 (machine, reachability and counter restrictions), and §3.1, pp. 13–14 (crash convention preceding Proposition 3.1; proposition and proof for four $1$-bounded, $1$-testable counters). See also the [journal version](https://doi.org/10.1016/j.tcs.2014.04.029), *Theoretical Computer Science* 542 (2014), 17–31, §3.1, pp. 24–25.
