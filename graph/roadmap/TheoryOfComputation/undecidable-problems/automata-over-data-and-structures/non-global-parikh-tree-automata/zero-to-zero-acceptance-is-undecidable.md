# Zero-to-zero acceptance of two-counter machines is undecidable

No algorithm decides, given a [two-counter machine](two-counter-machine-acceptance.md) $M=(Q,q_0,F,T)$, whether a finite computation from $(q_0,0,0)$ reaches $(f,0,0)$ for some designated final state $f\in F$. The only input is the machine; both counters start at zero and must end at zero.

## Depends on

- [Two-counter machines with designated final states](two-counter-machine-acceptance.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of zero-final reachability from given counter values](given-counters-zero-final-reachability.md)

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, p. 113, Lemma 9 and the preceding paragraph, citing M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967.
