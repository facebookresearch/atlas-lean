# Finiteness from zero is undecidable for four lossy counters

No algorithm decides, given a four-counter lossy counter machine $M$, whether its set $\operatorname{Reach}(M)$ of configurations reachable from the initial control location with all four counters zero is finite.

## Depends on

- [Reachability from zero with four lossy counters](four-counter-reachability-from-zero.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Isolate the hardness reduction for Mayr’s finiteness theorem. Its output must use four counters, and the finiteness test must start at the designated zero configuration. Undecidability for an unrestricted number of counters is not the required premise.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=29), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.1, Theorem 8.1, p. 9:29, citing Richard Mayr, “Undecidable problems in unreliable computations”, *Theoretical Computer Science* 297 (2003), Theorem 13.
