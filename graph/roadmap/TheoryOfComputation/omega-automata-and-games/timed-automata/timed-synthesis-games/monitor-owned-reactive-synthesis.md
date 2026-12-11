# Monitor-owned reactive synthesis with one clock is undecidable

Fix either Timer or Monitor as Agent. Given finite player alphabets and a nondeterministic one-clock Büchi automaton specifying **Monitor's** winning set, no algorithm decides whether Agent has a winning strategy. This holds for each of the two choices separately. Timer chooses a letter and a nonnegative rational delay in each round; Monitor answers with a letter. The strategy must win on every play consistent with it, including plays on which time does not diverge.

## Proof idea

Lasota, Lehaut, Parreaux and Piórkowski give Monitor just one letter. Timer then chooses the whole timed word read by the automaton. When the automaton is universal, Monitor wins by always returning its only letter. Otherwise Timer has a winning strategy that produces a rejected word. The two choices of Agent therefore give opposite answers on the same family of games; no determinacy assumption for general timed games is needed.

## Depends on

- [Strategies in Timer–Monitor games](timer-monitor-strategies.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of universality for one-clock timed Büchi automata](../decision-problems-for-timed-languages/universality-of-one-clock-timed-automata-with-si.md) (the infinite-word case; the synthesis paper uses its rational timed-word convention).

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §2 and §3, Theorem 4(1) and its singleton-alphabet reduction; Theorem 13(1) in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1).
