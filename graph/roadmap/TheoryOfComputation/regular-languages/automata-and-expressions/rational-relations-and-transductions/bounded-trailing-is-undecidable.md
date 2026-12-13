# Bounded trailing is undecidable

Given a finite-valued nondeterministic finite transducer $T$ that reads one input letter per step, no algorithm decides whether $T$ has bounded trailing. This remains undecidable under the promise that $T$ is functional, and even under the promise that it is unambiguous.

The reduction constructs a transducer $T_M$ from a deterministic one-tape Turing machine $M$. Its input is a sequence of encoded configurations followed by a mode symbol. The transducer guesses the mode. In copy mode it copies the sequence; in step mode it emits the initial configuration and then the successor of each configuration it reads. An invalid input, a missing required successor, or a wrong mode guess cannot produce an accepting run in that mode. The final mode symbol allows at most one accepting guess, and the rest of each run is deterministic (Claim 21).

On an actual computation prefix starting at the initial configuration, the step output leads the copy output by one configuration. Conversely, agreement of the two modes' outputs forces each complete configuration in their common prefix to follow its predecessor. Claim 22 shows that $T_M$ has **unbounded** trailing exactly when $M$ reaches configurations of unbounded length on its empty tape. A decision for bounded trailing would therefore decide the configuration-length problem by reversing its answer.

## Depends on

- [Finite-valued nondeterministic transducers](finite-valued-nondeterministic-transducers.md)
- [Bounded trailing of a transducer](bounded-trailing.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Unbounded configuration length on the empty tape is undecidable](unbounded-configuration-length-on-the-empty-tape.md)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section VI, the construction after Corollary 20, Claims 21–22, and Theorem 23; Section VII for the restricted classes.
