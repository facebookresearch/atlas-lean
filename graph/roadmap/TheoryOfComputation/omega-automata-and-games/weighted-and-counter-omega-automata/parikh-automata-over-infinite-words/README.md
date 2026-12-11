# Parikh automata over infinite words

Finite automata extended with vector counters checked against a semilinear set, under safety, reachability, Büchi and co-Büchi acceptance, and the decidability of their emptiness and universality problems.

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Safe words of a finite-word Parikh automaton](safe-words.md)

## From two-counter runs to safety acceptance

- [Step errors in line-number traces of guarded two-counter machines](line-number-step-errors.md)
- [Error-free prefixes of a two-counter run](error-free-run-prefixes.md)
- [A Parikh automaton checking the penultimate instruction](penultimate-instruction-checker.md)
- [Safe-word existence for deterministic Parikh automata is undecidable](safe-word-undecidability.md)
- [Nonemptiness of deterministic safety Parikh automata is undecidable](deterministic-safety-nonemptiness.md)

## From safety to co-Büchi acceptance

Safety checks every prefix of a word. Co-Büchi acceptance allows a finite initial segment of failed checks, so the question about the machine is no longer just whether its run from line zero with both counters zero is infinite.

- [The co-Büchi reduction from universal termination](co-buchi-universal-termination-obligation.md)

For comparison, Guha, Jecker, Lehtinen and Zimmermann classify nonemptiness for reachability and Büchi Parikh automata as NP-complete. Their universality table lists coNP-completeness for deterministic safety and co-Büchi automata, and undecidability for deterministic synchronous reachability, nondeterministic safety, deterministic synchronous Büchi and nondeterministic co-Büchi automata. See [*Parikh Automata over Infinite Words*](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, Theorems 13 and 16; these are Theorems 7 and 8 in [arXiv:2207.07694v3](https://arxiv.org/abs/2207.07694v3).
