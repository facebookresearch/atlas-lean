# Safe-word existence for deterministic Parikh automata is undecidable

There is no algorithm that, given a deterministic Parikh automaton $P$ on finite words over its finite input alphabet $\Sigma$, decides whether some $w\in\Sigma^\omega$ has every finite prefix in $L(P)$, including the empty prefix. Determinism is with respect to the input letter: from a state and a letter there is at most one choice of transition vector and next state.

## Proof sketch

Reduce nontermination from the initial configuration $(0,0,0)$ of a two-counter machine. A zero decrement is a no-op, so the machine can be put in guarded form by testing before each decrement, skipping it at zero, and directing incoming jumps to the test. This preserves termination from the initial configuration.

Use the deterministic automaton that checks the penultimate instruction of a proposed trace. Its empty prefix is accepted; its one-letter prefix must be line $0$. Requiring acceptance at every greater length then tests every consecutive pair of lines. By the error-free prefix characterization, these prefixes trace the unique run of the machine: its infinite line sequence is a safe word exactly when it does not terminate.

## Depends on

- [Safe words of a finite-word Parikh automaton](safe-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Error-free prefixes of a two-counter run](error-free-run-prefixes.md)
- [A Parikh automaton checking the penultimate instruction](penultimate-instruction-checker.md)

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, Appendix A, Proposition 19 and the guarded-decrement normalization, p. 40:16; Lemmas 20–21, pp. 40:17–40:18.
