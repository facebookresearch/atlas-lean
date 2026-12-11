# Regularity of history-deterministic one-counter VASS is in EXPSPACE

Under coverability acceptance, the following problem is decidable in
$\mathrm{EXPSPACE}$: given a history-deterministic one-counter VASS $A$, is
$L(A)$ regular, that is, recognized by a finite automaton? The bound holds for
$\varepsilon$-free systems and also when silent transitions are allowed.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Regular languages and recognition by finite automata](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Compiling a one-counter resolver into a deterministic automaton](one-counter-resolver-compilation.md)
- [The regularity test and silent transitions in dimension one](one-counter-regularity-algorithm-obligations.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5.3, Theorem 19 and the paragraph following it, p. 18:14.
