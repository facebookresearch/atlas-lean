# Regularity of history-deterministic one-counter VASS is in EXPSPACE

Given a history-deterministic one-counter VASS $A$ under coverability
acceptance, whether $L(A)$ is regular is decidable in $\mathrm{EXPSPACE}$.
Here the size bound uses the unary presentation: a transition updates the
counter by $-1$, $0$, or $+1$, rather than carrying a binary-coded increment.
Regular means recognized by a finite automaton.

The bound also holds for inputs with silent transitions, with the resolver
convention described in [Silent-response resolvers for one-counter VASS](silent-response-resolvers-for-one-counter-vass.md).
In that case the first construction removes silent
transitions while preserving the language and history-determinism. The
compilation into a deterministic one-counter automaton takes the resulting
$\varepsilon$-free system as input.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Silent-response resolvers for one-counter VASS](silent-response-resolvers-for-one-counter-vass.md)
- [Regular languages and recognition by finite automata](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Eliminating silent transitions from history-deterministic one-counter VASS](eliminating-silent-transitions-from-one-counter-hd-vass.md)
- [Compiling a one-counter resolver into a deterministic automaton](one-counter-resolver-compilation.md)
- [The regularity test on the compiled one-counter automaton](one-counter-regularity-algorithm-obligations.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §3.2, Lemma 6, p. 18:8, and §5.3, Theorem 19 and the paragraph following it, p. 18:14.
- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §2, Remark 1, p. 222, and §4.1, Theorem 19 and the size bound immediately after it, p. 231.
