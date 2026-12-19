# The regularity test on the compiled one-counter automaton

Apply the NL regularity test to the compiled real-time deterministic
one-counter automaton. Its run starts with counter zero and accepts in a
final control state at any counter value. Track the test's space in the size
of **this automaton**: nondeterministic logarithmic space in its description
size, not in the size of the original one-counter net. Compare this with the
doubly exponential compilation bound for the unary net (counter changes
$-1$, $0$, or $+1$).

## Depends on

- [Final-state deterministic one-counter automata](final-state-deterministic-one-counter-automata.md)
- [Regular languages and recognition by finite automata](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [The complexity class NL](../../../complexity-classes/time-and-space-complexity-classes/nl.md)

## Proof depends on

- [Compiling a one-counter resolver into a deterministic automaton](one-counter-resolver-compilation.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5.3, Theorem 19 and the paragraph following it, p. 18:14 (NL-completeness of deterministic one-counter regularity and the cost of compilation).
- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §2, pp. 221–222, and §4.1, p. 231 (acceptance, unary updates, and the size of the equivalent automaton).
