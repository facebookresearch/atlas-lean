# Real-time pushdown normal form for context-free languages

Every [context-free language](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) $L$ over a finite alphabet $\Sigma$ is accepted by a nondeterministic pushdown automaton of the following form.

The automaton has finitely many states and stack symbols. It uses the stack operations of a
[visibly pushdown automaton](visibly-pushdown-automata.md), but different transitions on the same input letter may use different operations.
Each transition consumes one letter and selects a next state. It either pushes one symbol other than the bottom marker,
reads and pops the top symbol, or leaves the stack untouched. Only a pop transition can inspect the top;
at the bottom marker it reads the marker without removing it. There are no $\varepsilon$-moves.

A word belongs to $L$ exactly when some run starts in an initial state with just the bottom marker
and finishes the word in a final state, with no condition on the remaining stack. In particular,
$\varepsilon \in L$ exactly when some initial state is final.

## Depends on

- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)

## Proof depends on

- [Greibach normal form: every context-free grammar has an equivalent one](../../context-free-grammars-and-parsing/greibach-normal-form/exists-greibach-normal-form.md)
- [The grammar-simulating pushdown automaton accepts the grammar's language](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/cfg-pda-accepts.md)

## Expansion

This page becomes ready once a source or a Lean proof establishes this real-time pushdown normal form.
Alur and Madhusudan assume it without a separate proof (STOC 2004 full version, proof of Proposition 1, p. 5;
JACM 2009, proof of Theorem 5.2, pp. 26–27).

## Sources

- R. Alur and P. Madhusudan, *Visibly pushdown languages*, STOC 2004, full version of 22 August 2005, §2.1, Definition 1 and the proof of Proposition 1, pp. 4–5 (stack operations and the normal form used for the embedding).
- R. Alur and P. Madhusudan, *Adding nesting structure to words*, Journal of the ACM 56(3), 2009, §5.1, proof of Theorem 5.2, pp. 26–27 of the author version (the normal form is assumed without a separate proof).
