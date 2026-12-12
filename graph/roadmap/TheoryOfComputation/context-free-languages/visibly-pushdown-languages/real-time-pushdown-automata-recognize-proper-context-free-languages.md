# Real-time pushdown automata recognize the proper context-free languages

A *proper context-free language* is a [context-free language](../grammars-and-pushdown-automata/context-free-languages.md) that does not contain the empty word. A pushdown automaton is *real-time* when every transition consumes one input letter, so it has no $\varepsilon$-transitions.

Here a real-time pushdown automaton has finitely many states, a finite stack alphabet with a distinguished initial stack symbol, and transitions that read the current top stack symbol while consuming one input letter and replace that symbol by a finite stack word. It accepts by final state, with no condition on the final stack.

**Theorem (Autebert, Berstel and Boasson).** The languages recognized by nondeterministic real-time pushdown automata are exactly the proper context-free languages.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Pushdown automaton](../grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Language accepted by final state](../../../ComputerScience/program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/accepts-by-final-state.md)

## Proof depends on

- [Every context-free grammar has an equivalent grammar in Greibach normal form](../grammars-and-pushdown-automata/greibach-normal-form/exists-greibach-normal-form.md)

## Sources

- J.-M. Autebert, J. Berstel and L. Boasson, "Context-Free Languages and Pushdown Automata", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 111–174, doi:[10.1007/978-3-642-59136-5_3](https://doi.org/10.1007/978-3-642-59136-5_3): the real-time PDA characterization following the discussion of Greibach normal form, printed p. 144 (p. 34 of the chapter copy).
