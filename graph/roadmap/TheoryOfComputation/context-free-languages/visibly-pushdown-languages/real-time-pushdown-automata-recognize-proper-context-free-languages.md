# Real-time pushdown automata recognize the proper context-free languages

A *proper context-free language* is a [context-free language](../grammars-and-pushdown-automata/context-free-languages.md) that does not contain the empty word. A pushdown automaton is *real-time* when every transition consumes one input letter, so it has no $\varepsilon$-transitions.

Here a real-time pushdown automaton has finitely many states, a finite stack alphabet with a distinguished initial stack symbol, and transitions that read the current top stack symbol while consuming one input letter and replace that symbol by a finite stack word. It [accepts by empty stack](../grammars-and-pushdown-automata/pushdown-automata/accepts.md).

**Theorem.** The languages recognized by nondeterministic real-time pushdown automata are exactly the proper context-free languages. Moreover, every proper context-free language is recognized by a one-state real-time pushdown automaton in quadratic form: each transition replaces the top stack symbol by at most two stack symbols.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Pushdown automaton](../grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Language accepted by a pushdown automaton](../grammars-and-pushdown-automata/pushdown-automata/accepts.md)

## Proof depends on

- [Existence of reduced grammars](../grammars-and-pushdown-automata/elimination-of-empty-and-unit-productions/exists-reduced-grammar.md)
- [Quadratic Greibach normal form for proper context-free grammars](../grammars-and-pushdown-automata/greibach-normal-form/exists-quadratic-greibach-normal-form.md)
- [Finite pushdown automata accept context-free languages](../grammars-and-pushdown-automata/pushdown-automata-and-context-free-grammars/is-context-free-accepts.md)

## Sources

- J.-M. Autebert, J. Berstel and L. Boasson, "Context-Free Languages and Pushdown Automata", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 111–174, doi:[10.1007/978-3-642-59136-5_3](https://doi.org/10.1007/978-3-642-59136-5_3): §5.1, the definitions of real-time, simple and quadratic-form pushdown machines on printed pp. 139–140; the grammar-to-one-state-automaton construction in the proof of Theorem 5.1 on printed p. 142; and the proper-language characterization after Example 5.2 on printed p. 143.
