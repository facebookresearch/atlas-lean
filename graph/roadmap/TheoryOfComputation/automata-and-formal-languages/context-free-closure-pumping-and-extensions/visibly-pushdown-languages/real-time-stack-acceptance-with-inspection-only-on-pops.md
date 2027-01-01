# Real-time stack acceptance with inspection only on pops

Let $L$ be a context-free language over a finite alphabet $\Sigma$. There exists a nondeterministic automaton of the following form that accepts exactly $L$. It has a finite state set $Q$, sets $I,F\subseteq Q$ of initial and final states, and one stack with finitely many ordinary symbols and a separate bottom marker $\bot$.

Each transition consumes one input letter, selects a next state and performs one of these operations:

- Push one ordinary symbol without inspecting the stack.
- Read the top and pop it if it is an ordinary symbol. If the top is $\bot$, leave it in place.
- Leave the stack unchanged without inspecting it.

There are no $\varepsilon$-transitions. Different transitions on the same letter may use different operations.

A word belongs to $L$ if and only if some run starts in $I$ with just $\bot$ on the stack and finishes the entire word in $F$, with no test on the remaining stack. In particular, $\varepsilon\in L$ if and only if $I\cap F\ne\varnothing$.

## Depends on

- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md): the stack operations and acceptance convention, not the partition of the alphabet.

## Proof depends on

- [Greibach normal form: every context-free grammar has an equivalent one](../../context-free-grammars-and-parsing/greibach-normal-form/exists-greibach-normal-form.md): a separate grammar conversion.
- [The pushdown automaton simulating a context-free grammar](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/cfg-pda.md)
- [The grammar-simulating pushdown automaton accepts the grammar's language](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/cfg-pda-accepts.md): acceptance by empty stack in the grammar simulation.
- [Bounded front buffer for a terminal-first grammar](bounded-front-buffer-for-a-terminal-first-grammar.md)

## Sources

The normal form is derived here. The following references are for its use in the embedding, not for a proof of the normalization.

- R. Alur and P. Madhusudan, *Visibly pushdown languages*, STOC 2004, full version of 22 August 2005, §2.1, Definition 1 and the proof of Proposition 1, pp. 4–5 (stack operations and the normal form used for the embedding) (not read; unverified).
- R. Alur and P. Madhusudan, *Adding nesting structure to words*, Journal of the ACM 56(3), 2009, §5.1, proof of Theorem 5.2, pp. 26–27 of the author version (the normal form is assumed without a separate proof) (not read; unverified).
