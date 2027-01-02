# Real-time deterministic one-counter automaton

A **real-time deterministic one-counter automaton** (DCA) is a tuple $M=(Q,\Sigma,\delta,q_0,F)$ with a finite set $Q$ of states, a finite input alphabet $\Sigma$, an initial state $q_0\in Q$, a set $F\subseteq Q$ of final states and a function

$$
\delta:Q\times\Sigma\times\{0,+\}\to Q\times\mathbb N .
$$

A configuration is a pair $(q,c)$ of a state and a counter value $c\in\mathbb N$. Reading a letter $\sigma$ changes it as follows:

- from $(q,0)$ with $\delta(q,\sigma,0)=(q',k)$ to $(q',k)$;
- from $(q,c)$, $c\ge1$, with $\delta(q,\sigma,+)=(q',k)$ to $(q',c-1+k)$.

So each step consumes one letter, $\delta$ is defined everywhere, and the automaton only sees whether the counter is zero. This is a [deterministic pushdown automaton](../../context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md) without $\varepsilon$-transitions and with one stack symbol $1$ above a permanent bottom symbol: the value $c$ stands for $c$ symbols $1$ on the stack, and one step replaces the top symbol by $k$ symbols $1$, or puts $k$ of them on the bottom symbol.

The language $L(M)$ is the set of words $w\in\Sigma^*$ whose run from $(q_0,0)$ ends in a configuration $(q,c)$ with $q\in F$; the value of $c$ does not matter. The deterministic one-counter automata of [the acceptance concept for a one-counter language](../../../../Logic/modal-logic/propositional-dynamic-logic/undecidable-alc-vpl-with-self-or-nominals/one-counter-acceptance-concept.md) may in addition make steps that consume no letter.

## Depends on

- [Deterministic pushdown automaton](../../context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)

## Expansion

Compare the definition with Section 2 of the cited paper, which uses stack words instead of a counter value.

## Sources

- H. Fernau, P. Wolf and T. Yamakami, "Synchronizing deterministic push-down automata can be really hard", *Information and Computation* 295, 2023, article 105089, doi:[10.1016/j.ic.2023.105089](https://doi.org/10.1016/j.ic.2023.105089); in the numbering of arXiv:2005.01381v3, Section 2 (not read; unverified), for the model.
