# Final-state pushdown acceptors with moving accepting states

A *final-state pushdown acceptor with moving accepting states* has a finite input alphabet, a finite state set, a finite stack alphabet, an initial state and a set of accepting states; accepting states may still have outgoing moves. A word is accepted when some computation reads the whole word and ends in an accepting state.

Such a machine is *real-time* when every move reads exactly one input letter, *deterministic* when at most one move is available from each configuration, and *$k$-ambiguous* when every word has at most $k$ accepting computations. It is *$t$-reversal-bounded* when, along every computation whether accepting or not, the stack height changes at most $t$ times between non-decreasing and non-increasing.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: the Hopcroft–Ullman automaton convention in Section 2, pp. 3–4, and its use in the proof of Theorem 28, p. 17, where complements remain real-time DPDAs and the constructed language can equal the full free monoid.
