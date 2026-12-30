# Negation of a mean-payoff automaton expression

Every mean-payoff automaton expression has a counterpart, computed from it, whose quantitative language is the negation of its own.

**Theorem.** For a [mean-payoff automaton expression](mean-payoff-automaton-expression.md) $E$ over $\Sigma$, let $-E$ be obtained from $E$ by exchanging $\max$ and $\min$, keeping $\mathrm{sum}$, and replacing each automaton by the automaton with the same states and transitions and the opposite weights, read in the other mode of [Eval](mean-payoff-value-of-a-real-sequence.md). Then $L_{-E}(w) = -L_E(w)$ for every $w \in \Sigma^\omega$.

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)
- [Automaton](weighted-automaton-with-rational-weights.md)
- [Eval](mean-payoff-value-of-a-real-sequence.md)

## Proof depends on

- [Score deterministic](../score-deterministic.md)

## Expansion

A good expansion adds a page for: the upper mean payoff of a sequence is minus the lower mean payoff of its negation.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the complement $-L$ of a quantitative language $L$ (§2, p. 4); the closure of mean-payoff automaton expressions under complement, with the exchange of the two modes for deterministic automata (§2, p. 6). <https://arxiv.org/abs/1006.1492v1>
