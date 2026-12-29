# The parameterized model-checking problem for rendezvous–broadcast systems

Let $P$ be an [RB-template](rb-systems.md) with atomic propositions $AP$. A *specification of infinite executions* is a set $W$ of infinite words over the alphabet $2^{AP}$, given either by a nondeterministic Büchi automaton with finitely many states over the alphabet $2^{AP}$, as the set of words it [accepts](../../emptiness-of-b-chi-automata/mem-language-iff.md), or by a [formula of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md) (LTL) over $AP$, as the set of infinite words that [satisfy](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md) it, an atom $p$ being true at a letter $\sigma \subseteq AP$ exactly when $p \in \sigma$. A *specification of finite executions* is a set $W$ of finite words over $2^{AP}$, given either by a [nondeterministic finite automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md) over the alphabet $2^{AP}$, as the set of words it accepts, or by a formula of LTL over finite traces (LTLf). An LTLf formula has the syntax of LTL. On a finite word $\tau = \tau_0 \tau_1 \cdots \tau_{\ell-1}$ with $\ell \ge 1$, whose positions are $0, \ldots, \ell - 1$, it is evaluated position by position: an atom $p$ holds at position $n$ exactly when $p \in \tau_n$; the Boolean connectives are read as usual; $\mathbf{X}\,\varphi$ holds at $n$ exactly when $n + 1 \le \ell - 1$ and $\varphi$ holds at $n + 1$, so it fails at the last position; and $\varphi \mathbin{\mathbf{U}} \psi$ holds at $n$ exactly when $\psi$ holds at some position $m$ with $n \le m \le \ell - 1$ and $\varphi$ holds at every position $j$ with $n \le j < m$. The word $\tau$ satisfies the formula when the formula holds at position $0$. Executions are nonempty words.

For one of these four specification formalisms $\mathcal F$, the *parameterized model-checking problem* for $\mathcal F$, abbreviated PMCP, asks, given an RB-template $P$, with its number $k$ and its rendezvous actions with their numbers of participants, and a specification $W$ in $\mathcal F$, whether every execution of $P^\infty$ of the matching kind belongs to $W$: whether $\mathrm{exec}\text{-}\mathrm{inf}(P^\infty) \subseteq W$ for a specification of infinite executions, and whether $\mathrm{exec}\text{-}\mathrm{fin}(P^\infty) \subseteq W$ for one of finite executions. Thus a yes-instance meets the specification in systems of every size.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §2.2, pp. 27:7–27:8 (nondeterministic finite and Büchi automata), §2.3, pp. 27:8–27:9 (LTL and LTLf) and §3.4, Definition 3.6, p. 27:12 (the PMCP).
