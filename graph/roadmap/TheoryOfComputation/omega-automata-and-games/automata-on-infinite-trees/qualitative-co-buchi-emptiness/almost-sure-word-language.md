# Almost-sure co-Büchi acceptance of an infinite word

Let $A$ be a probabilistic word automaton over a finite alphabet $\Sigma$, with finite state set $Q$, initial state $q_{\mathrm{in}}$, and transition distributions $\delta(p,a)$. For $w=w_0w_1\ldots\in\Sigma^\omega$, start in $X_0=q_{\mathrm{in}}$ and at time $n$ choose $X_{n+1}$ from $\delta(X_n,w_n)$. Write $P_A^w$ for the resulting run law: it is the law of the first-coordinate sequence of the chain on $Q\times\mathbb N$ that starts at $(q_{\mathrm{in}},0)$ and moves from $(p,n)$ to $(q,n+1)$ with probability $\delta(p,w_n)(q)$. For $F\subseteq Q$, the almost-sure co-Büchi language $L_{\mathrm w}(A,F)$ consists of the words $w$ for which

$$
P_A^w\bigl(\{(X_n): X_n\in F\text{ for only finitely many }n\}\bigr)=1.
$$

## Depends on

- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §§2.3–2.4 (the word-induced Markov chain and co-Büchi language).
