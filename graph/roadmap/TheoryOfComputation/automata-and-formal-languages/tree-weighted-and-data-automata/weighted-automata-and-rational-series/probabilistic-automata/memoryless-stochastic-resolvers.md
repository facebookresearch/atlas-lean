# Memoryless stochastic resolvers of nondeterministic automata

Let $\mathcal A$ be a nondeterministic finite automaton with state set $Q$, one initial state, alphabet $\Sigma$ and transition set $\Delta\subseteq Q\times\Sigma\times Q$. Assume that $\mathcal A$ is *complete*: every state has at least one successor on each letter. A rejecting sink makes every automaton complete without changing its language.

A *memoryless stochastic resolver* for $\mathcal A$ is a map $\mathcal R\colon\Delta\to[0,1]$ with $\sum_q\mathcal R(p,\sigma,q)=1$ for every state $p$ and letter $\sigma$, where the sum runs over the successors $q$ of $p$ on $\sigma$. It turns $\mathcal A$ into the [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) $\mathcal P^{\mathcal A}_{\mathcal R}$ with the same states, initial state and accepting states, which moves from $p$ to $q$ on $\sigma$ with probability $\mathcal R(p,\sigma,q)$.

For $0<\lambda\le1$ the automaton $\mathcal A$ is *$\lambda$-resolvable* if it has a resolver $\mathcal R$ such that $\mathcal P^{\mathcal A}_{\mathcal R}$ accepts every word of $L(\mathcal A)$ with probability at least $\lambda$. Words outside $L(\mathcal A)$ are accepted with probability $0$, since every run of positive probability is a run of $\mathcal A$.

**Uniform resolver.** The *uniform resolver* of $\mathcal A$ gives all successors of $p$ on $\sigma$ the same probability. Call $\mathcal A$ *binary* if every state has one or two successors on each letter. Then the transition probabilities of the uniform resolver are $1$ and $\frac12$.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Expansion

Check the definitions of a stochastic resolver and of $\lambda$-resolvability against Section 2 of the cited paper, in particular how it treats automata that are not complete.

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32; in the numbering of arXiv:2504.10234v2, Section 2 (not read; unverified), for stochastic resolvers and $\lambda$-resolvability.
- The names *uniform resolver* and *binary automaton* are defined here.
