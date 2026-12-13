# Stochastic resolvers and λ-resolvability

A *nondeterministic finite automaton* (NFA) $\mathcal{A} = (\Sigma, Q, q_0, \Delta, F)$ has a finite alphabet $\Sigma$, a finite set $Q$ of states, an initial state $q_0 \in Q$, a set $F \subseteq Q$ of accepting states and a set $\Delta \subseteq Q \times \Sigma \times Q$ of transitions. A *run* of $\mathcal{A}$ on a word $w = \sigma_1 \cdots \sigma_n$ is a sequence of transitions $\tau_1 \cdots \tau_n$ with $\tau_i = (p_i, \sigma_i, q_i)$ and $q_i = p_{i+1}$; it is *accepting* if $p_1 = q_0$ and $q_n \in F$, and, by convention, for the empty word the empty run is accepting exactly when $q_0 \in F$. The language $L(\mathcal{A})$ is the set of words with an accepting run. A pair $(p, \sigma)$ of a state and a letter with no transition $(p, \sigma, q) \in \Delta$ is read as leading to an additional non-accepting sink state, which has a transition to itself on every letter.

A (memoryless) *stochastic resolver* for $\mathcal{A}$ is a map $R : \Delta \to [0, 1]$ such that

$$
\sum_{q : (p, \sigma, q) \in \Delta} R(p, \sigma, q) = 1
$$

for every pair $(p, \sigma)$ that has at least one transition; the transitions to the sink have probability $1$. A resolver turns $\mathcal{A}$ into a [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) $\mathcal{P}^{\mathcal{A}}_R$ on the same states (and the sink), with initial state $q_0$ and accepting states $F$, in which the transition $\tau$ has probability $R(\tau)$. It accepts a word $w$ with probability

$$
\mathcal{P}^{\mathcal{A}}_R(w) = \sum_{\tau_1 \cdots \tau_n} \; \prod_{i=1}^{n} R(\tau_i),
$$

the sum over the accepting runs $\tau_1 \cdots \tau_n$ of $\mathcal{A}$ on $w$ (the empty sum is $0$, and the empty run has probability $1$). For a threshold $\lambda \in [0, 1]$ let $L(\mathcal{P}^{\mathcal{A}}_{R, \ge \lambda}) = \{w \in \Sigma^* : \mathcal{P}^{\mathcal{A}}_R(w) \ge \lambda\}$.

The NFA $\mathcal{A}$ is *$\lambda$-resolvable* (memoryless stochastically resolvable with threshold $\lambda$) if there is a stochastic resolver $R$ for $\mathcal{A}$ with

$$
L(\mathcal{P}^{\mathcal{A}}_{R, \ge \lambda}) = L(\mathcal{A}).
$$

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)

## Remarks

The source's claims beyond the statement above. The source observes: "Fixing a memoryless resolver turns A into a probabilistic automaton P over the same set of states and where transitions that appear positively in P are also contained in A. Consequently then, for every threshold 0 < λ, the language L(P≥λ) is included in that of A." (Section 1, "Introduction"). It adds that "on finite words, 1-resolvable coincides with history-determinism" (Section 1).

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 2, "Nondeterministic Finite Automata" (NFAs, runs, accepted words), "Probabilistic Finite Automata" with its footnote 1 (the implicit non-accepting sink and the acceptance probability of a word) and "Stochastic Resolvers" (resolvers and $\lambda$-resolvability); Section 1 for the remarks above. The published definition of an accepting run mentions its first and last transitions, so the treatment of the empty word above is a convention.
