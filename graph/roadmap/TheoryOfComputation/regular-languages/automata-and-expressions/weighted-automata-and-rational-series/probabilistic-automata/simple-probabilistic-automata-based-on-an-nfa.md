# Simple probabilistic automata and the NFA they are based on

A *probabilistic automaton* given over an NFA has the data $\mathcal{P} = (\Sigma, Q, q_0, \Delta, F, \Theta)$: the NFA $\mathcal{A} = (\Sigma, Q, q_0, \Delta, F)$ of [stochastic resolvers and $\lambda$-resolvability](stochastic-resolvers-and-lambda-resolvability.md), together with an assignment $\Theta : \Delta \to [0, 1]$ such that

$$
\sum_{q : (p, \sigma, q) \in \Delta} \Theta(p, \sigma, q) = 1
$$

for every state $p$ and letter $\sigma$, so that every pair $(p, \sigma)$ has a transition (a missing pair is completed by the sink). The value $\Theta(p, \sigma, q)$ is the probability of moving from $p$ to $q$ on reading $\sigma$. The NFA $\mathcal{A}$ is the *underlying NFA* of $\mathcal{P}$, and $\mathcal{P}$ is *based on* $\mathcal{A}$; transitions of probability $0$ are left out of $\Delta$, so every transition of $\mathcal{A}$ has positive probability. The automaton $\mathcal{P}$ accepts a word $w$ with probability

$$
\mathcal{P}(w) = \sum_{\tau_1 \cdots \tau_n} \; \prod_{i=1}^{n} \Theta(\tau_i),
$$

the sum over the accepting runs $\tau_1 \cdots \tau_n$ of $\mathcal{A}$ on $w$, and for a threshold $\lambda \in [0, 1]$ the language $L(\mathcal{P}_{\ge \lambda})$ is $\{w \in \Sigma^* : \mathcal{P}(w) \ge \lambda\}$.

The probabilistic automaton $\mathcal{P}$ is *simple* if every transition probability $\Theta(\tau)$ lies in $\{0, \tfrac{1}{2}, 1\}$. Since the probabilities of the transitions with a given state and letter add up to $1$, each state $p$ and letter $\sigma$ then has either exactly one transition $(p, \sigma, q)$, of probability $1$, or exactly two, each of probability $\tfrac{1}{2}$.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Stochastic resolvers and λ-resolvability](stochastic-resolvers-and-lambda-resolvability.md)

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 2, "Probabilistic Finite Automata" (the assignment $\Theta$, "based on", the underlying NFA, the acceptance probability, simple PFAs, the convention that transitions of probability $0$ are left out, and footnote 1 on the sink) and the paragraph after Theorem 2 in Section 3 (a simple PFA has, for each state and letter, one transition of probability $1$ or two of probability $\tfrac{1}{2}$).
