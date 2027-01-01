# Büchi and co-Büchi visibly pushdown automata

Visibly pushdown automata read on infinite words accept with a Büchi or a co-Büchi condition on their states; a deterministic one has at most one run on each word, and a universal one accepts a word when all its runs are accepting.

Fix a finite alphabet $\Sigma$ and let $\hat\Sigma = \Sigma \times \{\mathit{call}, \mathit{ret}, \mathit{int}\}$, a pushdown alphabet whose calls, returns and local actions are the letters tagged $\mathit{call}$, $\mathit{ret}$ and $\mathit{int}$. A [visibly pushdown automaton](visibly-pushdown-automata.md) over $\hat\Sigma$ is a tuple $P = (Q, Q_0, \hat\Sigma, \Gamma \cup \{\gamma_\bot\}, \delta, F)$ with a finite set $Q$ of states, a set $Q_0 \subseteq Q$ of initial states, a finite stack alphabet $\Gamma$, a bottom symbol $\gamma_\bot \notin \Gamma$, a set $F \subseteq Q$, and a set $\delta = \delta_{\mathit{int}} \cup \delta_{\mathit{push}} \cup \delta_{\mathit{pop}}$ of transitions with

- $\delta_{\mathit{int}} \subseteq Q \times (\Sigma \times \{\mathit{int}\}) \times Q$, which leave the stack unchanged;
- $\delta_{\mathit{push}} \subseteq Q \times (\Sigma \times \{\mathit{call}\}) \times \Gamma \times Q$, which push the given symbol of $\Gamma$;
- $\delta_{\mathit{pop}} \subseteq Q \times (\Sigma \times \{\mathit{ret}\}) \times (\Gamma \cup \{\gamma_\bot\}) \times Q$, which apply when the given symbol is on top of the stack and pop it, except that a pop on $\gamma_\bot$ leaves the stack unchanged.

A *configuration* is a pair $(\alpha, q)$ of a stack $\alpha \in \Gamma^* \gamma_\bot$ and a state $q \in Q$, and it is *initial* when $\alpha = \gamma_\bot$ and $q \in Q_0$. A *run* of $P$ on an infinite word $\sigma_0 \sigma_1 \cdots$ over $\hat\Sigma$ is an infinite sequence of configurations $(\alpha_0, q_0)(\alpha_1, q_1) \cdots$ whose first configuration is initial and in which each $(\alpha_{i+1}, q_{i+1})$ results from $(\alpha_i, q_i)$ by a transition on $\sigma_i$.

- A run satisfies the *Büchi* condition if $q_i \in F$ for infinitely many $i$, and the *co-Büchi* condition if there is a $j$ with $q_i \notin F$ for every $i > j$. A *Büchi* or *co-Büchi* visibly pushdown automaton is one read with that condition.
- $P$ is *deterministic* if $|Q_0| = 1$, each state has at most one transition on each letter tagged $\mathit{call}$ or $\mathit{int}$, and at most one transition on each letter tagged $\mathit{ret}$ and each symbol of $\Gamma \cup \{\gamma_\bot\}$; then each word has at most one run.
- A deterministic or nondeterministic $P$ *accepts* an infinite word if some run on it satisfies its condition. A *universal* $P$ accepts an infinite word if every run on it satisfies its condition.

## Depends on

- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)

## Proof depends on

None.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 4, visibly pushdown automata over the tagged alphabet, configurations, runs, the Büchi and co-Büchi conditions, determinism, and acceptance by deterministic, nondeterministic and universal automata (pp. 265–266).
