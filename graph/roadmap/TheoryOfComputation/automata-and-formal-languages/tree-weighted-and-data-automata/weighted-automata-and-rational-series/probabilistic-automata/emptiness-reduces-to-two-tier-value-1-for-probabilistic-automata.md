# Emptiness reduces to the two-tier value-1 problem for probabilistic automata

Let $\mathcal A$ be a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with finite state set $Q$, alphabet $A$, transition function $\varphi$, initial state $q_0$ and final states $F$, whose transition probabilities lie in $\{0, \tfrac12, 1\}$ and whose initial state has no incoming transitions, with acceptance probabilities $P_{\mathcal A}(w)$. Let $\mathcal B$ be the probabilistic automaton with alphabet $A \sqcup \{\mathrm{check}, \mathrm{end}\}$, states $Q \times \{L, R\} \sqcup \{p_0, \bot, q_F\}$, initial state $p_0$ and only final state $q_F$, whose transitions are: $\mathrm{check}$ sends $p_0$ to $(q_0, L)$ and $(q_0, R)$ with probability $\tfrac12$ each; a letter $a \in A$ sends $(q, d)$ to $(q', d)$ with probability $\varphi(q, a)(q')$; $\mathrm{check}$ sends $(q_0, L)$ to $q_F$ and $(q_0, R)$ to $\bot$; $\mathrm{end}$ sends $(q, L)$ to $(q_0, L)$ if $q \in F$ and to $p_0$ otherwise, and sends $(q, R)$ to $p_0$ if $q \in F$ and to $(q_0, R)$ otherwise; every letter keeps $q_F$ at $q_F$; and every other transition goes to $\bot$. Then some finite word $w$ over $A$ has $P_{\mathcal A}(w) > \tfrac12$ if and only if there are finite words $u, v$ over the alphabet of $\mathcal B$ with

$$\lim_{n \to \infty} P_{\mathcal B}\bigl((u v^n)^{2^n}\bigr) = 1.$$

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Expansion

- Prove that if every word of the form $\mathrm{check} \cdot w_1 \cdot \mathrm{end} \cdots w_k \cdot \mathrm{end} \cdot w_0$, with $w_1, \dots, w_k$ over $A$ and $w_0$ over the alphabet of $\mathcal B$, is accepted by $\mathcal B$ with probability at most $\tfrac12$, then every word over the alphabet of $\mathcal B$ is accepted by $\mathcal B$ with probability at most $\tfrac12$ (stated without proof in Fijalkow, 2017, proof of Theorem 7).

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; read as arXiv:1501.02997v4, <https://arxiv.org/abs/1501.02997v4>: proof of Theorem 7.
