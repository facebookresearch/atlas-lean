# Emptiness reduces to the two-tier value-1 problem for probabilistic automata

Let $\mathcal A$ be a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with finite state set $Q$, alphabet $A$, transition function $\varphi$, initial state $q_0$ and final states $F$, whose transition probabilities lie in $\{0, \tfrac12, 1\}$ and whose initial state has no incoming transitions, with acceptance probabilities $P_{\mathcal A}(w)$. Let $\mathcal B$ be the probabilistic automaton with alphabet $A \sqcup \{\mathrm{check}, \mathrm{end}\}$, states $Q \times \{L, R\} \sqcup \{p_0, \bot, q_F\}$, initial state $p_0$ and only final state $q_F$, whose transitions are: $\mathrm{check}$ sends $p_0$ to $(q_0, L)$ and $(q_0, R)$ with probability $\tfrac12$ each; a letter $a \in A$ sends $(q, d)$ to $(q', d)$ with probability $\varphi(q, a)(q')$; $\mathrm{check}$ sends $(q_0, L)$ to $q_F$ and $(q_0, R)$ to $\bot$; $\mathrm{end}$ sends $(q, L)$ to $(q_0, L)$ if $q \in F$ and to $p_0$ otherwise, and sends $(q, R)$ to $p_0$ if $q \in F$ and to $(q_0, R)$ otherwise; every letter other than $\mathrm{check}$ keeps $p_0$ at $p_0$; every letter keeps $q_F$ at $q_F$; and every other transition goes to $\bot$. Then some finite word $w$ over $A$ has $P_{\mathcal A}(w) > \tfrac12$ if and only if there are finite words $u, v$ over the alphabet of $\mathcal B$ with

$$\lim_{n \to \infty} P_{\mathcal B}\bigl((u v^n)^{2^n}\bigr) = 1.$$

## Proof sketch

Suppose that $x = P_{\mathcal A}(w) > \tfrac12$ for some word $w$ over $A$, and take $u = \mathrm{check}$ and $v = w\,\mathrm{end}$. Reading $\mathrm{check}\,(w\,\mathrm{end})^n$ from $p_0$ leads to $(q_0, L)$ with probability $a = \tfrac12 x^n$, to $(q_0, R)$ with probability $b = \tfrac12 (1 - x)^n$, and otherwise back to $p_0$, which the letters of $A$ and $\mathrm{end}$ do not leave. The next $\mathrm{check}$ moves the first part to $q_F$ and the second to $\bot$. So $(u v^n)^{2^n}$ is accepted with probability $\frac{a}{a + b}\bigl(1 - (1 - a - b)^{2^n - 1}\bigr)$, which tends to $1$, since $b / a = ((1 - x) / x)^n$ tends to $0$ and $2^n a = \tfrac12 (2x)^n$ tends to infinity.

Conversely, suppose that $P_{\mathcal A}(w) \le \tfrac12$ for every word $w$ over $A$, and take any word over the alphabet of $\mathcal B$. What stands between two consecutive letters $\mathrm{check}$ has the form $w_1\,\mathrm{end} \cdots w_k\,\mathrm{end}\,w'$ with $k \ge 0$ and $w_1, \dots, w_k, w'$ over $A$. If $w'$ is empty, then of the probability that was in $p_0$ at the first of the two, the second moves the fraction $\tfrac12 \prod_{i} P_{\mathcal A}(w_i)$ to $q_F$ and the fraction $\tfrac12 \prod_{i} (1 - P_{\mathcal A}(w_i))$ to $\bot$, and the latter is at least as large. If $w'$ is not empty, the second moves nothing to $q_F$, because $q_0$ has no incoming transitions. So every $\mathrm{check}$ sends at least as much to $\bot$ as to $q_F$, and the word is accepted with probability at most $\tfrac12$.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Expansion

- Prove that if every word of the form $\mathrm{check} \cdot w_1 \cdot \mathrm{end} \cdots w_k \cdot \mathrm{end} \cdot w_0$, with $w_1, \dots, w_k$ over $A$ and $w_0$ over the alphabet of $\mathcal B$, is accepted by $\mathcal B$ with probability at most $\tfrac12$, then every word over the alphabet of $\mathcal B$ is accepted by $\mathcal B$ with probability at most $\tfrac12$ (stated without proof in Fijalkow, 2017, proof of Theorem 7).

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; read as arXiv:1501.02997v4, <https://arxiv.org/abs/1501.02997v4>: proof of Theorem 7. The construction here corrects the source's table of transitions, which lists no loops at $p_0$: with every transition that is not listed leading to $\bot$, the probability that $\mathrm{end}$ sends back to $p_0$ would be lost on the next letter other than $\mathrm{check}$.
