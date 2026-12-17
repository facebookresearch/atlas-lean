# Probabilistic-automaton emptiness reduces to an unbounded ratio in a labeled Markov chain

Let $\mathcal A = \langle Q, \{a, b\}, M, F\rangle$ be a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with start state $q_s \notin F$ and acceptance probability $P_{\mathcal A}$. A *labeled Markov chain* is a non-negative [weighted automaton](../part-01/weighted-automata-over-a-semiring.md) $\langle Q', \Sigma, M', F'\rangle$ in which $\sum_{q'' \in Q'} \sum_{x \in \Sigma} M'(x)(q, q'') = 1$ for every state $q \notin F'$ and no final state has a transition of positive weight. Let $\mathcal L$ be the labeled Markov chain with states $Q \uplus \{s, s', s_0, t\}$, letters $a, b, \mathrm{acc}, \mathrm{rej}, \vdash$, single final state $t$ and transitions: $q \xrightarrow{x} q'$ with weight $\frac14 M(x)(q, q')$ for $q, q' \in Q$ and $x \in \{a, b\}$; $q \xrightarrow{\mathrm{acc}} q_s$ with weight $\frac12$ for $q \in F$; $q \xrightarrow{\mathrm{rej}} t$ with weight $\frac12$ for $q \in Q \setminus F$; $s_0 \xrightarrow{x} s_0$ with weight $\frac14$ for $x \in \{a, b, \mathrm{acc}\}$ and $s_0 \xrightarrow{\mathrm{rej}} t$ with weight $\frac14$; $s \xrightarrow{\vdash} s_0$ and $s \xrightarrow{\vdash} q_s$ with weight $\frac12$ each; and $s' \xrightarrow{\vdash} s_0$ with weight $1$. Write $f_p(w)$ for the weight of a word $w$ from state $p$, its behavior as a [weighted automaton](../part-01/weighted-automata-over-a-semiring.md) started in $p$, and $r(p, p') = \sup_{w} f_p(w) / f_{p'}(w)$. If $P_{\mathcal A}(w) > \frac12$ for some word $w$, then $r(s, s') = \infty$; if $P_{\mathcal A}(w) \le \frac12$ for every word $w$, then $r(s, s') \le 2$. In either case $r(s', s) \le 2$.

## Depends on

- [Weighted automata over a semiring](../part-01/weighted-automata-over-a-semiring.md)
- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Expansion

- Prove that for every word $w'$, $f_s(\vdash w') / f_{s'}(\vdash w') = \frac12 + \frac12 f_{q_s}(w') / f_{s_0}(w')$ whenever $f_{s_0}(w') > 0$ (Chistikov, Kiefer, Murawski and Purser, 2022, arXiv:2007.07694v6, proof of Lemma 4.6).
- Prove that if $P_{\mathcal A}(w) > \frac12$, then the words $w'_i = (w\,\mathrm{acc})^i\,\mathrm{rej}$ satisfy $f_{q_s}(w'_i) / f_{s_0}(w'_i) = 2\,(2 P_{\mathcal A}(w))^i$ (Chistikov, Kiefer, Murawski and Purser, 2022, arXiv:2007.07694v6, proof of Lemma 4.6).
- Prove that if $P_{\mathcal A}(w) \le \frac12$ for every word $w$ over $\{a, b\}$, then $f_{q_s}(w') \le 2 f_{s_0}(w')$ for every word $w' = (w_1\,\mathrm{acc}) \cdots (w_n\,\mathrm{acc})(w_{n+1}\,\mathrm{rej})$ with $w_1, \ldots, w_{n+1} \in \{a, b\}^*$ (Chistikov, Kiefer, Murawski and Purser, 2022, arXiv:2007.07694v6, proof of Lemma 4.6).
- Prove that $f_{s'}(w) \le 2 f_s(w)$ for every word $w$ (stated without proof in Chistikov, Kiefer, Murawski and Purser, 2022, arXiv:2007.07694v6, Lemma 4.6).

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, "The Big-O Problem", *Logical Methods in Computer Science* 18(1):40, 2022, doi:10.46298/lmcs-18(1:40)2022; read as arXiv:2007.07694v6, <https://arxiv.org/abs/2007.07694v6>: Section 2, Construction 4.5 and Lemma 4.6 with its proof.
- arXiv:2007.07694v6 (2022), read; published as D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, *The Big-O Problem*, Logical Methods in Computer Science 18(1) (2022), paper 40. The step locators follow the arXiv version.
