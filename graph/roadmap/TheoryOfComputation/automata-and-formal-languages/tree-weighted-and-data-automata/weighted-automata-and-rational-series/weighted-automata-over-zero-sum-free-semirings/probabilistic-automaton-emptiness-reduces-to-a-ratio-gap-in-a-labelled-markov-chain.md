# Probabilistic-automaton emptiness reduces to an unbounded ratio in a labeled Markov chain

Let $\mathcal A = \langle Q, \{a, b\}, M, F\rangle$ be a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with start state $q_s \notin F$ and acceptance probability $P_{\mathcal A}$. Let $\mathcal L$ be the labeled Markov chain with states $Q \uplus \{s, s', s_0, t\}$, letters $a, b, \mathrm{acc}, \mathrm{rej}, \vdash$, single final state $t$ and transitions: $q \xrightarrow{x} q'$ with weight $\frac14 M(x)(q, q')$ for $q, q' \in Q$ and $x \in \{a, b\}$; $q \xrightarrow{\mathrm{acc}} q_s$ with weight $\frac12$ for $q \in F$; $q \xrightarrow{\mathrm{rej}} t$ with weight $\frac12$ for $q \in Q \setminus F$; $s_0 \xrightarrow{x} s_0$ with weight $\frac14$ for $x \in \{a, b, \mathrm{acc}\}$ and $s_0 \xrightarrow{\mathrm{rej}} t$ with weight $\frac14$; $s \xrightarrow{\vdash} s_0$ and $s \xrightarrow{\vdash} q_s$ with weight $\frac12$ each; and $s' \xrightarrow{\vdash} s_0$ with weight $1$. Write $f_p(w)$ for the weight of a word $w$ from state $p$, its behavior as a [weighted automaton](../part-01/weighted-automata-over-a-semiring.md) started in $p$, and $r(p, p') = \sup_{w} f_p(w) / f_{p'}(w)$. If $P_{\mathcal A}(w) > \frac12$ for some word $w$, then $r(s, s') = \infty$; if $P_{\mathcal A}(w) \le \frac12$ for every word $w$, then $r(s, s') \le 2$. In either case $r(s', s) \le 2$.

## Depends on

- [Weighted automata over a semiring](../part-01/weighted-automata-over-a-semiring.md)
- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Expansion

- Define labeled Markov chains (Chistikov, Kiefer, Murawski and Purser, Section 2).

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, "The Big-O Problem", *Logical Methods in Computer Science* 18(1):40, 2022, doi:10.46298/lmcs-18(1:40)2022; read as arXiv:2007.07694v6, <https://arxiv.org/abs/2007.07694v6>: Section 2, Construction 4.5 and Lemma 4.6 with its proof.
