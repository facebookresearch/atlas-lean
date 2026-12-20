# Quantitative language of an automaton

A weighted automaton maps each word to the largest value of its accepting runs on it, or to an undefined value
$\bot$, below every rational, when it has none.

**Setting.** Let $V \in \{\mathrm{Sum}, \mathrm{Avg}, \mathrm{Ratio}\}$. A *$V$-automaton* is a
[Weighted automaton with a terminal symbol](weighted-automaton-with-a-terminal-symbol.md)
$A = (Q, q_I, F, \delta, \gamma)$ whose weights are those of $V$ (integers for $\mathrm{Sum}$ and $\mathrm{Avg}$, pairs
$(r, c)$ of naturals with $c > 0$ for $\mathrm{Ratio}$). The set $Q$ of states is finite, so a word has finitely many
runs, and equality of states and of letters is decidable.

**Runs.** A run of $A$ on a nonempty word $w = \sigma_0 \cdots \sigma_n$ over $\Sigma$ is a sequence of states
$q_0 \cdots q_{n+1}$ with $q_0 = q_I$ and $(q_i, \sigma_i, q_{i+1}) \in \delta$ for every $i \le n$; it is accepting when
$q_{n+1} \in F$. The empty word has no run. The value of an accepting run is the
[Value of a weight sequence](value-of-a-weight-sequence.md) of its weights
$\gamma(q_0, \sigma_0, q_1), \dots, \gamma(q_n, \sigma_n, q_{n+1})$ under $V$.

**Definition.** The *quantitative language* of $A$ maps each word $w$ to

$$
L_A(w) = \max \{ v \mid v \text{ is the value of an accepting run of } A \text{ on } w \} \in \mathbb{Q} \cup \{\bot\},
$$

with $\max \emptyset = \bot$, the undefined value, and $\bot < v$ for every rational $v$. The source defines $L_A$ on the
words $u \dashv$ with no $\dashv$ in $u$; here $w$ ranges over all finite words over $\Sigma$. For the form of a word
with an accepting run, see [Terminated words](../part-02/terminated-of-is-accepting-run.md).

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 2, pp. 5–6 (runs, accepting runs, the induced relation $R^V_A$ and the quantitative language $L_A$).
