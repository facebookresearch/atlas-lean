# The weight ratio for repeated accepting blocks

Let $q_s$ and $s_0$ be the simulating and looping branch states of the reduction chain for a probabilistic automaton $\mathcal A$ over $\{a,b\}$ with a nonaccepting start state. If $w\in\{a,b\}^*$ is accepted by $\mathcal A$ with probability $\mathbb P_{\mathcal A}(w)>1/2$, put $w'_i=(w\,\mathrm{acc})^i\,\mathrm{rej}$. For each $i\in\mathbb N$, the ratio of its weights from the two branch states is

$$
\frac{f_{q_s}(w'_i)}{f_{s_0}(w'_i)}=2\bigl(2\mathbb P_{\mathcal A}(w)\bigr)^i.
$$

## Depends on

- [The labeled Markov chain for the cut-point emptiness reduction](cut-point-reduction-chain.md)
- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), proof of Lemma 4.6, equation (4.2), p. 40:11.
