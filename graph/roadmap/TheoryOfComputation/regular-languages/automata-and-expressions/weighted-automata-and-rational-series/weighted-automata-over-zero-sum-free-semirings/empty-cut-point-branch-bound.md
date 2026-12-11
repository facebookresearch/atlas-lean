# The branch weight bound for an empty cut-point language

Let $q_s$ and $s_0$ be the simulating and looping branch states of the reduction chain for a probabilistic automaton $\mathcal A$ over $\Sigma=\{a,b\}$ with a nonaccepting start state. Suppose that its acceptance probability satisfies $\mathbb P_{\mathcal A}(u)\le 1/2$ for every $u\in\Sigma^*$. For $n\ge 0$ and $w_1,\ldots,w_{n+1}\in\Sigma^*$, put

$$
w'=(w_1\,\mathrm{acc})\cdots(w_n\,\mathrm{acc})(w_{n+1}\,\mathrm{rej}).
$$

The word weights in the two branches satisfy $f_{q_s}(w')/f_{s_0}(w')\le 2$.

## Depends on

- [The labeled Markov chain for the cut-point emptiness reduction](cut-point-reduction-chain.md)
- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), proof of Lemma 4.6, equations (4.3)–(4.4), p. 40:12.
