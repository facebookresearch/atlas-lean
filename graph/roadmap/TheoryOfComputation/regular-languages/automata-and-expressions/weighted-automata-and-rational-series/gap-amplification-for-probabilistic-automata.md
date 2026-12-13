# Gap amplification for probabilistic automata

Let $\mathcal A$ be a [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) with $d$ states, alphabet $\Sigma$, rational stochastic transition matrices and a rational initial distribution. Allow a rational output value $f_i\in[0,1]$ at each state $i$: the acceptance probability $P_{\mathcal A}(u)$ is the expected output after reading $u$. A set of accepting states is the case where each $f_i$ is zero or one.

For rational thresholds $0\le a\le 1$ and $0<b<1$, one can effectively construct an automaton $\mathcal B$ with rational transitions, $2d+3$ states, a single start state and a single accepting state. Its alphabet $\Gamma$ adds two fresh letters to $\Sigma$. It satisfies both implications:

- If $P_{\mathcal A}(u)\le a$ for every $u\in\Sigma^*$, then $P_{\mathcal B}(v)\le b$ for every $v\in\Gamma^*$.
- If $P_{\mathcal A}(u)>a$ for some $u\in\Sigma^*$, then for every $\varepsilon>0$ there is a $v\in\Gamma^*$ with $P_{\mathcal B}(v)>1-\varepsilon$.

The second conclusion does not require any word to be accepted with probability one. In the construction the two new letters separate trials and rounds: repeating a successful word makes acceptance increasingly likely **conditional on a decision**, and repeating the round makes the probability of no decision tend to zero.

## Depends on

- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [Convergence of a geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- Günter Rote, [“Probabilistic Finite Automaton Emptiness Is Undecidable for a Fixed Automaton”](https://doi.org/10.4230/LIPIcs.MFCS.2025.86), *MFCS 2025*, LIPIcs 345, article 86, §5.1, Theorem 7 and the paragraph immediately following it. Gimbert and Oualhadj proved the case $a=b=1/2$ in 2010; Rote gives the two-threshold formulation and the explicit count of $2d+3$ states. The rational-parameter case above uses only rational transition probabilities; see the construction in [the full version](https://arxiv.org/abs/2412.05198v1), Appendix A, Eqs. (17)–(19) and Table 2.
