# Cut-point emptiness distinguishes bounded from infinite ratio variation

Let $\mathcal A$ be a rational probabilistic automaton over the binary alphabet $\Sigma=\{a,b\}$ with accepting set $F$ and start state $q_s\notin F$. Write $\mathcal A\in\mathrm{Empty}$ if its acceptance probability satisfies $\mathbb P_{\mathcal A}(w)\le 1/2$ for all $w\in\Sigma^*$. Let $s,s'$ be the corresponding starting states of the labeled Markov chain constructed from $\mathcal A$, and $r$ the ratio variation function of that chain.

If $\mathcal A\notin\mathrm{Empty}$ then $r(s,s')=\infty$. If $\mathcal A\in\mathrm{Empty}$ then $r(s,s')\le 2$. In either case, $r(s',s)\le 2$.

## Depends on

- [The labeled Markov chain for the cut-point emptiness reduction](cut-point-reduction-chain.md)
- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [The ratio variation function of a labeled Markov chain](ratio-variation-of-trace-distributions.md)

## Proof depends on

- [The weight ratio for repeated accepting blocks](repeated-block-weight-ratio.md)
- [The branch weight bound for an empty cut-point language](empty-cut-point-branch-bound.md)
- [Ratio variation as a supremum over individual words](ratio-variation-over-individual-words.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Lemma 4.6, pp. 40:11–40:12; Properties 4.3 and the definition of $\mathrm{Empty}$ following Theorem 4.2, p. 40:9.
