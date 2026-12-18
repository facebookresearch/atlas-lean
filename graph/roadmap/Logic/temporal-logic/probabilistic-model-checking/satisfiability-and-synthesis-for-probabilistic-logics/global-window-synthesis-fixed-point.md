# A greatest fixed point characterizes global window synthesis

Let $M$ be a finite Markov decision process with rational transitions and states labeled by subsets of a nonempty finite set of atomic propositions. Let $s_0$ be a state of $M$, and let $\Phi$ be a window $L$-PCTL state formula of positive window length $L$. Such formulas combine literals by conjunction and disjunction and allow integer linear inequalities, strict or non-strict, in probabilities of bounded next, until, and weak-until path formulas. The bounds count transitions from step zero, and $L$ is the maximum sum of bounds along a syntax-tree branch. Path probabilities come from the strategy-induced chain of finite histories, with each extension weighted by the strategy's action probability times the transition probability of $M$. Next tests its operand at the specified step; until tests the right operand by the bound and the left operand strictly before that witness; weak until additionally allows the left operand throughout the bounded interval.

At each state $s$, call a horizon-$L$ window strategy satisfying if every full randomized strategy extending it makes $\Phi$ true at $(s)$. Let $G$ be the greatest fixed point, under componentwise inclusion, of the portfolio pruning operator among portfolios containing only satisfying windows. Then $G_{s_0}\ne\varnothing$ if and only if some history-dependent randomized strategy makes $\Phi$ true at every finite history from $s_0$ that has positive probability under that strategy, including $(s_0)$.

## Depends on

- [PCTL](../pctl.md)
- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)
- [Pruning a portfolio of window strategies](window-strategy-portfolio-pruning.md)

## Proof depends on

- [A window formula depends only on its finite strategy window](window-formula-strategy-locality.md)

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, “Strategy Synthesis for Global Window PCTL,” ICALP 2022, doi:10.4230/LIPIcs.ICALP.2022.115, arXiv:2204.14107v1, Section 3, Proposition 22; Appendix A, proof of Proposition 22, Lemmas 40 and 41.
