# A window formula depends only on its finite strategy window

Let $M$ be a finite Markov decision process with rational transitions and states labeled by subsets of a nonempty finite set of atomic propositions. Finite histories record states and actions, have strictly positive transition probability in $M$ at each step, and have length equal to the number of transitions. A full randomized strategy assigns a distribution on actions to every finite history. The probability of each one-step extension of a history is the probability assigned to its action by the strategy times the corresponding transition probability of $M$.

A window $L$-PCTL state formula $\Phi$ is built from literals and the connectives $\wedge,\vee$, with additional state formulas $\sum_{i=1}^{n}c_i\Pr(\varphi_i)\mathrel{\triangleright}c_0$, where $n\ge1$, $c_0,\ldots,c_n\in\mathbb Z$, and $\triangleright$ is $\ge$ or $>$. Each $\varphi_i$ is a path formula: next at an exact step $\ell$, until by step $\ell$, or weak until through step $\ell$, for an integer $\ell\ge0$, with step zero being the current history. Bounded until requires the right operand at some step $j\le\ell$ and the left operand at every step before $j$; bounded weak until also allows the left operand to hold at all steps $0$ through $\ell$. Probability is taken over continuations of the current history, and literals are evaluated on the label of its last state. The window length $L$ is the maximum, over branches of the syntax tree, of the sum of the path-operator bounds on that branch.

Suppose $L\ge1$. For any state $s$ and full strategy $\sigma$, let $\delta$ be the horizon-$L$ window strategy at $s$ obtained by restricting $\sigma$ to histories from $s$ of length less than $L$. Then $\Phi$ is true at the length-zero history $(s)$ under $\sigma$ if and only if it is true there under every full strategy extending $\delta$.

## Depends on

- [PCTL](../pctl.md)
- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)
- [Pruning a portfolio of window strategies](window-strategy-portfolio-pruning.md)

## Proof depends on

None.

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, “Strategy Synthesis for Global Window PCTL,” ICALP 2022, doi:10.4230/LIPIcs.ICALP.2022.115, arXiv:2204.14107v1, Section 3, Lemma 14; Appendix A, proof of Lemma 14.
