# Winning controller strategy

In the realizability game the environment and the controller alternate letters, the environment first; a controller
strategy wins for a threshold $\nu \ge 0$ when every play stops and its outcome has value above $\nu$.

**Strategies.** Let $\Sigma_I$, $\Sigma_O$ and $\dashv \in \Sigma_O$ be as in [Realizability arena](realizability-arena.md). A
*controller strategy* $\lambda_O$ maps a list of rounds $(i_0, o_0) \cdots (i_{k-1}, o_{k-1})$ with $i_j \in \Sigma_I$ and
$o_j \in \Sigma_O$, together with the environment's current letter $i \in \Sigma_I$, to a letter of $\Sigma_O$. An
*environment strategy* $\lambda_I$ maps a list of rounds to a letter of $\Sigma_I$.

**Plays.** Given $\lambda_I$ and $\lambda_O$, let $h_0$ be the empty list and $h_{j+1}$ the list $h_j$ followed by the round
$(i_j, o_j)$, where the environment plays $i_j = \lambda_I(h_j)$ and the controller answers $o_j = \lambda_O(h_j, i_j)$. The
play *stops in round $j$* when $o_j = {\dashv}$ and $o_k \neq {\dashv}$ for every $k < j$; its outcome is then the word
$i_0 o_0 i_1 o_1 \cdots i_j o_j$ over $\Sigma_I \sqcup \Sigma_O$, which ends with $o_j = {\dashv}$.

**Definition.** Let $V \in \{\mathrm{Sum}, \mathrm{Avg}, \mathrm{Ratio}\}$, let $A$ be a realizability arena whose weights are
those of $V$ and whose set of states is finite, with decidable equality of states and of letters, with the quantitative language $L_A$ of
[Quantitative language of an automaton](quantitative-language-of-an-automaton.md), and let $\nu \ge 0$ be a rational
threshold. A controller strategy $\lambda_O$ is *winning* for $\nu$ if for every environment strategy $\lambda_I$ there
is a round $j$ such that the play stops in round $j$ and its outcome $w$ has $L_A(w) > \nu$. A play in which the
controller never plays $\dashv$, or whose outcome has the undefined value $\bot$, is lost. The definition allows
$\Sigma_I = \emptyset$; then there are no environment strategies, so the universal condition is vacuous.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 5, pp. 16–17 (strategies, outcomes and winning strategies of the realizability game).
