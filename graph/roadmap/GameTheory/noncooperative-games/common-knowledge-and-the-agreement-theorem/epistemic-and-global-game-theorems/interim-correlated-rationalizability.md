# Interim correlated rationalizability

Interim correlated rationalizability assigns to each type in a Bayesian game the actions that survive iterated elimination of never-best replies, where a type's conjecture may correlate opponents' actions with the payoff parameter and with opponents' types.

**Setting.** A finite player set $I$; a nonempty finite set $\Theta$ of payoff parameters; nonempty finite action sets $A_i$ with $A=\prod_{i\in I}A_i$; payoffs $g_i:A\times\Theta\to\mathbb{R}$; and a type space $(T_i,\pi_i)_{i\in I}$ with countable type sets $T_i$ and beliefs $\pi_i:T_i\to\Delta(\Theta\times T_{-i})$.

**Definition (Interim correlated rationalizability).** Set $S_i^0[t_i]=A_i$. For $k\ge 0$, an action $a_i$ belongs to $S_i^{k+1}[t_i]$ if and only if there is a conjecture $\nu\in\Delta(\Theta\times T_{-i}\times A_{-i})$ such that: $\nu$ assigns probability one to $\{(\theta,t_{-i},a_{-i}):a_j\in S_j^k[t_j]\ \text{for all}\ j\ne i\}$; the marginal of $\nu$ on $\Theta\times T_{-i}$ equals $\pi_i(t_i)$; and

$$
a_i\in\arg\max_{a_i'\in A_i}\sum_{\theta,t_{-i},a_{-i}}\nu(\theta,t_{-i},a_{-i})\,g_i(a_i',a_{-i},\theta).
$$

The interim correlated rationalizable actions of $t_i$ are

$$
S_i^\infty[t_i]=\bigcap_{k\ge 0}S_i^k[t_i].
$$

**Remarks.** Each $S_i^k[t_i]$ is nonempty and the sequence is decreasing. Because action sets are finite, the family $(S_i^\infty[t_i])$ is the largest family of type-dependent action sets in which every action of every type is a best reply to such a conjecture supported on the family itself.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dekel, E., Fudenberg, D., and Morris, S. (2007). Interim correlated rationalizability. Theoretical Economics 2. Working-paper version: [Interim Rationalizability (SSRN, 2005)](https://doi.org/10.2139/ssrn.676672)
