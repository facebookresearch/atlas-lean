# p-dominant equilibrium

A p-dominant equilibrium is an action profile in which each player's action remains a best reply whenever that player assigns at least a given probability to the others playing their parts of the profile, interpolating between dominant strategies and Nash equilibrium.

**Setting.** A finite complete-information game $G=(I,(A_i)_{i\in I},(g_i)_{i\in I})$ with finite player set $I$, nonempty finite action sets and payoffs $g_i:A\to\mathbb{R}$, and a vector $p=(p_i)_{i\in I}\in[0,1]^I$.

**Definition (p-dominant equilibrium).** An action profile $a^*\in A$ is $p$-dominant if for every player $i$ and every belief $\lambda\in\Delta(A_{-i})$ with $\lambda(a^*_{-i})\ge p_i$,

$$
\sum_{a_{-i}\in A_{-i}}\lambda(a_{-i})\,g_i(a_i^*,a_{-i})\ge\sum_{a_{-i}\in A_{-i}}\lambda(a_{-i})\,g_i(a_i,a_{-i})\quad\text{for all }a_i\in A_i.
$$

It is strictly $p$-dominant if the inequality is strict for every $a_i\ne a_i^*$.

**Remarks.** For $p=(0,\dots,0)$ each $a_i^*$ is weakly dominant; for $p=(1,\dots,1)$ the condition says exactly that $a^*$ is a Nash equilibrium. If $a^*$ is $p$-dominant and $q\ge p$ componentwise, then $a^*$ is $q$-dominant. In a symmetric $2\times 2$ coordination game a symmetric strict equilibrium is $(\tfrac12,\tfrac12)$-dominant exactly when it is weakly risk dominant.

## Depends on

None.

## Proof depends on

None.

## Sources

- Morris, S., Rob, R., and Shin, H. S. (1995). p-Dominance and belief potential. Econometrica 63, 145-157. [doi:10.2307/2951700](https://doi.org/10.2307/2951700)
