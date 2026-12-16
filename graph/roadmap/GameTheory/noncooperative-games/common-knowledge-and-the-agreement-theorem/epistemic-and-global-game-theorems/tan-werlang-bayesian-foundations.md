# Tan-Werlang epistemic characterization of rationalizability

In the universal space of strategies and belief hierarchies of a finite game, the strategies played under rationality and common belief in rationality are exactly those surviving iterated deletion of strictly dominated strategies.

**Setting.** A finite game with players $I$, strategy sets $S_i$ and payoffs $g_i$. The universal belief model assigns to each player $i$ the space $S_i\times T_i$, where $T_i$ is the space of coherent belief hierarchies about the others' strategies and hierarchies, homeomorphic to $\Delta(S_{-i}\times T_{-i})$. Player $i$ is rational at $(s_i,t_i)$ if $s_i$ maximizes expected payoff against the marginal of $t_i$ on $S_{-i}$. Belief means probability one; $\mathrm{R}$ is the event that all players are rational and $\mathrm{CB}(\mathrm{R})$ the event of common belief in $\mathrm{R}$. Let $S_i^\infty$ be the strategies of $i$ surviving iterated deletion of strategies strictly dominated by mixed strategies.

**Theorem (Tan-Werlang 1988).**

$$
\operatorname{proj}_{S}\big(\mathrm{R}\cap\mathrm{CB}(\mathrm{R})\big)=\prod_{i\in I}S_i^\infty.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- A strategy is strictly dominated by a mixed strategy iff it is never a best reply to a correlated belief, by a separating hyperplane argument.
- By induction, $k$-th order mutual belief in rationality together with rationality confines strategies to the $k+1$-st round of deletion.
- Conversely, a universal type believing in a fixed best-reply set built from $\prod_iS_i^\infty$ realizes every surviving strategy at a state in $\mathrm{R}\cap\mathrm{CB}(\mathrm{R})$.

## Sources

- Tan, T. C.-C., and Werlang, S. R. da C. (1988). The Bayesian foundations of solution concepts of games. Journal of Economic Theory 45, 370-391. [doi:10.1016/0022-0531(88)90276-1](https://doi.org/10.1016/0022-0531(88)90276-1)
