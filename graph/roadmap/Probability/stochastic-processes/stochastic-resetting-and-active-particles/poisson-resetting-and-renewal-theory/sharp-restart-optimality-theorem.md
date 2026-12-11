# Optimality of deterministic sharp restart among renewal protocols

Among all i.i.d. renewal restart waiting-time distributions $F_R$, no random restart protocol can strictly beat the infimum of mean completion times achieved by deterministic periodic (sharp) restart.

Let $T_0$ be a $(0, \infty]$-valued completion time with $\mathbb{P}(T_0 < \infty) > 0$. Consider an identical-restart renewal protocol where each failed trial restarts independently from the initial state (generating i.i.d. copies of $T_0$) according to i.i.d. $(0, \infty)$-valued restart intervals $(R_k)_{k \ge 1}$ with distribution $F_R$ independent of the base process, under the tie-breaking convention that completion wins a tie ($T_0 \le R_1$). Assume $\mathbb{P}(T_0 \le R_1) > 0$ and $\mathbb{E}[\min(T_0, R_1)] < \infty$. By Wald's identity for the geometric number of trials before completion, the mean completion time $T_R$ satisfies

$$
\mathbb{E}[T_R] = \frac{\mathbb{E}[\min(T_0, R_1)]}{\mathbb{P}(T_0 \le R_1)} = \frac{\int_{(0, \infty)} \mathbb{E}[\min(T_0, t)]\,dF_R(t)}{\int_{(0, \infty)} \mathbb{P}(T_0 \le t)\,dF_R(t)}.
$$

Define the sharp-restart infimum

$$
M_{\mathrm{sharp}} = \inf\left\{\frac{\mathbb{E}[\min(T_0, t)]}{\mathbb{P}(T_0 \le t)} : t > 0,\ \mathbb{P}(T_0 \le t) > 0\right\}.
$$

Since $\mathbb{E}[\min(T_0, t)] \ge M_{\mathrm{sharp}} \mathbb{P}(T_0 \le t)$ holds for every $t > 0$ (trivially when $\mathbb{P}(T_0 \le t) = 0$), integrating against $dF_R(t)$ proves

$$
\inf_{F_R} \mathbb{E}[T_R] = M_{\mathrm{sharp}}.
$$

Whenever the infimum $M_{\mathrm{sharp}}$ is attained at a finite period $t^* > 0$, deterministic sharp restart at period $t^*$ is globally optimal across all renewal restart distributions (including Poisson resetting).

## Depends on

- [Renewal processes](../../../point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [Renewal processes](../../../point-processes/renewal-processes/renewal-processes.md)

## Sources

- A. Pal and S. Reuveni, *First passage under restart*, Phys. Rev. Lett. 118 (2017), 030603, [APS](https://doi.org/10.1103/PhysRevLett.118.030603).
- A. Chechkin and I. M. Sokolov, *Random search with resetting: a unified renewal approach*, Phys. Rev. Lett. 121 (2018), 050601, [APS](https://doi.org/10.1103/PhysRevLett.121.050601).
- M. Luby, A. Sinclair, and D. Zuckerman, *Optimal speedup of Las Vegas algorithms*, Inf. Process. Lett. 47(4) (1993), 173–180, [DOI](https://doi.org/10.1016/0020-0190(93)90029-9).
