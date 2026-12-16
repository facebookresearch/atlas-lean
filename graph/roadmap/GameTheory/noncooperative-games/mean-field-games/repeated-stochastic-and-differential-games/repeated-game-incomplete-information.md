# Repeated game with incomplete information

A zero-sum repeated game with incomplete information repeats a matrix game whose payoffs depend on a state drawn once from a prior and told only to the informed player, so that using private information also reveals it through observed actions.

**Setting.** Two players; a nonempty finite state set $K$; nonempty finite action sets $I$ and $J$; for each $k\in K$ a payoff matrix $G^k=(G^k(i,j))_{i\in I,j\in J}$ for player 1, the maximizer; and a prior $p\in\Delta(K)$.

**Definition (Repeated game with lack of information on one side).** In $G_n(p)$, nature draws $k$ according to $p$ once; player 1 is told $k$ and player 2 is not. At each stage $t=1,\dots,n$ the players choose $i_t\in I$ and $j_t\in J$ simultaneously; both observe $(i_t,j_t)$, while the payoff $G^k(i_t,j_t)$ is not observed. A behavior strategy of player 1 is a sequence $\sigma_t:K\times(I\times J)^{t-1}\to\Delta(I)$ and one of player 2 is a sequence $\tau_t:(I\times J)^{t-1}\to\Delta(J)$. The payoff and value are

$$
\gamma_n(p,\sigma,\tau)=\mathbb{E}_{p,\sigma,\tau}\Big[\frac{1}{n}\sum_{t=1}^{n}G^k(i_t,j_t)\Big],\qquad v_n(p)=\max_{\sigma}\min_{\tau}\gamma_n(p,\sigma,\tau).
$$

The non-revealing game $D(p)$ is the matrix game with payoff $\sum_{k\in K}p^kG^k$, and $u(p)$ denotes its value. The concavification $\operatorname{cav}u$ is the smallest concave function on $\Delta(K)$ that is pointwise at least $u$.

**Variant (lack of information on both sides).** Here $K=L\times M$ with an independent prior $p\otimes q$, $p\in\Delta(L)$, $q\in\Delta(M)$; player 1 is told $\ell$, player 2 is told $m$, and $u(p,q)$ is the value of the game with payoff $\sum_{\ell,m}p^\ell q^mG^{\ell m}$ in which neither player uses private information.

## Depends on

None.

## Proof depends on

None.

## Sources

- Aumann, R. J., and Maschler, M. (1995). Repeated Games with Incomplete Information (with R. E. Stearns). MIT Press. Related reference-work entry: [Repeated Games with Incomplete Information (SpringerReference)](https://doi.org/10.1007/springerreference_60624)
