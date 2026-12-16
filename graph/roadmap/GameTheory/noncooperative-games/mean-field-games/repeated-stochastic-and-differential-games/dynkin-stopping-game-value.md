# Dynkin's value of zero-sum optimal stopping games

In a finite-horizon zero-sum game where each player chooses when to stop and stopping first is worse for the stopper, the game has a value given by a backward recursion of Snell-envelope type, attained by explicit stopping rules.

**Setting.** A filtered probability space $(\Omega,\mathcal{F},(\mathcal{F}_t)_{t=0}^{T},P)$ with $T\in\mathbb{N}$, and adapted integrable processes $L$ and $U$ with $L_t\le U_t$ for all $t$. Player 1 (maximizer) and player 2 choose stopping times $\sigma,\tau$ with values in $\{0,\dots,T\}$, and player 1 receives

$$
R(\sigma,\tau)=L_\sigma\mathbf{1}_{\{\sigma\le\tau\}}+U_\tau\mathbf{1}_{\{\tau<\sigma\}}.
$$

**Theorem (Dynkin 1969).** Define $V_T=L_T$ and, for $t<T$,

$$
V_t=\max\big\{L_t,\min\{U_t,\mathbb{E}[V_{t+1}\mid\mathcal{F}_t]\}\big\}.
$$

Then $\mathbb{E}V_0=\sup_\sigma\inf_\tau\mathbb{E}R(\sigma,\tau)=\inf_\tau\sup_\sigma\mathbb{E}R(\sigma,\tau)$, and the stopping times $\sigma^*=\min\{t:V_t=L_t\}$ and $\tau^*=\min(\{t:V_t=U_t\}\cup\{T\})$ form a saddle point. Since $L_t\le U_t$, equivalently $V_t=\min\{U_t,\max\{L_t,\mathbb{E}[V_{t+1}\mid\mathcal{F}_t]\}\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dynkin, E. B. (1969). Game variant of a problem on optimal stopping. Soviet Mathematics Doklady 10. Related record on optimal stopping by the same author (1969): [The Optimal Stopping Problem](https://doi.org/10.1007/978-1-4899-5591-3_3)
