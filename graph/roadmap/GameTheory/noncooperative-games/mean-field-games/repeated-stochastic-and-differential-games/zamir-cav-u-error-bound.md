# Zamir's 1/sqrt(n) error bound for finitely repeated games

The values of finitely repeated zero-sum games with one-sided incomplete information converge to the concavified non-revealing value at rate at most one over the square root of the horizon, and this rate cannot be improved in general.

**Setting.** A [repeated game with incomplete information](repeated-game-incomplete-information.md) with lack of information on one side, finite $K$, $I$, $J$, $n$-stage values $v_n(p)$ for $n\ge 1$, non-revealing value $u$, and $C=\max_{k,i,j}|G^k(i,j)|$.

**Theorem (Zamir 1971).** For all $n\ge 1$ and $p\in\Delta(K)$,

$$
0\le v_n(p)-\operatorname{cav}u(p)\le\frac{C}{\sqrt{n}}\sum_{k\in K}\sqrt{p^k(1-p^k)}.
$$

Moreover the order is sharp: there exist games of this class, a prior $p$ and a constant $c>0$ with $v_n(p)-\operatorname{cav}u(p)\ge c/\sqrt{n}$ for all $n\ge 1$.

## Depends on

- [Repeated game with incomplete information](repeated-game-incomplete-information.md)

## Proof depends on

- [Aumann-Maschler cav u theorem](aumann-maschler-cav-u.md)

## Expansion

- Lower bound: $v_n$ is concave in $p$ and dominates $u$, hence dominates $\operatorname{cav}u$.
- Upper bound: against any strategy of player 1, player 2 plays optimally in $D$ at the current posterior; the stage loss is at most $C\sum_k|p^k_{t+1}-p^k_t|$ in expectation.
- Summing and applying Cauchy-Schwarz to the posterior martingale gives the bound by $\frac{1}{n}\sum_t\mathbb{E}\|p_{t+1}-p_t\|\le\frac{1}{\sqrt n}\sum_k\sqrt{p^k(1-p^k)}$.
- Sharpness: an explicit two-state game where the informed player's optimal revelation is gradual gives a matching lower bound.

## Sources

- Zamir, S. (1971). On the relation between finitely and infinitely repeated games with incomplete information. International Journal of Game Theory 1, 179-198. [doi:10.1007/bf01753442](https://doi.org/10.1007/bf01753442)
