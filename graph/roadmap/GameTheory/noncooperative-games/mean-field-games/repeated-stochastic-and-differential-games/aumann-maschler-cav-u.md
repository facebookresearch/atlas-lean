# Aumann-Maschler cav u theorem

In zero-sum repeated games where only one player knows the payoff matrix, the long-run value is the concavification of the value of the game in which the informed player ignores the information, so information is revealed optimally by splitting the prior.

**Setting.** A [repeated game with incomplete information](repeated-game-incomplete-information.md) with lack of information on one side: finite $K$, $I$, $J$, matrices $G^k$, prior $p\in\Delta(K)$, perfect observation of actions, and non-revealing value $u(p)$.

**Theorem (Aumann-Maschler 1995).** For every $p\in\Delta(K)$ the infinitely repeated game has a [uniform value](uniform-value.md) $v_\infty(p)$, and

$$
v_\infty(p)=\lim_{n\to\infty}v_n(p)=\operatorname{cav}u(p).
$$

For the lower bound, player 1 can privately draw a split index $\ell$ conditional on the state, with $\Pr(k,\ell)=\alpha_\ell p_\ell^k$ for an optimal splitting $p=\sum_\ell\alpha_\ell p_\ell$. Conditional on $\ell$, player 1 uses an optimal mixed action of $D(p_\ell)$ independently at every stage and does not otherwise use the state. Conditional on the index and any past play, the state still has law $p_\ell$, so every stage's conditional expected payoff is at least $u(p_\ell)$. Perfect recall permits the corresponding mixed strategy to be represented by a behavior strategy.

## Depends on

- [Repeated game with incomplete information](repeated-game-incomplete-information.md)
- [Uniform value](uniform-value.md)

## Proof depends on

None.

## Expansion

- A private lottery realizes any finite convex decomposition of the prior as the conditional laws given its outcome. Conditional non-revealing play at the resulting posterior gives the concavified lower bound without requiring additional public signals.
- Concavity: each $v_n$ is concave in $p$ and at least $u$, so $v_n\ge\operatorname{cav}u$.
- Player 2 guarantees $\operatorname{cav}u(p)+\varepsilon$ by Blackwell approachability of a half-space intersection in $\mathbb{R}^K$ determined by a supporting hyperplane of $\operatorname{cav}u$ at $p$.
- The posterior martingale has bounded total quadratic variation, which controls the loss from revealing information and yields uniform guarantees.

## Sources

- Aumann, R. J., and Maschler, M. (1995). Repeated Games with Incomplete Information (with R. E. Stearns). MIT Press. Related reference-work entry: [Repeated Games with Incomplete Information (SpringerReference)](https://doi.org/10.1007/springerreference_60624)
