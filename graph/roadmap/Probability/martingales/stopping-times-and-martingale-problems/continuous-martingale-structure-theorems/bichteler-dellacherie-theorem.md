# Bichteler-Dellacherie theorem: good integrators are semimartingales

Among adapted càdlàg real processes, the good integrators for elementary predictable integrands are exactly the semimartingales.

**Theorem (Bichteler–Dellacherie).** Let $(\Omega,\mathcal F,(\mathcal F_t),\Pr)$ satisfy the usual conditions and let $X$ be an adapted cadlag real process. For a simple predictable process $H=H_0\mathbf 1_{\{0\}}+\sum_{i=1}^nH_i\mathbf 1_{(t_i,t_{i+1}]}$ with bounded $\mathcal F_{t_i}$-measurable $H_i$, set $I_X(H)=H_0X_0+\sum_iH_i(X_{t_{i+1}}-X_{t_i})$. Then the following are equivalent:

1. for every $t\ge0$, the map $H\mapsto I_X(H\mathbf 1_{[0,t]})$ is continuous from simple predictable processes with the uniform norm $\|H\|_\infty=\sup_{s,\omega}|H_s(\omega)|$ to $L^0(\Pr)$ with convergence in probability;
2. $X$ is a semimartingale: $X=X_0+M+A$ with $M$ a cadlag local martingale and $A$ a cadlag adapted process of finite variation on compacts.

## Expansion

Show semimartingales are good integrators using the L^2 isometry for locally square-integrable martingales and pathwise bounds for finite-variation parts, after decomposing local martingales into bounded-jump and finite-variation parts. For the converse, remove large jumps and change to an equivalent measure under which X becomes a quasimartingale, using the boundedness in probability of elementary integrals and a Hahn-Banach separation argument. Apply Rao's decomposition of quasimartingales, a consequence of Doob-Meyer, and return to the original measure by Girsanov's theorem.

## Depends on

- [Filtrations and stopping times](../filtrations-and-stopping-times.md)
- [Uniqueness of the canonical decomposition of a continuous semimartingale](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/continuous-semimartingale-canonical-decomposition.md)

## Proof depends on

- [Local martingales and localization](../../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Girsanov–Meyer theorem for continuous local martingales](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md)
- [Doob-Meyer decomposition theorem](doob-meyer-decomposition.md)

## Sources

- K. Bichteler, Stochastic integration and L^p-theory of semimartingales, Annals of Probability 9 (1981), 49-89, <https://doi.org/10.1214/aop/1176994509>.
- P. E. Protter, Stochastic Integration and Differential Equations, 2nd ed., Springer (2004), Chapter III, <https://doi.org/10.1007/978-3-662-10061-5>.
