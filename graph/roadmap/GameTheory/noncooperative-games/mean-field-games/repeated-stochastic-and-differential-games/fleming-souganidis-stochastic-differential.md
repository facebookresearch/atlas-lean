# Fleming-Souganidis values of stochastic differential games

The lower and upper values of two-player zero-sum stochastic differential games satisfy dynamic programming and are the unique viscosity solutions of second-order Isaacs equations, so they coincide whenever the Isaacs condition holds.

**Setting.** Horizon $T>0$; compact metric control sets $Y$ (maximizer) and $Z$ (minimizer); a $d$-dimensional Brownian motion $W$; for $(t,x)\in[0,T]\times\mathbb{R}^d$ the state solves

$$
dX_s=b(s,X_s,y_s,z_s)\,ds+\sigma(s,X_s,y_s,z_s)\,dW_s,\qquad X_t=x,
$$

with payoff $J(t,x;y,z)=\mathbb{E}\big[\int_t^Tf(s,X_s,y_s,z_s)\,ds+g(X_T)\big]$. The functions $b,\sigma,f,g$ are bounded, continuous, and Lipschitz in $x$ uniformly in the other variables. Lower and upper values $V^-$, $V^+$ are defined with nonanticipative strategies, the minimizer having the informational advantage in $V^-$. Let

$$
H^-(t,x,p,X)=\sup_{y\in Y}\inf_{z\in Z}\Big[\tfrac12\operatorname{tr}(\sigma\sigma^{\top}X)+b\cdot p+f\Big],\qquad H^+(t,x,p,X)=\inf_{z\in Z}\sup_{y\in Y}\Big[\tfrac12\operatorname{tr}(\sigma\sigma^{\top}X)+b\cdot p+f\Big],
$$

with coefficients evaluated at $(t,x,y,z)$.

**Theorem (Fleming-Souganidis 1989).** $V^-$ and $V^+$ are bounded and uniformly continuous, satisfy the dynamic programming principle, and are the unique bounded uniformly continuous viscosity solutions of $\partial_tV+H^{\mp}(t,x,D_xV,D_x^2V)=0$ on $[0,T)\times\mathbb{R}^d$ with $V(T,\cdot)=g$, respectively. If $H^-=H^+$ (Isaacs condition), then $V^-=V^+$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove the dynamic programming principle for the values defined with nonanticipative strategies, using discretization and measurable selection.
- Derive the viscosity sub- and supersolution properties from the dynamic programming principle via Ito's formula on smooth test functions.
- A comparison principle for the Isaacs equations gives uniqueness, hence equality of the values when the Hamiltonians coincide.

## Sources

- Fleming, W. H., and Souganidis, P. E. (1989). On the existence of value functions of two-player, zero-sum stochastic differential games. Indiana University Mathematics Journal 38. Related later record: [On the value of stochastic differential games (Communications on Stochastic Analysis, 2011)](https://doi.org/10.31390/cosa.5.2.06)
