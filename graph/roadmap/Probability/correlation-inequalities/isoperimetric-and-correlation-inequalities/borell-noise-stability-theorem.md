# Borell's noise stability theorem

Borell proved that, for correlated Gaussian vectors, half-spaces maximize the probability that both points land in a set of prescribed Gaussian measure: the Gaussian noise stability theorem.

**Theorem (Borell).** Let $n\ge1$, $\rho\in(0,1)$, and let $(X,Y)$ be a centred Gaussian vector in $\mathbb{R}^n\times\mathbb{R}^n$ with $X,Y\sim\gamma_n$ and $E[X_iY_j]=\rho\,\mathbf 1\{i=j\}$. For a Borel set $A\subset\mathbb{R}^n$ let $\mathbb S_\rho(A)=P(X\in A,Y\in A)$. If $H=\{x:\langle x,u\rangle\le a\}$ is a half-space with $|u|=1$ and $\gamma_n(H)=\gamma_n(A)$, then

$$
\mathbb S_\rho(A)\le\mathbb S_\rho(H)=P\big(Z_1\le a,\ \rho Z_1+\sqrt{1-\rho^2}Z_2\le a\big),
$$

with $Z_1,Z_2$ independent standard normal. For $\rho\in(-1,0)$ the inequality is reversed. Equivalently, half-spaces maximize $\int\mathbf 1_A\,T_t\mathbf 1_A\,d\gamma_n$, $t=-\log\rho$, where $T_t$ is the Ornstein-Uhlenbeck semigroup. Mossel and Neeman proved a robust version: sets with nearly maximal noise stability are close to half-spaces.

## Expansion

Borell's original proof uses Ehrhard symmetrization. A modern proof (Mossel-Neeman) considers $J(t)=E[J_\rho(P_tf(X),P_tg(Y))]$ along the heat flow, where $J_\rho(x,y)=P(Z_1\le\Phi^{-1}(x),\rho Z_1+\sqrt{1-\rho^2}Z_2\le\Phi^{-1}(y))$, and shows $J$ is monotone because the Hessian of $J_\rho$ composed with the correlation matrix is negative semidefinite. Pages needed: the bivariate normal function $J_\rho$, its Hessian identity and the heat-flow monotonicity argument.

## Depends on

- [Gaussian isoperimetric inequality](gaussian-isoperimetric-inequality.md)

## Proof depends on

- [Gaussian isoperimetric inequality](gaussian-isoperimetric-inequality.md)
- [Ehrhard's inequality](ehrhard-inequality.md)

## Sources

- C. Borell, Geometric bounds on the Ornstein-Uhlenbeck velocity process, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 70 (1985), 1-13, main theorem, <https://doi.org/10.1007/BF00532234>
- E. Mossel and J. Neeman, Robust optimality of Gaussian noise stability, Journal of the European Mathematical Society 17(2) (2015), 433-482, main theorem, <https://doi.org/10.4171/JEMS/507>
