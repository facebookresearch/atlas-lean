# Coutin-Qian rough path lift of fractional Brownian motion

Fractional Brownian motion in two or more dimensions with Hurst index above one quarter lifts canonically to a geometric rough path, so rough differential equations driven by it are well posed.

**Theorem (Coutin–Qian).** Let $d\ge2$ and let $B^H=(B^{H,1},\dots,B^{H,d})$ have independent coordinates, each a fractional Brownian motion with Hurst index $H\in(\tfrac14,\tfrac12]$ (centered Gaussian with covariance $\tfrac12(t^{2H}+s^{2H}-|t-s|^{2H})$), and let $B^{H,n}$ be its piecewise-linear interpolation on the dyadic grid of mesh $2^{-n}$ in $[0,1]$. Let $N=\lfloor1/H\rfloor$ and $p\in(1/H,N+1)$, so that $\lfloor p\rfloor=N$. Then the step-$N$ signatures (iterated integrals up to order $N$) of $B^{H,n}$ converge, in $L^q$ for every $q<\infty$ and hence in probability, in the $p$-variation rough-path metric, to a geometric $p$-rough path $\mathbf B^H$ over $B^H$. Consequently, if $V=(V_1,\dots,V_d)$ are vector fields on $\mathbb R^e$ of class $\operatorname{Lip}^\gamma$ for some $\gamma>p$ (bounded, with bounded derivatives up to order $\lfloor\gamma\rfloor$ and $(\gamma-\lfloor\gamma\rfloor)$-Hölder derivatives of order $\lfloor\gamma\rfloor$), the rough differential equation $dY=V(Y)\,d\mathbf B^H$, $Y_0=y_0$, has a unique global solution, which is the limit in probability of the solutions of the ordinary differential equations driven by $B^{H,n}$. For $H\le\tfrac14$ the second-level cross iterated integrals $\int_0^1B^{H,n,i}\,dB^{H,n,j}$, $i\ne j$, do not converge in $L^2$.

## Expansion

Compute second moments of the cross iterated integrals of the dyadic interpolations from the covariance of increments of fractional Brownian motion, and identify the threshold H > 1/4 from the summability of the off-diagonal covariance terms; diagonal terms are explicit and converge for all H. Upgrade second-moment bounds to all moments by Gaussian hypercontractivity on fixed chaoses, and obtain p-variation convergence by a Kolmogorov-type criterion for rough paths. Apply the universal limit theorem for Lip^gamma vector fields with gamma > p for the global RDE statement.

## Depends on

- [Brownian rough path, Wong–Zakai approximation, and the Itô–Lyons SDE bridge](../malliavin-calculus-and-rough-sdes/brownian-rough-path-and-lyons-universal-limit-bridge.md)

## Proof depends on

- [Brownian rough path, Wong–Zakai approximation, and the Itô–Lyons SDE bridge](../malliavin-calculus-and-rough-sdes/brownian-rough-path-and-lyons-universal-limit-bridge.md)
- [Kolmogorov continuity theorem](../../kolmogorov-continuity-theorem/kolmogorov-continuity-theorem.md)
- [Lyons's extension theorem: existence and uniqueness](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/exists-unique-extension.md)

## Sources

- L. Coutin and Z. Qian, Stochastic analysis, rough path analysis and fractional Brownian motions, Probability Theory and Related Fields 122 (2002), 108-140, <https://doi.org/10.1007/s004400100158>.
- P. K. Friz and N. B. Victoir, Multidimensional Stochastic Processes as Rough Paths, Cambridge University Press (2010), Chapter 15, <https://doi.org/10.1017/CBO9780511845079>.
