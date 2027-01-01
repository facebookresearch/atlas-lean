# Kunita's theorem on stochastic flows of diffeomorphisms

Solutions of a stochastic differential equation whose vector fields are smooth and have bounded derivatives as below, viewed as functions of their starting point, form a flow of diffeomorphisms.

**Theorem (Kunita).** Let $k\ge1$ and let $V_0,V_1,\dots,V_m$ be $C^{k+1}$ vector fields on $\mathbb R^d$ with bounded derivatives of orders $1,\dots,k+1$. Let $X_t(x)$ denote the solution of the Stratonovich equation $dX_t=V_0(X_t)\,dt+\sum_{j=1}^mV_j(X_t)\circ dB^j_t$, $X_0=x$, driven by an $m$-dimensional Brownian motion. Then there is a version of $(t,x)\mapsto X_t(x)$ such that, almost surely, $x\mapsto X_t(x)$ is a $C^k$ diffeomorphism of $\mathbb R^d$ onto itself for every $t\ge0$, all spatial derivatives up to order $k$ are jointly continuous in $(t,x)$, the first derivative $J_t(x)=D_xX_t(x)$ solves the linearized equation $dJ_t=DV_0(X_t)J_t\,dt+\sum_jDV_j(X_t)J_t\circ dB^j_t$, $J_0=I$, and $X_{t+s}(x)=X_{t,t+s}\circ X_t(x)$ for the two-parameter flow $X_{s,t}$.

The linearized equation is understood in its Itô form: with $b=V_0+\tfrac12\sum_jDV_j\,V_j$ it means $dJ_t=Db(X_t)J_t\,dt+\sum_jDV_j(X_t)J_t\,dB^j_t$, which needs only two derivatives of the $V_j$. For $k\ge2$ the integrands $DV_j(X_t)J_t$ are continuous semimartingales, and this is the equation with [Fisk–Stratonovich integrals](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md). That definition asks for semimartingale integrands, and for $k=1$ the $DV_j(X_t)J_t$ need not be semimartingales. For example, take one noise in $\mathbb R^2$, $V_0=0$ and $V_1(u,v)=(1,f(u))$, where $f\in C^2(\mathbb R)$ has bounded first and second derivatives and $f''(u)=u\sin(1/u)$ near $0$. For $x=0$ the lower left entry of $DV_1(X_t)J_t$ is $f'(B_t)$, which is not a semimartingale, since $f''$ has infinite variation near $0$.

## Expansion

Prove moment estimates for differences of solutions started at different points and apply the Kolmogorov continuity theorem in the spatial variable to obtain a continuous random field. Differentiate in the initial condition using difference quotients and their moment bounds, yielding the linearized equation for the derivative flow. Show injectivity via moment bounds on the inverse distance and surjectivity by a degree argument on the one-point compactification. The flow property follows from pathwise uniqueness.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Fisk–Stratonovich integral of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [Kolmogorov continuity theorem](../../construction-of-brownian-motion/kolmogorov-continuity-theorem/kolmogorov-continuity-theorem.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)

## Sources

- H. Kunita, Stochastic differential equations and stochastic flows of diffeomorphisms, Ecole d'Ete de Probabilites de Saint-Flour XII-1982, Lecture Notes in Mathematics 1097, Springer (1984), 143-303, <https://doi.org/10.1007/BFb0099433>.
