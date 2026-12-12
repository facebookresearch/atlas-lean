# Ehrhard's inequality

Ehrhard's inequality states that the inverse normal distribution function of the Gaussian measure is concave under Minkowski combination, a strengthening of both Gaussian isoperimetry and log-concavity.

**Theorem (Ehrhard; Borell).** Let $\gamma_n$ be the standard Gaussian measure on $\mathbb{R}^n$ (extended to its completion) and $\Phi$ the standard normal distribution function, with $\Phi^{-1}(0)=-\infty$ and $\Phi^{-1}(1)=+\infty$. For all Borel sets $A,B\subset\mathbb{R}^n$ and every $\lambda\in(0,1)$,

$$
\Phi^{-1}\big(\gamma_n(\lambda A+(1-\lambda)B)\big)\ge\lambda\,\Phi^{-1}\big(\gamma_n(A)\big)+(1-\lambda)\,\Phi^{-1}\big(\gamma_n(B)\big),
$$

where $\lambda A+(1-\lambda)B$ is analytic, the right-hand side is read in $[-\infty,\infty]$, and the inequality is asserted whenever the right-hand side is not of the form $\infty-\infty$. Functional form (Borell): if $h,f,g:\mathbb{R}^n\to[0,1]$ are Borel and $\Phi^{-1}(h(\lambda x+(1-\lambda)y))\ge\lambda\Phi^{-1}(f(x))+(1-\lambda)\Phi^{-1}(g(y))$ for all $x,y$ for which the right side is defined, then $\Phi^{-1}(\int h\,d\gamma_n)\ge\lambda\Phi^{-1}(\int f\,d\gamma_n)+(1-\lambda)\Phi^{-1}(\int g\,d\gamma_n)$ whenever the right side is defined. Ehrhard proved the set inequality for convex $A,B$, Latała for one convex set, and Borell in general. Taking $B$ a ball and letting $\lambda\to1$ yields the Gaussian isoperimetric inequality.

## Expansion

Borell's proof establishes the functional form by a parabolic maximum principle: with $P_t$ the heat semigroup (generator $\frac12\Delta$), consider $C(t,x,y)=\Phi^{-1}(P_th(\lambda x+(1-\lambda)y))-\lambda\Phi^{-1}(P_tf(x))-(1-\lambda)\Phi^{-1}(P_tg(y))$; it satisfies a degenerate parabolic inequality, so its infimum cannot decrease in $t$, and evaluating at $t=1$, $x=y=0$, where $P_1$ is integration against $\gamma_n$, gives the claim. For the set version, the analytic set $\lambda A+(1-\lambda)B$ is universally measurable, so there is a Borel set $C\supset\lambda A+(1-\lambda)B$ with $\gamma_n(C)$ equal to its completed measure; apply the functional form to $h=\mathbf 1_C$, $f=\mathbf 1_A$, $g=\mathbf 1_B$, which satisfy the premise: if $x\in A$ and $y\in B$ then $\lambda x+(1-\lambda)y\in C$ and both sides equal $+\infty$; if $x\notin A$ and $y\notin B$ the right side is $-\infty$; and if exactly one of $x\in A$, $y\in B$ holds the right side is $\infty-\infty$, undefined, so the premise imposes nothing there. Pages needed: the heat semigroup and its generator, and the parabolic maximum principle for the relevant nonlinear operator.

## Depends on

- [Standard Gaussian measure via its density](../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Proof depends on

- [Standard Gaussian measure via its density](../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [The heat semigroup's generator is the Laplacian](../../../Analysis/partial-differential-equations/heat-equation/heat-semigroup-generator-eq-laplacian.md)

## Sources

- A. Ehrhard, Symétrisation dans l'espace de Gauss, Mathematica Scandinavica 53 (1983), 281-301, main theorem, <https://doi.org/10.7146/math.scand.a-12035>
- C. Borell, The Ehrhard inequality, Comptes Rendus Mathématique 337(10) (2003), 663-666, main theorem, <https://doi.org/10.1016/j.crma.2003.09.031>
