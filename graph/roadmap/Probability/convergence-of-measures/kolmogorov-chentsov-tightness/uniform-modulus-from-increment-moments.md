# Uniform control of the modulus of continuity from increment moments

The following modulus estimate is attributed to Karatzas and Shreve and to Billingsley (not read; unverified).

Fix $T>0$. For each integer $n\ge 1$, let $X^n$ be a random continuous real path on $[0,T]$,
with the Borel $\sigma$-algebra of the uniform norm on path space. Write $\mathbb P_n$ and
$\mathbb E_n$ for probability and expectation on its probability space. Suppose that the same
real constants $\alpha,\beta,C>0$ give, for every $n\ge 1$ and every $s,t\in[0,T]$,

$$\mathbb E_n\bigl[|X^n_t-X^n_s|^\alpha\bigr]\le C|t-s|^{1+\beta}.$$

For a path $x$ and a scale $\delta>0$, write

$$w(x,\delta)=\sup\{|x(t)-x(s)|:s,t\in[0,T],\ |t-s|\le\delta\}.$$

Then for every $\eta>0$,

$$\lim_{\delta\downarrow 0}\sup_{n\ge 1}\mathbb P_n\bigl(w(X^n,\delta)\ge\eta\bigr)=0.$$

## Depends on

- [Modulus of continuity](../../../Analysis/real-functions/continuity-and-functional-equations/modulus-of-continuity/modulus-of-continuity.md)

## Proof depends on

- [Markov's inequality](../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Deterministic chaining](../../stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/dyadic-holder-of-increment-bound.md)

## Expansion

Fix $0<\gamma<\beta/\alpha$. By Markov's inequality and a union bound, the chance
that some adjacent increment on the grid $kT/2^m$ exceeds $D2^{-m\gamma}$ in
absolute value at any level $m\ge 0$ is at most

$$CT^{1+\beta}D^{-\alpha}\sum_{m\ge0}2^{-m(\beta-\alpha\gamma)}.$$

This tends to zero as $D\to\infty$, uniformly in $n$. Outside that event,
deterministic chaining for $u\mapsto X^n_{Tu}$ gives a Hölder bound with constant
$K_\gamma D$ on dyadic points and hence, by continuity, on $[0,1]$. Thus
$w(X^n,\delta)\le K_\gamma D(\delta/T)^\gamma$. Choose $D$ first to make the
exceptional probability arbitrarily small, then $\delta$ to make this bound less
than $\eta$.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Chapter 2, Section 4 (not read; unverified).
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 2 (not read; unverified).
