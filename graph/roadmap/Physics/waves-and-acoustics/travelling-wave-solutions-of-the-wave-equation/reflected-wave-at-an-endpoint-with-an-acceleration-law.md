# Reflected wave at an endpoint with an acceleration law

Let $c>0$, $\alpha\in\mathbb R\setminus\{0\}$ and $\phi\in C^2([0,\infty);\mathbb C)$. Consider $u_{tt}=c^2u_{xx}$ for $x,t>0$ off the line $x=ct$, with initial displacement $\phi(x)$ and velocity $c\phi'(x)$ for $x>0$, and impose $u_x(0,t)=\alpha u_{tt}(0,t)$ for $t>0$. A solution here is a function $u$ on $x,t\ge0$ that is $C^2$ and satisfies the equation in each of the open regions $x>ct$ and $0<x<ct$, and whose first partial derivatives exist (one-sided on the edges $x=0$ and $t=0$) and are continuous on all of $x,t\ge0$, so that displacement and first derivatives match across $x=ct$. Write $I(t)=\phi(ct)$ and $\tau=\alpha c$. There is exactly one solution, namely

$$u(x,t)=\phi(x+ct)+r(t-x/c),\qquad r(s)=0\quad(s\le0).$$

For $s>0$, $r$ is determined by

$$P(s)=e^{-s/\tau}I'(0)+\frac2\tau\int_0^s e^{-(s-v)/\tau}I'(v)\,dv,\qquad r(s)=\int_0^s[P(v)-I'(v)]\,dv.$$

In particular, for $\phi(x)=e^{ikx}$, $k\in\mathbb R$, put $\omega=ck$. Then on $s>0$

$$r(s)=\frac{1-i\omega\tau}{1+i\omega\tau}\left[e^{i\omega s}-1-i\omega\tau(1-e^{-s/\tau})\right].$$

The harmonic reflection coefficient $(1-i\omega\tau)/(1+i\omega\tau)$ has modulus one. The reflected signal need not itself be a pure harmonic: the additional terms match its value and first derivative to zero at the front $x=ct$, that is, at $s=0$. The term containing $e^{-s/\tau}$ decays for $\alpha>0$; no decay is claimed for $\alpha<0$. For $\alpha=0$ (the Neumann wall $u_x(0,t)=0$), if displacement alone is required to be continuous across $x=ct$, the same form holds with $r(s)=I(s)-I(0)$ on $s>0$, and its first derivatives match across $x=ct$ only if $I'(0)=0$.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Variation of constants on a compact interval](../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md)

## Expansion

A good expansion links:

- the d'Alembert form $f(x+ct)+g(x-ct)$ of a $C^2$ solution of $u_{tt}=c^2u_{xx}$ on a convex open region (the [classical solution of the wave equation on the line](../../../Analysis/partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md) treats the whole line)
- existence and uniqueness for the complex-valued first-order equation $\tau P'+P=2I'$ on $s>0$ with a given value $P(0^+)$
- the solution class above (piecewise $C^2$ with continuous first partial derivatives across $x=ct$) as its own definition page

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=95), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.6, Problem 6(a–b), printed p. 85, for the setting: the wave equation on the half-line with the boundary condition $u_x=\alpha u_{tt}$ at $x=0$, initial data $\phi$ and $c\phi'$, and the incident profile $e^{ikx}$. The main result is derived here.
