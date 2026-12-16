# Inspection paradox: length-biased covering interval

Sampling uniformly in a long time window weights each interval in proportion to its duration, rather than counting each interval once. Pathwise, the fraction of time spent in intervals of length at most $x$ converges to the length-biased law $u\,dF(u)/E X$. Its mean is $E X^2/E X\ge E X$.

## Setting and conventions

Let $X_1,X_2,\dots$ be independent and identically distributed with distribution function $F$. Assume:

- $X_i>0$ almost surely (strictly positive intervals);
- $\mu=E X_1$ satisfies $0<\mu<\infty$.

Put $S_0=0$ and $S_n=X_1+\dots+X_n$ for $n\ge 1$, so a renewal occurs at time $0$ (an ordinary, non-delayed process). For $s\ge 0$ let $N(s)=\max\{n\ge 0:S_n\le s\}$. Because $X_i>0$ and $\mu>0$, $S_n\to\infty$ almost surely, so $N(s)$ is finite for every $s$. The interval covering $s$ is $[S_{N(s)},S_{N(s)+1})$, and its length is

$$
L(s)=S_{N(s)+1}-S_{N(s)}=X_{N(s)+1}.
$$

In the notation of [Age and excess life of a renewal process](age-and-excess-life.md), $L(s)=A(s)+Y(s)$. Here $A(s)=s-S_{N(s)}$ is the age and $Y(s)=S_{N(s)+1}-s$ is the excess life. Whether the endpoints are open or closed changes $L$ only on the countable set of renewal epochs, which has Lebesgue measure zero, so it does not affect any time average below.

Define the length-biased distribution function $G$ on $\mathbb{R}$ by $G(x)=0$ for $x<0$ and

$$
G(x)=\frac{1}{\mu}\int_{[0,x]}u\,dF(u)=\frac{E\bigl[X_1\,1\{X_1\le x\}\bigr]}{\mu},\qquad x\ge 0.
$$

The denominator is nonzero because $\mu>0$. $G$ is a distribution function, since $G(x)\uparrow E X_1/\mu=1$ as $x\to\infty$. The closed interval $[0,x]$ includes any atom of $F$ at $x$, which matches the non-strict event $\{L(s)\le x\}$.

## Statement

**Theorem (time-average inspection paradox).** Under the hypotheses above:

1. For every fixed $x\in\mathbb{R}$, almost surely

$$
\lim_{t\to\infty}\frac{1}{t}\int_0^t 1\{L(s)\le x\}\,ds=G(x).
$$

2. If $E X_1^2<\infty$, then almost surely

$$
\lim_{t\to\infty}\frac{1}{t}\int_0^t L(s)\,ds=\frac{E X_1^2}{\mu}=\int_{[0,\infty)}u\,dG(u).
$$

3. If $E X_1^2<\infty$, then $E X_1^2/\mu\ge\mu$, with equality if and only if $X_1$ is almost surely constant. If $E X_1^2=\infty$, the time average in part 2 diverges to $+\infty$ almost surely.

No nonarithmetic (non-lattice) hypothesis on $F$ is needed. Every statement is a pathwise time average along one sample path.

These are limits of occupation fractions, not assertions about sampling at one fixed time. A time chosen uniformly and independently in $[0,t]$, conditional on the renewal path, samples the occupation distribution in that window.

## Proof

All three averages are handled with the [Renewal-reward theorem](../renewal-processes/renewal-reward-theorem.md). The partial final cycle is controlled directly.

*Cycle rewards.* Let $h:(0,\infty)\to[0,\infty)$ be measurable, and set $R(s)=h(L(s))$. On the $n$th cycle $[S_{n-1},S_n)$ we have $L(s)=X_n$. The reward collected over that cycle is therefore

$$
R_n=\int_{S_{n-1}}^{S_n}h(L(s))\,ds=X_n\,h(X_n).
$$

The $R_n$ are independent and identically distributed because they are functions of the $X_n$.

*Sandwich over the partial final cycle.* Since $h\ge 0$ and $S_{N(t)}\le t<S_{N(t)+1}$,

$$
\sum_{n=1}^{N(t)}R_n\le\int_0^t h(L(s))\,ds\le\sum_{n=1}^{N(t)+1}R_n.
$$

*Limits.* Because $S_n\to\infty$ almost surely, $N(t)\to\infty$, and the strong law gives $N(t)/t\to 1/\mu$ almost surely. Suppose $E R_1<\infty$. The strong law applied to the $R_n$, combined with $N(t)\to\infty$, gives

$$
\frac{1}{t}\sum_{n=1}^{N(t)}R_n=\frac{N(t)}{t}\cdot\frac{1}{N(t)}\sum_{n=1}^{N(t)}R_n\longrightarrow\frac{E R_1}{\mu}.
$$

The upper sum has the same limit, because $(N(t)+1)/t\to 1/\mu$. Hence almost surely

$$
\lim_{t\to\infty}\frac{1}{t}\int_0^t h(L(s))\,ds=\frac{E\bigl[X_1h(X_1)\bigr]}{\mu}.
$$

*Part 1.* Take $h(u)=1\{u\le x\}$. Then $0\le R_1\le X_1$, so $E R_1\le\mu<\infty$, and the limit is $E[X_1 1\{X_1\le x\}]/\mu=G(x)$. For $x<0$ both sides are $0$, because $L>0$.

*Part 2.* Take $h(u)=u$, so $R_1=X_1^2$ and $E R_1=E X_1^2<\infty$. The identity $\int u\,dG(u)=\mu^{-1}\int u^2\,dF(u)$ follows from the density $dG/dF(u)=u/\mu$.

*Part 3.* By Jensen's inequality, $E X_1^2\ge(E X_1)^2=\mu^2$. Dividing by $\mu>0$ gives $E X_1^2/\mu\ge\mu$. Equality holds if and only if $\operatorname{Var}X_1=0$, that is, if and only if $X_1=\mu$ almost surely.

For the divergent case, assume $E X_1^2=\infty$ and fix $M>0$. Take $h(u)=\min(u,M)$. Then $R_1\le MX_1$ is integrable, so almost surely

$$
\liminf_{t\to\infty}\frac{1}{t}\int_0^t L(s)\,ds\ge\frac{E\bigl[X_1\min(X_1,M)\bigr]}{\mu}.
$$

The right side increases to $E X_1^2/\mu=\infty$ as $M\to\infty$ by monotone convergence. Intersecting over $M\in\mathbb{N}$ gives the almost-sure divergence. $\blacksquare$

## Depends on

- [Age and excess life](age-and-excess-life.md)

## Proof depends on

- [Age and excess life](age-and-excess-life.md)
- [Renewal-reward theorem](../renewal-processes/renewal-reward-theorem.md)

## Sources

- [Robert Gallager, Discrete Stochastic Processes, MIT 6.262 course notes (2011), Chapter 4, Sections 4.4 and 4.7](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap04/)
