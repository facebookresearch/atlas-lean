# Logarithmic savings for sums up to a quotient

Let $f$ be a complex function on the positive integers with $|f(m)|\le1$ for all $m$, and let $F(y)=\sum_{1\le m\le y}f(m)$ for real $y\ge1$. Suppose that for every real $A>0$ there is a constant $C_A>0$ with

$$
|F(y)|\le C_A\,\frac{y}{(\log y)^A}\qquad\text{for all real }y\ge2 .
$$

Then for all real $0<\varepsilon<1$ and $A>0$ the constant

$$
C_{\varepsilon,A}=C_A\,\varepsilon^{-A}+\Bigl(\frac{\log2}{\varepsilon}\Bigr)^A+\Bigl(\frac{A}{e\,\varepsilon}\Bigr)^A
$$

satisfies, for every real $x\ge2$ and every integer $1\le d\le x^{1-\varepsilon}$,

$$
1+|F(x/d)|\le C_{\varepsilon,A}\,\frac{x}{d\,(\log x)^A}.
$$

The bound is uniform in $d$. The summand $1$ on the left leaves room for the rounding of $x/d$ to an integer.

Here $\log$ is the natural logarithm, $e$ is its base, and the powers with the exponents $A$ and $1-\varepsilon$ are real powers.

## Depends on

- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for the natural logarithm
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for powers with real exponents

## Proof depends on

- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md), for the bound of $u^A$ by a multiple of $e^{\varepsilon u}$

## Expansion

Compare with the treatment of the remainder terms for Selberg's sequences in the literature on the parity barrier.

## Sources

- The statement and its proof are derived here.
