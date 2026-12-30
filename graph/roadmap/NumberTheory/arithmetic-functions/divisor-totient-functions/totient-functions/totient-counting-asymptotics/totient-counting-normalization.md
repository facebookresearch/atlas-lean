# Renewal normalization and phase for totient counts

For real $x\ge1$ let $V(x)$ be the number of distinct values $\varphi(n)\le x$ of [Euler's totient function](../../euler-s-totient-function/euler-totient.md) at positive integers $n$.

Let $\rho$, $\lambda=\log(1/\rho)$ and $g_0,g_1,g_2,\dots$ be the [renewal root and the renewal coefficients](renewal-root-of-the-totient-coefficients.md). For $x\ge\exp(\exp(e))$ put

$$
B(x)=\log\log x,\qquad \psi(b)=\frac{\log b-\log\log b}{\lambda}\quad(b\ge e).
$$

On $[e,\infty)$ the function $\psi$ is increasing, with $\psi(e)=1/\lambda>0$, and it tends to infinity. So

$$
m(x)=\lfloor\psi(B(x))\rfloor,\qquad \theta(x)=\psi(B(x))-m(x)
$$

are a natural number and a number in $[0,1)$; $\theta(x)$ is the *phase* of $x$. The *renewal normalization* is

$$
G(x,j)=\frac{B(x)^j}{j!\,\prod_{i=1}^jg_i}\quad(j\ge0),\qquad U(x)=\frac{x}{\log x}\,G\bigl(x,m(x)\bigr).
$$

Nothing is asserted here about the relation between $V$ and $U$.

## Depends on

- [The renewal root of the totient coefficients](renewal-root-of-the-totient-coefficients.md)
- [Euler's totient function](../../euler-s-totient-function/euler-totient.md)

## Expansion

Find the corresponding normalization in Ford's work on the distribution of totients and give its locator. The effect of multiplying $x$ by a constant is on [the page on dilation](dilation-of-the-totient-normalization.md).

## Sources

- OpenAI, TotientAsymptotic comparator (not read; unverified), for the normalization $U(x)$.
- The form given here is defined here.
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
