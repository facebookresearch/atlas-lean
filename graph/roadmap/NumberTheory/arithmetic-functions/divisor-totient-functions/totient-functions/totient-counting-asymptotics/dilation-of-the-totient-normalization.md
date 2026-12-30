# Dilation of the totient normalization and its jumps

Let $U(x)$, $m(x)$, $\lambda$ be as on the page on the [renewal normalization](totient-counting-normalization.md), let $\gamma$ be as on the page on the [renewal root](renewal-root-of-the-totient-coefficients.md), and let $c>0$ be a real number. For all large $x$ one has $|m(cx)-m(x)|\le1$, and as $x\to\infty$

$$
\frac{U(cx)}{U(x)}=(c+o(1))\cdot
\begin{cases}
1&\text{if }m(cx)=m(x),\\
\lambda/\gamma&\text{if }m(cx)=m(x)+1,\\
\gamma/\lambda&\text{if }m(cx)=m(x)-1.
\end{cases}
$$

If $c>1$, the second case occurs for arbitrarily large $x$; if $c<1$, the third does. As $\gamma<\lambda$, the quotient $U(cx)/U(x)$ has no limit for $c\ne1$, so $U$ is not regularly varying. If a function $V$ satisfies $V(cx)/V(x)\to c$ for some $c>1$, then $V(x)/U(x)$ has no positive finite limit.

## Depends on

- [Renewal normalization and phase for totient counts](totient-counting-normalization.md)
- [The renewal root of the totient coefficients](renewal-root-of-the-totient-coefficients.md)

## Expansion

A further page can state how a factor that depends on the phase $\theta(x)$ has to jump between $\theta\to1$ and $\theta=0$ to compensate for these jumps. The proof compares $G(x,m)$ and $G(x,m+1)$ at the points where $\psi(\log\log x)$ is an integer.

## Sources

- OpenAI, TotientAsymptotic comparator (not read; unverified), for the normalization $U(x)$.
- The theorem is derived here.
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
