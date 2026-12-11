# Odd harmonics of a string plucked at its midpoint

Take a fixed string of length $2$ with wave speed $1$ and zero initial velocity. Its initial displacement rises linearly from $0$ to $1/10$ at the midpoint and falls linearly to $0$ at the right endpoint:

$$ f(x)=\begin{cases}x/10,&0\le x\le1,\\(2-x)/10,&1<x\le2.\end{cases} $$

The Fourier series for its displacement contains only the odd spatial modes:

$$ u(x,t)=\sum_{j=1}^{\infty}\frac{4(-1)^{j+1}}{5(2j-1)^2\pi^2}\sin\!\left(\frac{(2j-1)\pi x}{2}\right)\cos\!\left(\frac{(2j-1)\pi t}{2}\right). $$

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Sine-series representation of a fixed-end string displacement](fixed-end-string-sine-series.md): zero initial velocity leaves only the temporal cosine factors.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): after rescaling a period, the odd extension of the pluck is continuous and of bounded variation, so its sine series recovers the initial shape.

## Expansion

Supply the calculation of the sine coefficients of the two linear pieces, stated but not worked out in Lebl, §4.7, Example 4.7.1, p. 247.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.7, Example 4.7.1, pp. 246–247, especially the initial shape in Figure 4.21 and the odd-index series on p. 247. See also Theorem 4.3.1, p. 211, on pointwise convergence at continuity points, and Theorem 4.4.1, p. 220, on the sine series of an odd extension.
