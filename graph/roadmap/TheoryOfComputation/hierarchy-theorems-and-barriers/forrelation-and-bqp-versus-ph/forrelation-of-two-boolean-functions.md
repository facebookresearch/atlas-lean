# Forrelation of two Boolean functions

For $f, g : \{0,1\}^n \to \{\pm 1\}$, with $n \ge 0$ and $N = 2^n$, the *forrelation* is

$$
\Phi(f, g) = \frac{1}{\sqrt N}\sum_{y \in \{0,1\}^n} \hat f(y)\, g(y), \qquad \hat f(y) = \frac{1}{N}\sum_{x \in \{0,1\}^n} f(x)(-1)^{x\cdot y} .
$$

This is the correlation of $g$ with the Fourier transform of $f$. Each bit string in $\{0,1\}^n$ is identified with the set of its $1$-coordinates. A Boolean output is read as $+1$ for true and $-1$ for false, and for $n = 0$ the only input is the empty string.

## Remarks

The source's claims beyond the statement above. Aaronson and Ambainis (Section 1.1.1) give the [double-sum form](forrelation-eq-walsh-sum.md) and the [bound on the absolute value](abs-forrelation-le-one.md). In the Forrelation problem one has [oracle access to $f$ and $g$](one-query-quantum-algorithm-for-forrelation.md) and must distinguish $|\Phi(f,g)|\le 1/100$ from $\Phi(f,g)\ge 3/5$, [promised that one holds](forrelation-promise-iff.md).

## Sources

- Scott Aaronson, Andris Ambainis, "Forrelation: a problem that optimally separates quantum from classical computing", SIAM Journal on Computing 47(3) (2018), STOC (2015); arXiv:1411.5729.
- Scott Aaronson, Andris Ambainis, "The need for structure in quantum speedups", Theory of Computing 10 (2014); arXiv:0911.0996.
