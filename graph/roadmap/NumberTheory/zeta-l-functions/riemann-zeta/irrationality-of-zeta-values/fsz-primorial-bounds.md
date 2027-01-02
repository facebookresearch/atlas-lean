# Primorial bounds for the Fischler–Sprang–Zudilin construction

Fix a real number $0<\eta<1/3$. There is an integer $S\ge3$ such that the following bounds hold for every odd integer $s\ge S$. Set

$$
x=(1-2\eta)\log s,\qquad
D=\prod_{p\le x}p,\qquad
\delta=\#\{d\in\mathbb Z_{>0}:d\mid D\}.
$$

Here $p$ runs over primes, $\pi(x)$ counts those primes, and all logarithms are natural.
Then

$$
\begin{aligned}
\log D &= \sum_{p\le x}\log p\le(1-\eta)\log s,\\
D &\le s^{1-\eta},\qquad D\log D\le s^{1-\eta}\log s.
\end{aligned}
$$

The number of positive divisors is $\delta=2^{\pi(x)}$, with

$$
\log\delta=\pi(x)\log 2\ge (1-3\eta)(\log 2)\frac{\log s}{\log\log s}.
$$

## Proof depends on

- [Prime number theorem](../../../distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md)
- [Prime number theorem implies the theta asymptotic](../../../distribution-of-primes/prime-number-theorem/prime-number-theorem/theta-is-equivalent-of-prime-counting-is.md)

## Sources

- S. Fischler, J. Sprang and W. Zudilin, [*Many odd zeta values are irrational*](https://arxiv.org/abs/1803.08905v2), *Compositio Mathematica* 155 (2019), 938–952. In arXiv:1803.08905v2, §5, p. 11, the opening two paragraphs and displays for $\log D$ and $\log\delta$.
