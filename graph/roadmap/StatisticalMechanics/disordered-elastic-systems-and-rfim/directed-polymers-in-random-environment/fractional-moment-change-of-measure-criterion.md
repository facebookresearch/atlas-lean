# Fractional moment with change of measure and a finite-volume criterion

A fractional moment of the normalized partition function, lowered by tilting the environment and checked at one finite scale, bounds the free energy away from the annealed value. For the one-dimensional Gaussian polymer the criterion already gives a bound of order $\beta^4$, up to a logarithmic factor.

Let $d = 1$ and let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}}$ be i.i.d. standard Gaussian. Write

$$
W_N = \mathbb{P}\Bigl[\exp\Bigl(\sum_{i=1}^{N} \bigl[\beta \omega(i, S_i) - \tfrac{1}{2}\beta^2\bigr]\Bigr)\Bigr]
$$

for the normalized partition function of the simple random walk $S$ of length $N$, and let $\lambda(\beta) - p(\beta) \ge 0$ be the gap between the annealed and the quenched free energy, so that $\lim_N N^{-1} \log W_N = -(\lambda(\beta) - p(\beta))$ almost surely.

**Proposition (fractional moment criterion in $d = 1$).** There is a constant $c > 0$ such that for every $\beta \le 1$,

$$
\lambda(\beta) - p(\beta) \ \ge\ \frac{c\, \beta^4}{(|\log \beta| + 1)^2}.
$$

In particular the gap is strictly positive at every $\beta > 0$ small enough, so very strong disorder holds there.

The argument fixes an exponent $\theta < 1$ and a single scale $n$, and bounds $\mathbb{E}[W_n^\theta]$ rather than $W_n$ itself, which is finite without any moment assumption beyond the one above. The expectation is lowered by replacing the law of the environment on the scale-$n$ block by a tilted law, chosen so that the two laws stay close while the tilted one makes a large $W_n$ unlikely. A value of $\mathbb{E}[W_n^\theta]$ below a threshold at that one scale forces exponential decay of $\mathbb{E}[W_N^\theta]$ in $N$, hence a strictly negative free energy. The source takes $n \asymp C |\log \beta|^2 \beta^{-4}$ and $\theta = 1 - (\log n)^{-1}$; the logarithmic factor in the bound comes from that choice of $\theta$.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function $Z_n(\beta)$ and its normalization $W_n(\beta)$
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy and the annealed bound $p(\beta) \le \lambda(\beta)$

## Proof depends on

- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): $W_n(\beta)$ as a martingale

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): Proposition 2.1 and §2, as read in the author's preprint [arXiv:0901.0699](https://arxiv.org/abs/0901.0699), whose numbering is used here; the published edition was not read. The source writes $p(\beta)$ for $-(\lambda(\beta) - p(\beta))$ of this page, that is for the free energy of the normalized partition function.
