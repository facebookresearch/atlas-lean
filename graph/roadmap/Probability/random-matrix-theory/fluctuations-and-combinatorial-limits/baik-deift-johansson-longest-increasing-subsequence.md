# Baik-Deift-Johansson theorem on longest increasing subsequences

The length of the longest increasing subsequence of a uniform random permutation, centred at 2 sqrt(N) and scaled by N^{1/6}, converges to the Tracy-Widom GUE distribution.

**Theorem (Baik, Deift and Johansson).** For $N\ge1$ let $\pi$ be a uniformly random permutation of $\{1,\dots,N\}$ and let $\ell_N$ be the length of its longest increasing subsequence, the largest $k$ for which there are $i_1<\dots<i_k$ with $\pi(i_1)<\dots<\pi(i_k)$. Then for every $x\in\mathbb{R}$,

$$
\lim_{N\to\infty}P\Big(\frac{\ell_N-2\sqrt N}{N^{1/6}}\le x\Big)=F_2(x),
$$

where $F_2$ is the Tracy-Widom distribution of the rescaled largest eigenvalue of the Gaussian unitary ensemble. Moreover all moments converge: $E\big((\ell_N-2\sqrt N)N^{-1/6}\big)^m\to\int x^m\,dF_2(x)$ for every $m\ge1$.

## Expansion

Gessel's identity expresses the Poissonized distribution $e^{-\lambda}\sum_N\frac{\lambda^N}{N!}P(\ell_N\le n)$ as a Toeplitz determinant $D_{n}(e^{\sqrt\lambda(z+z^{-1})})$ on the unit circle. Its asymptotics in the double scaling $n=2\sqrt\lambda+x\lambda^{1/6}$ are obtained by a Riemann-Hilbert analysis of the associated orthogonal polynomials on the circle, with the Painlevé II parametrix producing $F_2$. Depoissonization uses monotonicity of $P(\ell_N\le n)$ in $N$. Pages needed: Gessel's Toeplitz identity, the Riemann-Hilbert steepest-descent analysis and the depoissonization lemma.

## Depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [Tracy–Widom edge scaling limit for the Gaussian unitary ensemble](../../point-processes/determinantal-spectral-processes/gue-edge-scaling-tracy-widom-limit.md)

## Proof depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [Tracy–Widom edge scaling limit for the Gaussian unitary ensemble](../../point-processes/determinantal-spectral-processes/gue-edge-scaling-tracy-widom-limit.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../../point-processes/determinantal-spectral-processes/fredholm-determinant-gap-probability.md)

## Sources

- J. Baik, P. Deift and K. Johansson, On the distribution of the length of the longest increasing subsequence of random permutations, Journal of the American Mathematical Society 12(4) (1999), 1119-1178, Theorem 1.1, <https://doi.org/10.1090/S0894-0347-99-00307-0>
