# Noise sensitivity of monotone functions is equivalent to vanishing squared influences

For monotone Boolean functions the Benjamini–Kalai–Schramm criterion is also necessary: $(f_n)$ is noise sensitive if and only if $\mathbb{H}(f_n) \to 0$.

Let $f_n : \{0, 1\}^{m_n} \to \{0, 1\}$ be monotone Boolean functions, with influences $\operatorname{Inf}_i(f_n)$ and $\mathbb{H}(f_n) = \sum_i \operatorname{Inf}_i(f_n)^2$. If each $f_n$ is monotone, then $\hat{f}_n(\{i\}) = -\frac{1}{2}\operatorname{Inf}_i(f_n)$, so $\sum_{|S|=1} \hat{f}_n(S)^2 = \frac{1}{4}\mathbb{H}(f_n)$; therefore $(f_n)$ is noise sensitive if and only if $\mathbb{H}(f_n) \to 0$.

## Depends on

- [Influence of a coordinate](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)
- [Benjamini–Kalai–Schramm sum-of-squared-influences criterion](bks-sum-of-squared-influences-theorem.md)

## Proof depends on

- [Influence of a coordinate](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)
- [Benjamini–Kalai–Schramm sum-of-squared-influences criterion](bks-sum-of-squared-influences-theorem.md)

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, Theorem 1.4.
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter IV, Proposition IV.4.
