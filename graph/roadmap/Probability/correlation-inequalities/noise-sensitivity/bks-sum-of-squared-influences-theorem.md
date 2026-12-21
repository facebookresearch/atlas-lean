# Benjamini–Kalai–Schramm sum-of-squared-influences criterion

If the sum of squared coordinate influences $\mathbb{H}(f_n) = \sum_{i=1}^{m_n} \operatorname{Inf}_i(f_n)^2$ tends to $0$, then $(f_n)$ is noise sensitive.

For a Boolean function $f : \{0, 1\}^m \to \{0, 1\}$ and coordinate $1 \le i \le m$, let $\operatorname{Inf}_i(f)$ be the [influence](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md) of bit $i$, which equals the flip probability $\mathbb{P}(f(\omega) \ne f(\omega^{\oplus i}))$, and define the **sum of squared influences** $\mathbb{H}(f) := \sum_{i=1}^m \operatorname{Inf}_i(f)^2$. If $\lim_{n \to \infty} \mathbb{H}(f_n) = 0$, then if $\lim_{n \to \infty} \mathbb{H}(f_n) = 0$, then for every fixed integer $k \ge 1$, $\sum_{0 < |S| \le k} \hat{f}_n(S)^2 \to 0$ and consequently $(f_n)$ is asymptotically noise sensitive. Quantitatively, by the Keller–Kindler theorem (via hypercontractivity), there exists an absolute constant $c > 0$ such that for every $f : \{0, 1\}^m \to \{0, 1\}$ and $\varepsilon \in (0, 1/2)$, with $W = \mathbb{H}(f)/4$,

$$
\operatorname{Cov}\bigl(f(\omega),\, f(\omega^\varepsilon)\bigr) \le 20\, W^{c \varepsilon}.
$$

## Depends on

- [Influence of a coordinate](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md)
- [Influence of a Boolean function as a flip probability](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence-eq-expect-ite-ne.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)

## Proof depends on

- [Hypercontractivity Theorem (Bonami–Beckner)](../../concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)
- [KKL inequality at $p = 1/2$ from the conditional statement](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/hypercontractivity-applied-to-discrete-derivativ/bph-kkl.md)
- [Influence of a coordinate](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md)
- [Influence of a Boolean function as a flip probability](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence-eq-expect-ite-ne.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, Theorem 1.3.
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter V, Theorem V.4.
- N. Keller and G. Kindler, *Quantitative relation between noise sensitivity and influences*, Combinatorica 33 (2013), 45–71, Theorem 4, [Springer](https://doi.org/10.1007/s00493-013-2719-2).
