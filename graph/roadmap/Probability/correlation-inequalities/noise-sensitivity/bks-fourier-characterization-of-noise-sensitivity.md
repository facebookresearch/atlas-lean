# Fourier-spectral characterization of noise sensitivity

A sequence of Boolean functions $f_n : \{0, 1\}^{m_n} \to \{0, 1\}$ is noise sensitive if and only if for every fixed $k \ge 1$, the low-degree Fourier weight $\sum_{0 < |S| \le k} \hat{f}_n(S)^2$ vanishes as $n \to \infty$.

For any $f : \{0, 1\}^m \to \mathbb{R}$, write its Walsh–Fourier expansion $f(\omega) = \sum_S \hat{f}(S) \chi_S(\omega)$ over $S \subset \{1, \dots, m\}$, where $\chi_S(\omega) = \prod_{i \in S} (-1)^{\omega_i}$. By the [Fourier formula for noise stability](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab-eq-sum.md),

$$
\operatorname{Cov}\bigl(f_n(\omega),\, f_n(\omega^\varepsilon)\bigr) = \sum_{\emptyset \ne S \subset \{1, \dots, m_n\}} (1 - \varepsilon)^{|S|}\, \hat{f}_n(S)^2.
$$

Consequently, a sequence of Boolean functions $f_n : \{0, 1\}^{m_n} \to \{0, 1\}$ is noise sensitive if and only if for every integer $k \ge 1$,

$$
\lim_{n \to \infty} \sum_{0 < |S| \le k} \hat{f}_n(S)^2 = 0,
$$

and it is noise stable if and only if $\lim_{k \to \infty} \sup_n \sum_{|S| > k} \hat{f}_n(S)^2 = 0$.

## Depends on

- [Noise stability](../../../Combinatorics/boolean-functions/majority-is-least-stable-conjecture/noise-stability.md)
- [Noise sensitivity and noise stability of Boolean functions](noise-sensitivity-and-noise-stability-of-boolean-functions.md)
- [Fourier formula for noise stability](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab-eq-sum.md)

## Proof depends on

- [Noise stability](../../../Combinatorics/boolean-functions/majority-is-least-stable-conjecture/noise-stability.md)
- [Noise sensitivity and noise stability of Boolean functions](noise-sensitivity-and-noise-stability-of-boolean-functions.md)
- [Fourier formula for noise stability](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab-eq-sum.md)

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, Proposition 2.2, [Springer](https://doi.org/10.1007/BF02698830).
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter IV, Proposition IV.1 and Proposition IV.2.
