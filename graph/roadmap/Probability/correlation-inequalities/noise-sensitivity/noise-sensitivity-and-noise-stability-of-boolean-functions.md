# Noise sensitivity and noise stability of Boolean functions

A sequence of Boolean functions $f_n : \{0, 1\}^{m_n} \to \{0, 1\}$ is asymptotically noise sensitive if for every $\varepsilon \in (0, 1)$, resampling each bit independently with probability $\varepsilon$ makes $f_n(\omega)$ and $f_n(\omega^\varepsilon)$ asymptotically uncorrelated.

For an integer $m \ge 1$, let $\omega = (\omega_1, \dots, \omega_m)$ be uniform on the Boolean cube $\{0, 1\}^m$, and for $\varepsilon \in (0, 1)$ let $\omega^\varepsilon$ be obtained from $\omega$ by resampling each coordinate independently with probability $\varepsilon$ (leaving it unchanged with probability $1 - \varepsilon$). A sequence of Boolean functions $f_n : \{0, 1\}^{m_n} \to \{0, 1\}$ (or $\{-1, +1\}$) is:

1. **Asymptotically noise sensitive** if for every $\varepsilon \in (0, 1)$,

    $$
    \lim_{n \to \infty} \operatorname{Cov}\bigl(f_n(\omega),\, f_n(\omega^\varepsilon)\bigr) = 0.
    $$

2. **Asymptotically noise stable** if

    $$
    \lim_{\varepsilon \downarrow 0} \sup_{n \ge 1} \mathbb{P}\bigl(f_n(\omega) \ne f_n(\omega^\varepsilon)\bigr) = 0.
    $$

Non-degenerate sequences ($\liminf \operatorname{Var}(f_n) > 0$) cannot be both noise sensitive and noise stable.

## Expansion

For sign-valued outputs the [noise covariance](noise-covariance.md) and the [disagreement probability](noise-disagreement-probability.md) describe the two limits. Passing from the sign encoding to the zero-one encoding divides both covariance and variance by four, without changing the disagreement event. See also [noise stability](../../../Combinatorics/boolean-functions/majority-is-least-stable-conjecture/noise-stability.md).

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, Section 1, [Springer](https://doi.org/10.1007/BF02698830).
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter I, Definition I.9 and Definition I.10.
