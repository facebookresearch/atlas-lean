# The Eisenstein series of Γ₀(N) at the cusp ∞ through Epstein zeta functions

Let $N \ge 1$. For $z = x + iy$ in the upper half-plane and $\operatorname{Re}(s) > 1$ let

$$E_N(z, s) = y^s + \sum_{c > 0,\ N \mid c} \ \sum_{d \in \mathbb{Z},\ (c, d) = 1} \frac{y^s}{|cz + d|^{2s}}$$

be the Eisenstein series of $\Gamma_0(N)$ at the cusp $\infty$, with $|cz + d|^{2s} = (|cz + d|^2)^s$, and for $w$ in the upper
half-plane let $Z(w, s) = \sum_{(m, n) \ne (0, 0)} \operatorname{Im}(w)^s / |m + n w|^{2s}$. Then for $\operatorname{Im} z > 0$ and
$\operatorname{Re} s > 1$,

$$2\, \zeta_N(2s)\, E_N(z, s) = N^{-s} \sum_{d \mid N} \mu(d)\, d^{-s}\, Z(Nz/d, s),$$

where $\mu$ is the Möbius function and $\zeta_N(2s) = \sum_{(n, N) = 1} n^{-2s}$ is the $L$-series of the principal character
mod $N$.

Both signs of $(c, d)$ counted, $2 E_N$ is the sum over the coprime pairs with $N \mid c$; multiplying by $\zeta_N(2s)$ gives
the sum over the pairs with $N \mid c$ and $(d, N) = 1$, and Möbius inversion turns it into $\sum_{d \mid N} \mu(d) S_d$, where
$S_d$ is the sum over the pairs $(c, d')$ with $N \mid c$ and $d \mid d'$, which is $(dN)^{-s} Z(Nz/d, s)$.

The continuation of $\zeta_N(2s) E_N(z, s)$ that this identity gives is on
[its own page](continuation-of-the-eisenstein-series-of-gamma0.md).

## Sources

- A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312: §2, p. 303 (the computation of
  $2\zeta_N(2s) F_N(\tau, s)$ as $\sum_{d \mid N} \mu(d) d^{-2s} G(N\tau/d, s)$, with $G(\tau, s) = \sum'_{m, n} |m\tau + n|^{-2s}$,
  so that $\operatorname{Im}(w)^s G(w, s) = Z(w, s)$ and $E_N = y^s F_N$).
