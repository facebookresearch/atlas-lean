# Adams E-infinity term for spectra of finite type

Let $p$ be a prime, with $p \ge 2$ including $p = 2$ and excluding $0$, $1$ and composite integers. Let $X$ be a spectrum of finite type, excluding $X = S_{\mathbb{Q}}$, with a [mod-$p$ Adams resolution](classical-adams-spectral-sequence.md) $(X_s, g_s)$ indexed by $s \ge 0$, including $s = 0$. Let $X_b$ be the [$p$-adic completion](p-adic-completion-adams-spectral-sequence.md) of $X$, with $\pi_*(X_b) \cong \pi_*(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p$, and let $(X^s_b, \hat{g}_s)$ be the mod-$p$ Adams resolution for $X_b$ obtained by smashing $(X_s, g_s)$ with $S_{\mathbb{Z}_p}$ (Ravenel, Chapter 2, Section 2.1, proof of Theorem 2.1.1(b), p. 47). Write $u = t - s$ for $s \ge 0$ and $t \in \mathbb{Z}$, including $s = 0$, $t = 0$, negative $t$ and $u = 0$, and $F^s(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p) = \operatorname{im}(\pi_u(X^s_b) \to \pi_u(X_b))$. Then $\bigcap_{s \ge 0} F^s(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p) = 0$, and for every $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_\infty^{s,t} \cong F^s(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p) \big/ F^{s+1}(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p).
$$

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Mod-p Adams spectral sequence under p-adic completion](p-adic-completion-adams-spectral-sequence.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Adams E-infinity identification for towers with trivial homotopy limit](adams-e-infinity-filtration-quotient.md)
- [Mod-p Adams spectral sequence under p-adic completion](p-adic-completion-adams-spectral-sequence.md)
- [Homotopy limit of Adams towers for connective finite p-group spectra](connective-finite-p-group-adams-tower-limit.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Theorem 2.1.1(b), p. 47.
