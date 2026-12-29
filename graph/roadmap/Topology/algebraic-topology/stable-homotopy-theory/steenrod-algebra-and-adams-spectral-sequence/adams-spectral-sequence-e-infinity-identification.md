# Adams E-infinity term for spectra of finite type

Let $p$ be a prime. Let $X$ be a connective spectrum such that $\pi_i(X)$ is finitely generated for every $i$, with a [mod-$p$ Adams resolution](adams-resolution.md) $(X_s, g_s)$. Let $X_b$ be the $p$-adic completion of $X$, and let $(X^s_b, \hat{g}_s)$ be the mod-$p$ Adams resolution for $X_b$ obtained by smashing $(X_s, g_s)$ with $S_{\mathbb{Z}_p}$. Write $u = t - s$ for $s \ge 0$ and $t \in \mathbb{Z}$, and $F^s(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p) = \operatorname{im}(\pi_u(X^s_b) \to \pi_u(X_b))$. Then $\bigcap_{s \ge 0} F^s(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p) = 0$, and for every $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_\infty^{s,t} \cong F^s(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p) \big/ F^{s+1}(\pi_u(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p).
$$

## Depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Adams E-infinity identification for towers with trivial homotopy limit](adams-e-infinity-filtration-quotient.md)
- [Mod-p Adams spectral sequence under p-adic completion](p-adic-completion-adams-spectral-sequence.md)
- [Homotopy limit of Adams towers for connective finite p-group spectra](connective-finite-p-group-adams-tower-limit.md)

## Expansion

- Define the spectrum $X_G = X \wedge S_G$ for an [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $G$ (Ravenel, Section 2.1, Definition 2.1.14).
- Define the $p$-adic completion $X_b = X_{\mathbb{Z}_p}$ of a spectrum $X$ (Ravenel, Section 2.1, Definition 2.1.14).
- Define the spectra $X_m = X_{\mathbb{Z}/(p^m)}$ for integers $m \ge 1$ (Ravenel, Section 2.1, Definition 2.1.14).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Theorem 2.1.1(b), p. 47.
