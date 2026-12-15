# Mod-p Adams spectral sequence under p-adic completion

Let $p$ be a prime. For an abelian group $G$, including $G = 0$, and a spectrum $X$, write $X_G = X \wedge S_G$, where $S_G$ is the Moore spectrum associated with $G$ (Ravenel, Chapter 2, Section 2.1, Definition 2.1.14, p. 46). Write $X_b = X_{\mathbb{Z}_p}$ for the $p$-adic completion of $X$, where $\mathbb{Z}_p$ is the $p$-adic integers, and $X_m = X_{\mathbb{Z}/(p^m)}$ for integers $m \ge 1$, excluding $m = 0$. For $m = 0$, $\mathbb{Z}/(1) = 0$.

Let $X$ be a spectrum. Then for the [mod-$p$ Adams spectral sequence](classical-adams-spectral-sequence.md):

1. The map $X \to X_b$ induces an isomorphism of mod-$p$ Adams spectral sequences.
2. For every $k \in \mathbb{Z}$, including negative $k$ and $k = 0$, $\pi_k(X_b) \cong \pi_k(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p$.
3. If $X$ has finite type, then $X_b \cong \operatorname{holim}_m X_m$, where $\operatorname{holim}$ is the [homotopy inverse limit](adams-e-infinity-filtration-quotient.md) over $m \ge 1$. Part (3) is false for $X = S_{\mathbb{Q}}$, which is not of finite type.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Adams E-infinity identification for towers with trivial homotopy limit](adams-e-infinity-filtration-quotient.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Adams E-infinity identification for towers with trivial homotopy limit](adams-e-infinity-filtration-quotient.md)

## Expansion

- Define the Moore spectrum $S_G$ for an abelian group $G$ (cited in Ravenel, Section 2.1, 2.1.15, to J. F. Adams, Stable Homotopy and Generalised Homology, 1974, p. 200).
- Prove that the map $X \to X_b$ induces an isomorphism in mod-$p$ homology and $\pi_*(X_b) \cong \pi_*(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p$ (cited in Ravenel, Section 2.1, 2.1.15, to J. F. Adams, Stable Homotopy and Generalised Homology, Part III, Proposition 6.7).
- Prove that $X \wedge \prod_m S_{\mathbb{Z}/(p^m)} \simeq \prod_m X_{\mathbb{Z}/(p^m)}$ for $X$ of finite type (cited in Ravenel, Section 2.1, 2.1.15, to J. F. Adams, Stable Homotopy and Generalised Homology, Part III, Theorem 15.2 with $X = E$ and $R = \mathbb{Z}$).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Definition 2.1.14 and Lemma 2.1.15, pp. 46–47.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, Chicago Lectures in Mathematics, University of Chicago Press, 1974, Proposition 6.7, Theorem 15.2 and p. 200.
