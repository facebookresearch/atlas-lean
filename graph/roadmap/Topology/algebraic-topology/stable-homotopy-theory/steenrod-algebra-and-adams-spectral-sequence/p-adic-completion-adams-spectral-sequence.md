# Mod-p Adams spectral sequence under p-adic completion

Let $p$ be a prime. For a spectrum $X$, let $X_b$ be its $p$-adic completion and $X_m = X_{\mathbb{Z}/(p^m)}$ for integers $m \ge 1$.

Let $X$ be a spectrum. Then for the [mod-$p$ Adams spectral sequence](classical-adams-spectral-sequence.md):

1. The map $X \to X_b$ induces an isomorphism of mod-$p$ Adams spectral sequences.
2. For every $k \in \mathbb{Z}$, $\pi_k(X_b) \cong \pi_k(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p$.
3. If $\pi_i(X)$ is finitely generated for every $i$, then $X_b \cong \operatorname{holim}_m X_m$, where $\operatorname{holim}$ is the homotopy inverse limit over $m \ge 1$.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Adams E-infinity identification for towers with trivial homotopy limit](adams-e-infinity-filtration-quotient.md)

## Expansion

- Define the Moore spectrum $S_G$ for an [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $G$ (J. F. Adams, Stable Homotopy and Generalised Homology, 1974, p. 200).
- Define the spectrum $X_G = X \wedge S_G$ for an abelian group $G$ (Ravenel, Section 2.1, Definition 2.1.14).
- Define the $p$-adic completion $X_b = X_{\mathbb{Z}_p}$ of a spectrum $X$ (Ravenel, Section 2.1, Definition 2.1.14).
- Define the spectra $X_m = X_{\mathbb{Z}/(p^m)}$ for integers $m \ge 1$ (Ravenel, Section 2.1, Definition 2.1.14).
- Define the homotopy inverse limit $\operatorname{holim}_i X_i$ of a tower of spectra (Ravenel, Section 2.1, Definition 2.1.10).
- Prove that the map $X \to X_b$ induces an isomorphism in mod-$p$ homology (J. F. Adams, Stable Homotopy and Generalised Homology, 1974, Part III, Proposition 6.7).
- Prove that $\pi_*(X_b) \cong \pi_*(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p$ (J. F. Adams, Stable Homotopy and Generalised Homology, 1974, Part III, Proposition 6.7).
- Prove that $X \wedge \prod_m S_{\mathbb{Z}/(p^m)} \simeq \prod_m X_{\mathbb{Z}/(p^m)}$ for $X$ of finite type (J. F. Adams, Stable Homotopy and Generalised Homology, 1974, Part III, Theorem 15.2).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Definition 2.1.14 and Lemma 2.1.15, pp. 46–47.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, Chicago Lectures in Mathematics, University of Chicago Press, 1974, Proposition 6.7, Theorem 15.2 and p. 200.
