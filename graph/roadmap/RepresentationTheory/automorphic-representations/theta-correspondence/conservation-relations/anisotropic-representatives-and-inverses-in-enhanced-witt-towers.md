# Anisotropic representatives and inverses in enhanced Witt towers

Fix $U$, $D$, $\psi$ and the commutative monoid $\widehat W_U^+$ as in
[Witt towers of enhanced oscillator representations](witt-towers-of-enhanced-oscillator-representations.md).
Use its specified hyperbolic enhancement $H_U=(H,\omega_U)$, not an
arbitrary character twist. The plane $H$ has $D$-dimension two and
split rank one. In the polarized Schwartz–Bruhat model of $\omega_U$,
$\bar g$ acts by pullback along $g^{-1}$, with $g$ its image in $G(U)$.
Let $W_U$ consist of the classes for the relation

$$
\sigma\sim\tau\quad\Longleftrightarrow\quad
\sigma+aH_U=\tau+bH_U\quad\text{for some }a,b\in\mathbb Z_{\ge 0}.
$$

Addition in $\widehat W_U^+$ is cancellative. Every tower $t\in W_U$
contains exactly one anisotropic enhancement $\sigma_t$, meaning that
its space has no nonzero totally isotropic subspace, and

$$
t=\{\sigma_t+mH_U:m\in\mathbb Z_{\ge 0}\}.
$$

For each $\sigma=(V,\omega)$ of dimension $d=\dim_D V$, there is a
unique enhancement class $\sigma^\vee$ such that

$$
\sigma+\sigma^\vee=dH_U.
$$

The sum $[\sigma]+[\tau]=[\sigma+\tau]$ is independent of the
representatives and makes $W_U$ an abelian group. The identity is the
tower of the monoid zero and $-[\sigma]=[\sigma^\vee]$. For $d=0$ the
enhancement still carries a character of $G(U)$, and the inverse uses
its reciprocal.

## Depends on

- [Witt towers of enhanced oscillator representations](witt-towers-of-enhanced-oscillator-representations.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Differences and complements of oscillator enhancements](differences-and-complements-of-oscillator-enhancements.md)
- Witt decomposition for the underlying $(-\epsilon)$-Hermitian spaces, with the number of hyperbolic planes equal to the split rank.

## Expansion

Separate cancellation in the monoid from stabilization in the tower.
Track the split rank when removing $H_U$, and determine the enhancement
of the negative form needed for the inverse.

## Sources

The tower description and group law are derived here. The reference
gives context for the tower conventions.

- B. Sun and C.-B. Zhu, *Conservation relations for local theta correspondence*, [arXiv:1204.2969v3](https://arxiv.org/abs/1204.2969v3) (2014), §1.4, the paragraphs after Definition 1.9, pp. 6–7 (not read; unverified), §3.3, Proposition 3.11, parts (b) and (c), p. 19 (not read; unverified), and §7.1, p. 42 (not read; unverified), for the archimedean case.
