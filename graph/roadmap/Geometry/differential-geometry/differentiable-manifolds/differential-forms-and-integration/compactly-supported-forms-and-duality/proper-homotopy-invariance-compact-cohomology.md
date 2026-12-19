# Proper homotopy invariance of compactly supported cohomology

Let $M$ and $N$ be smooth, Hausdorff and second countable manifolds without boundary, with real coefficients for forms. Let $f,g:M\to N$ be smooth proper maps, where proper means the preimage of every compact set is compact, and suppose $f$ and $g$ are properly differentiably homotopic, meaning there exists a smooth homotopy $h:M\times\mathbb{R}\to N$ from $f$ to $g$ whose restriction to $M\times[0,1]$ is proper. Write $H_c^q$ for the [smooth $q$-forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md) with compact support that are closed ($d\omega=0$) modulo $d$ of compactly supported forms, where $d$ is [exterior differentiation](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md) with [$d^2=0$](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-theory.md). Then $f^*=g^*:H_c^*(N)\to H_c^*(M)$ in every integer degree $q$ (including $q=0$), with $H_c^q(M)=0$ for $q<0$ or $q>\dim M$ and $H_c^q(N)=0$ for $q<0$ or $q>\dim N$.

## Depends on

- [Smooth forms on the whole manifold](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md)
- [Exterior differentiation of global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md)
- [The exterior derivative laws, including square-zero](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-theory.md)

## Proof depends on

None.

## Expansion

- Prove that there is a linear map $K$ from the forms on $M\times\mathbb R$ whose support projects to a compact subset of $M$ to $\Omega_c(M)$, of degree $-1$, with $d\circ K+K\circ d=J_1^*-J_0^*$, where $J_t(x)=(x,t)$ (stated without proof in Paulin, 2026, §6.4, Proposition 6.44, pp. 261–262).
- Prove that Proposition 6.44 gives $f^*=g^*$ on $H_c^*(N)$ (stated without proof in Paulin, 2026, §6.4, p. 261).

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §6.4, Théorème 6.43 and Proposition 6.44, p. 261.
- Frédéric Paulin, *Géométrie différentielle élémentaire*, version préliminaire, PDF dated 13 April 2026 (SHA-256 1a5a0a97cf5a2f0d808440192b7c9ab64d96dd0ab5cafc50281ea8fc73e0a224), read; pp. 259–263.
