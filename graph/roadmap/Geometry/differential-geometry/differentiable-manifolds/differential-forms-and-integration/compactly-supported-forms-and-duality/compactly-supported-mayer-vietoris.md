# Compactly supported Mayer–Vietoris sequence

Let $M$ be a smooth, Hausdorff and second countable manifold without boundary, with real coefficients for forms, and let $U,V$ be open subsets covering $M$, allowing $U\cap V$ empty. Write $\Omega_c$ for [smooth forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md) with compact support, with [exterior differentiation](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md) $d$ satisfying [$d^2=0$](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-theory.md). For open $A\subset B$, let $e_{A,B}$ be extension by zero $\Omega_c(A)\to\Omega_c(B)$. Put $i^c=e_{U\cap V,U}$, $j^c=e_{U\cap V,V}$, $i_c=e_{U,M}$, $j_c=e_{V,M}$, and define $I(\omega)=(i^c\omega,j^c\omega)$ and $J(\omega,\omega')=i_c\omega-j_c\omega'$. Then $0\to\Omega_c(U\cap V)\xrightarrow{I}\Omega_c(U)\times\Omega_c(V)\xrightarrow{J}\Omega_c(M)\to0$ is short exact as cochain complexes, inducing via the cohomology maps $I^*,J^*$ and connecting maps $\delta$ a long exact sequence $\cdots\to H_c^{k-1}(M)\xrightarrow{\delta}H_c^k(U\cap V)\xrightarrow{I^*}H_c^k(U)\times H_c^k(V)\xrightarrow{J^*}H_c^k(M)\xrightarrow{\delta}H_c^{k+1}(U\cap V)\to\cdots$ for every integer $k$ (including $k=0$), with $H_c^k(M)=0$ for $k<0$ or $k>\dim M$, and similarly for $U$, $V$ and $U\cap V$.

## Expansion

- Prove that extension by zero $\Omega_c(A)\to\Omega_c(B)$ commutes with $d$ (stated without proof in Paulin, 2026, §6.4, p. 263).

## Depends on

- [Smooth forms on the whole manifold](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md)
- [Exterior differentiation of global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md)
- [The exterior derivative laws, including square-zero](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-theory.md)

## Proof depends on

- [Smooth partitions of unity subordinate to open covers](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §6.4, Théorème 6.46, p. 263.
- Frédéric Paulin, *Géométrie différentielle élémentaire*, version préliminaire, PDF dated 13 April 2026 (SHA-256 1a5a0a97cf5a2f0d808440192b7c9ab64d96dd0ab5cafc50281ea8fc73e0a224), read; pp. 259–263.
