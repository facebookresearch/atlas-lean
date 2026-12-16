# Measuring degree on a regular fibre

A bump form supported near one regular value measures the whole degree. The point of shrinking its support is to account for *every* inverse sheet, not just the ones provided locally by the inverse function theorem.

Let $f:M\to N$ be smooth between closed oriented Hausdorff second-countable real manifolds of the same dimension $n\ge 1$, with $N$ nonempty and connected. Fix **any** regular value $y$: at every $x$ above $y$, the differential $df_x$ is surjective, hence invertible. Give $x$ the sign $\epsilon_x=+1$ if this isomorphism preserves orientation and $-1$ if it reverses it. Then for every smooth real top form $\omega$,

$$
\int_M f^*\omega = \left(\sum_{x\in f^{-1}(y)}\epsilon_x\right)\int_N\omega .
$$

## Expansion

- Prove that there exists a smooth real top form $\eta$ on $N$ with compact support contained in $V$ and integral equal to $1$ (used without proof in Paulin, 2006–07, proof of Thm. 6.58, p. 272).
- Prove that the support of $f^*\eta$ is contained in $f^{-1}(V)$ (used without proof in Paulin, 2006–07, proof of Thm. 6.58, p. 272).
- Prove that for each $x\in F$, the integral of $(f|_{V_x})^*\eta$ over $V_x$ equals $\epsilon_x$ times the integral of $\eta$ over $V$ (Paulin, 2006–07, proof of Thm. 6.58, pp. 272–273).
- Prove that on a connected closed oriented manifold, a top form with integral zero is exact (Sadun, 2016, ch. 6 §2, Thm. 2.1, pp. 52–54).
- Prove that the regular values of a $C^1$ map between manifolds of the same dimension $n\ge1$ form a dense set (Paulin, 2006–07, §6.6.1, Prop. 6.59 and Lem. 6.60, p. 273).

## Depends on

- [The multiplier of the top-form integral](top-degree-pullback-and-integration.md)
- [Differential of a smooth map at a point, acting on derivations](../../tangent-spaces-and-point-derivations/differential-smooth-map.md); for finite-dimensional real manifolds these derivations describe the tangent spaces used here.

## Proof depends on

- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md), applied in source and target coordinates.
- [Sard's theorem on open subsets of finite-dimensional spaces](../../differential-topology/sard-s-theorem/sard-euclidean-open.md) gives existence of a regular value in the smooth case by applying it in charts. The signed count at a specified regular value needs no Sard theorem; Paulin’s equal-dimensional existence argument needs only one continuous derivative.
- The signed substitution rule in oriented coordinates, the characterisation of exact top forms by zero integral on the target, and boundaryless Stokes on the source.
- [Finite regular fibre with disjoint diffeomorphic sheets](finite-regular-fibre-sheets.md)
- [Stokes’ theorem for a smooth manifold with boundary](../stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=272), ENS, 2006–07, Lem. 6.36, p. 249; Porisme 6.54, p. 268; §6.6.1, Thm. 6.58, pp. 272–273, and Prop. 6.59 with Lem. 6.60, p. 273.
- F. Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=65), Paris-Saclay, 2018–19, §4.6.1, Thm. 4.58 and Prop. 4.59, printed pp. 130–131 (two-up PDF pp. 65–66). For the compact-complement step see also [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=198), Orsay, 2025–26, §5.5, Lem. 5.13, p. 198.
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=56), 2016, ch. 6 §4, Thm. 4.1, p. 56 (from a local bump to all forms).
- Tau Ceti Project, [Differential geometry roadmap, §§10.1–10.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2681-L2749); [degree formula for proper maps and compactly supported forms](https://github.com/TauCetiProject/TauCeti/blob/451e4f3361f10fa454e7fe85b0ad62bdf0066c86/TauCeti/Geometry/Manifold/Degree/Global.lean#L94-L154). For closed manifolds the properness and compact-support conditions are automatic.
