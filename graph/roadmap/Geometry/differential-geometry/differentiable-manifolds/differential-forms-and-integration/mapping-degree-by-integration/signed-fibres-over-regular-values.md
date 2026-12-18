# Measuring degree on a regular fibre

A bump form supported near one regular value measures the whole degree. The point of shrinking its support is to account for *every* inverse sheet, not just the ones provided locally by the inverse function theorem.

Let $f:M\to N$ be smooth between closed oriented Hausdorff second-countable real manifolds of the same dimension $n\ge 1$, with $N$ nonempty and connected. Fix **any** regular value $y$: at every $x$ above $y$, the differential $df_x$ is surjective, hence invertible. Give $x$ the sign $\epsilon_x=+1$ if this isomorphism preserves orientation and $-1$ if it reverses it. Then for every smooth real top form $\omega$,

$$
\int_M f^*\omega = \left(\sum_{x\in f^{-1}(y)}\epsilon_x\right)\int_N\omega .
$$

## Expansion

- **Find the whole stack of sheets.** The fibre is closed in compact $M$, and it is discrete by local inversion, hence finite. Around its points choose pairwise disjoint open sets $U_i$ on which $f$ is a diffeomorphism onto an open neighbourhood of $y$. The compact set $M\setminus\bigcup_i U_i$ has closed image missing $y$. Take a coordinate ball $V$ about $y$ inside all the image neighbourhoods and disjoint from that closed image. Now $f^{-1}(V)$ consists exactly of the sheets $U_i\cap f^{-1}(V)$, each mapped diffeomorphically onto $V$. For an empty fibre choose $V$ disjoint from the compact image of $M$.
- **Integrate on each sheet.** Choose a smooth top form $\eta$ of integral one supported compactly inside $V$. On a sheet the Jacobian in positive coordinates has constant sign, since it never vanishes and the sheet is connected. Pullback uses the determinant; substitution in the coordinate integral uses its absolute value. The sheet therefore contributes $\epsilon_x$ to the integral of $f^*\eta$, and the complement of the sheets contributes zero.
- **Pass to arbitrary forms.** On the connected target, $\omega-(\int_N\omega)\eta$ has integral zero and is therefore exact. Its pullback is exact and integrates to zero by Stokes. This gives the displayed formula, including for forms of integral zero. Testing with $\eta$ identifies the sum with the integral multiplier $D(f)$. Thus even regular values in different components of the regular-value set give the same sum; a missed value gives the empty sum, zero.
- **Get a value when none was specified.** Equal-dimensional Sard gives dense regular values already for $C^1$ maps. On a compact coordinate cube, uniform continuity of the derivative bounds the first-order remainder on subcubes of side $r$ by $o(r)$, uniformly as $r$ tends to zero. For a subcube meeting the critical set, expand at a critical point: the image lies within $o(r)$ of an affine hyperplane and has diameter $O(r)$. Its outer volume is $o(r^n)$; summing over $O(r^{-n})$ subcubes gives zero in the limit. Countably many chart patches suffice, so critical values are null in target coordinates. A nonempty open ball cannot consist of critical values. This supplies existence and hence integrality of $D(f)$ for the smooth map above; it is not a hypothesis in the calculation at a specified regular value.
- Prove that there exists a smooth real top form $\eta$ on $N$ with compact support contained in $V$, with $F$, $V$ and $V_x$ as in [Finite regular fibre with disjoint diffeomorphic sheets](finite-regular-fibre-sheets.md), and integral equal to $1$ (stated without proof in Paulin, 2026, proof of Thm. 6.58, p. 272).
- Prove that the support of $f^*\eta$ is contained in $f^{-1}(V)$ (stated without proof in Paulin, 2026, proof of Thm. 6.58, p. 272).
- Prove that for each $x\in F$, the integral of $(f|_{V_x})^*\eta$ over $V_x$ equals $\epsilon_x$ times the integral of $\eta$ over $V$ (Paulin, 2026, proof of Thm. 6.58, pp. 272–273).
- Prove that on a connected closed oriented manifold, a top form with integral zero is exact (Sadun, 2016, arXiv:1604.07862v1, ch. 6 §2, Thm. 2.1, pp. 52–54).
- Prove that the regular values of a $C^1$ map between manifolds of the same dimension $n\ge1$ form a dense set (Paulin, 2026, §6.6.1, Prop. 6.59 and Lem. 6.60, p. 273).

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
- L. Sadun, *Notes on Differential Forms*, arXiv:1604.07862v1 (2016), read in the arXiv PDF <https://arxiv.org/pdf/1604.07862v1> (SHA-256 6f4affbc4bcadbc696af9d9a3a22060d8250e49f4ad7db01e947acd8dfeb55ad): ch. 6 §2, Thm. 2.1 and its proof, pp. 52–54.
- Tau Ceti Project, [Differential geometry roadmap, §§10.1–10.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2681-L2749); [degree formula for proper maps and compactly supported forms](https://github.com/TauCetiProject/TauCeti/blob/451e4f3361f10fa454e7fe85b0ad62bdf0066c86/TauCeti/Geometry/Manifold/Degree/Global.lean#L94-L154). For closed manifolds the properness and compact-support conditions are automatic.
- Frédéric Paulin, *Géométrie différentielle élémentaire*, version préliminaire, PDF dated 13 April 2026 (SHA-256 1a5a0a97cf5a2f0d808440192b7c9ab64d96dd0ab5cafc50281ea8fc73e0a224), read; pp. 272–273.
