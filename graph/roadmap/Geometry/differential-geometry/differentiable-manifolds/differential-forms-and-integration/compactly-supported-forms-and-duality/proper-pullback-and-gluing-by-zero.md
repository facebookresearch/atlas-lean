# Proper pullback and gluing by zero

Compact support gives two ways to move a form: pull it back when inverse images of compact sets are compact, or extend it to a larger open set by making it zero outside the smaller one. The second operation, not restriction, assembles compactly supported forms from an open cover. Here manifolds are smooth, Hausdorff and second countable, without boundary; forms have real coefficients.

## Expansion

- Define $\Omega_c^q(M)$ as the smooth $q$-forms on $M$ with compact support (Paulin, 2006–07, §6.4, p. 259).
- Prove that $d$ preserves $\Omega_c(M)$ (stated without proof in Paulin, 2006–07, §6.4, p. 259).
- Define $H_c^q(M)$ as the closed compactly supported $q$-forms modulo $d\Omega_c^{q-1}(M)$ (Paulin, 2006–07, §6.4, p. 259).
- Prove that $\Omega_c(M)=\Omega(M)$ when $M$ is compact (stated without proof in Paulin, 2006–07, §6.4, p. 259).
- Prove that $H_c^*(M)=H^*(M)$ when $M$ is compact (stated without proof in Paulin, 2006–07, §6.4, p. 259).
- Prove that $\operatorname{supp}(f^*\omega)\subseteq f^{-1}(\operatorname{supp}\omega)$ for smooth proper $f:M\to N$ (Paulin, 2006–07, §6.4, p. 260).
- Prove that $f^*(\Omega_c(N))\subset\Omega_c(M)$ for smooth proper $f:M\to N$ (Paulin, 2006–07, §6.4, p. 260).
- Prove that $f^*$ induces $f^*:H_c^*(N)\to H_c^*(M)$ by $[\alpha]\mapsto[f^*\alpha]$ for smooth proper $f:M\to N$ (Paulin, 2006–07, §6.4, p. 260).
- Prove that the restriction to an open subset of a compactly supported form need not have compact support (stated without proof in Paulin, 2006–07, §6.4, p. 262).
- Prove that extension by zero gives $\Omega_c(A)\to\Omega_c(B)$ for open $A\subset B$ (stated without proof in Paulin, 2006–07, §6.4, p. 262).
- Prove that extension by zero commutes with $d$ (stated without proof in Paulin, 2006–07, §6.4, p. 262).

## Depends on

- [Smooth forms on the whole manifold](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md)
- [Exterior differentiation of global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md)
- [The exterior derivative laws, including square-zero](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-theory.md)

## Proof depends on

- [Smooth partitions of unity subordinate to open covers](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Proper homotopy invariance of compactly supported cohomology](proper-homotopy-invariance-compact-cohomology.md)
- [Compactly supported Mayer–Vietoris sequence](compactly-supported-mayer-vietoris.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §6.4, pp. 259–263, especially Th. 6.43, Prop. 6.44 and Th. 6.46. The inclusion above suffices in place of the support equality printed on p. 261; the signs here put addition on the map to $M$.
- Frédéric Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf), Paris-Saclay, 2018–19, §4.4, pp. 117–121.
- Tau Ceti Project, [differential geometry roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md), §§6.4 and 7.3 (scope).
