# Proper pullback and gluing by zero

Compact support gives two ways to move a form: pull it back when inverse images of compact sets are compact, or extend it to a larger open set by making it zero outside the smaller one. The second operation, not restriction, assembles compactly supported forms from an open cover. Here manifolds are smooth, Hausdorff and second countable, without boundary; forms have real coefficients.

## Expansion

- **The compact subcomplex.** Write $\Omega_c^q(M)$ for the smooth $q$-forms whose support (the closure of their nonzero set) is compact. Since $d$ vanishes wherever a form vanishes on a neighbourhood, it preserves this subcomplex. Its cohomology $H_c^q(M)$ divides the closed compactly supported forms by $d\Omega_c^{q-1}(M)$, not by all ordinary exact forms. On a compact manifold these two complexes agree.
- **Proper pullback.** A smooth proper $f:M\to N$ gives $f^*:H_c^q(N)\to H_c^q(M)$ by the usual cochain pullback: $\operatorname{supp}(f^*\omega)\subseteq f^{-1}(\operatorname{supp}\omega)$. The right side is compact. Equality need not hold: the constant map $S^1\to\mathbb R$ at zero pulls back a bump one-form nonzero at zero to the zero form.
- **Proper homotopy.** For a smooth homotopy $F:M\times[0,1]\to N$ proper on the entire cylinder, write $F^*\omega=a_t+dt\wedge b_t$ with horizontal coefficients. Then $K\omega=\int_0^1 b_t\,dt$ satisfies $dK+Kd=F_1^*-F_0^*$, by differentiating $a_t$ in time. Its support lies in the compact projection to $M$ of $F^{-1}(\operatorname{supp}\omega)$, so the endpoint maps agree on $H_c^q$. Properness of the endpoints alone does not give that bound.
- **Open extension.** For open $A\subset B$, the extension $e_{A,B}:\Omega_c^q(A)\to\Omega_c^q(B)$ by zero is smooth and commutes with $d$: the original support is compact and hence closed even in $B$. In contrast, restricting a bump function on the line which is nonzero at zero to $(0,1)$ need not give compact support there.
- **Compact Mayer–Vietoris.** For $M=U\cup V$ with $U,V$ open and $O=U\cap V$, the sequence from $\Omega_c^*(O)$ through $\Omega_c^*(U)\oplus\Omega_c^*(V)$ to $\Omega_c^*(M)$ is short exact, with maps $i(c)=(e_{O,U}c,-e_{O,V}c)$ and $j(u,v)=e_{U,M}u+e_{V,M}v$. Cancellation in $\ker j$ confines the common support to a compact subset of $O$; a subordinate partition of unity splits a global form into two compact pieces. For closed $\beta=j(u,v)$ the connecting map sends $[\beta]$ to $[i^{-1}(du,dv)]\in H_c^{q+1}(O)$, where $q=\deg\beta$.
- Define $\Omega_c^q(M)$ as the smooth $q$-forms on $M$ with compact support (Paulin, 2026, §6.4, p. 260).
- Prove that $d$ preserves $\Omega_c(M)$ (stated without proof in Paulin, 2026, §6.4, p. 260).
- Define $H_c^q(M)$ as the closed compactly supported $q$-forms modulo $d\Omega_c^{q-1}(M)$ (Paulin, 2026, §6.4, p. 260).
- Prove that $\Omega_c(M)=\Omega(M)$ when $M$ is compact (stated without proof in Paulin, 2026, §6.4, p. 260).
- Prove that $H_c^*(M)=H^*(M)$ when $M$ is compact (stated without proof in Paulin, 2026, §6.4, p. 260).
- Prove that $f^*$ induces $f^*:H_c^*(N)\to H_c^*(M)$ by $[\alpha]\mapsto[f^*\alpha]$ for smooth proper $f:M\to N$ (stated without proof in Paulin, 2026, §6.4, p. 261, whose support argument states an equality that fails; the inclusion it needs is the source asked for below).
- Prove that extension by zero commutes with $d$ (stated without proof in Paulin, 2026, §6.4, p. 263).

A good expansion also finds a source for $\operatorname{supp}(f^*\omega)\subseteq f^{-1}(\operatorname{supp}\omega)$ for smooth proper $f$: Paulin (2026, §6.4, p. 261) states equality, which fails for a constant map.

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
- Frédéric Paulin, *Géométrie différentielle élémentaire*, version préliminaire, PDF dated 13 April 2026 (SHA-256 1a5a0a97cf5a2f0d808440192b7c9ab64d96dd0ab5cafc50281ea8fc73e0a224), read; pp. 259–263.
