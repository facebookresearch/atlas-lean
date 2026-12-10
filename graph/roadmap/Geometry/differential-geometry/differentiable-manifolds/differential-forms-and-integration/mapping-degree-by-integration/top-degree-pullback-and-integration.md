# The multiplier of the top-form integral

One number determines the integral of every pulled-back top form. It is the target, not the source, that must be connected for this description by a single number.

Let $f:M\to N$ be smooth between closed oriented real manifolds of dimension $n\ge 1$; take manifolds to be Hausdorff and second countable, and $N$ nonempty and connected. There is a unique real number $D(f)$, the **degree**, such that for every smooth real $n$-form $\omega$ on $N$,

$$
\int_M f^*\omega = D(f)\int_N\omega .
$$

**Why the multiplier exists.** Write $I_X$ for integration on ordinary top de Rham cohomology. Top forms are closed, and Stokes makes $I_X$ well defined on a closed oriented manifold. Pullback commutes with the exterior derivative, so $I_M\circ f^*$ is a linear functional on the top cohomology of **the target**. The top-degree integration theorem identifies that space with the real line by $I_N$. Thus the functional is a scalar multiple of $I_N$, even when the top cohomology of $M$ is not a line.

## Expansion

- **Normalisation.** In any positively oriented target chart, multiply the coordinate volume form by a nonnegative, nonzero smooth bump supported compactly inside the chart. Extend by zero and divide by its positive integral. For the resulting form $\eta$ of integral one, $D(f)=\int_M f^*\eta$. Any two such choices differ by an exact form; the defining identity needs no division by the integral of the form being tested.
- **Components and signs.** The components of $M$ are open and compactness makes their number finite. Integration sums their contributions: $D(f)=\sum_i D(f|_{M_i})$, with empty sum zero. Reversing one component negates only its summand; reversing the orientation of all of $M$, or of $N$ alone, negates the total. For a disconnected target use one coefficient $d_j$ for each component $N_j$, obtained from $f^{-1}(N_j)\to N_j$. The integral becomes $\sum_j d_j\int_{N_j}\omega$. Inclusion of the first circle in two disjoint oriented circles gives coefficients $(1,0)$, so no single multiplier works in general.
- **Homotopy.** For a smooth homotopy $H:[0,1]\times M\to N$, orient the cylinder with the interval first. Its two ends have opposite boundary orientations. Since $d(H^*\omega)=0$, Stokes equates the two endpoint integrals and hence the degrees. No extra properness condition is needed on this compact cylinder. In the noncompact proper-map formula one tests compactly supported forms and uses a proper homotopy, not merely proper endpoints: on the real line $(t,x)\mapsto(1-2t)x$ joins the identity to reflection but the inverse image of zero is not compact.
- **Composition.** The identity of $N$ has degree one. If $g:N\to P$ is smooth with $P$ also closed, oriented, nonempty, connected and of dimension $n$, apply the integral identity first to $g^*\omega$ and then to $\omega$. This gives $D(g\circ f)=D(f)D(g)$ in the order prescribed by $(g\circ f)^*=f^*g^*$.

## Depends on

- [Closed manifold, not required to be connected](../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Differential of a smooth map at a point, acting on derivations](../../tangent-spaces-and-point-derivations/differential-smooth-map.md), used to pull an alternating form back on each tangent space.

## Proof depends on

- [Existence of smooth partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md) for oriented chart integration. The other inputs are Stokes on a compact oriented manifold with smooth boundary, naturality of the exterior derivative, and the isomorphism given by top-degree integration on a connected closed oriented manifold.

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=268), ENS, 2006–07, Porisme 6.54, p. 268, and §6.6.1, pp. 269–272 (the integration square, components, orientations, homotopy and composition).
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=52), 2016, ch. 6 §2, Thm. 2.1, pp. 52–54 (the top class).
- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=136), revised 2017, §10.2, Thm. 10.10, p. 130 (the cylinder argument).
- For the noncompact comparison: Tau Ceti Project, [integral formula for a proper smooth map and a compactly supported top form](https://github.com/TauCetiProject/TauCeti/blob/451e4f3361f10fa454e7fe85b0ad62bdf0066c86/TauCeti/Geometry/Manifold/Degree/Global.lean#L94-L154).
- Tau Ceti Project, [Differential geometry roadmap, §§10.3–10.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2716-L2766).
