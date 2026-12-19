# Detecting and prescribing real cohomology classes by their periods

Can one specify a closed form up to an exact form just by giving its integrals? Yes, provided the numbers constitute a linear functional on **ordinary homology**. Let $M$ be a finite-dimensional Hausdorff, second-countable smooth real manifold without boundary. In degree $k\ge0$, with ordinary smooth real forms and finite singular chains, the period map is an isomorphism

$$H^k_{\rm dR}(M)\longrightarrow \operatorname{Hom}_{\mathbb R}(H_k(M;\mathbb R),\mathbb R).$$

To evaluate it, choose a smooth cycle in the given homology class. Smooth here means that each simplex extends across the closed standard simplex in its affine span; the simplex, not an extension, is the generator. If two smooth cycles are homologous through continuous chains, their difference also bounds a **smooth** chain. These assertions use smooth approximation, not Stokes. Local extensions of one simplex give the same notion here: embed the boundaryless target as a closed submanifold of Euclidean space, combine the extensions there by a partition of unity, then retract from a tubular neighbourhood after shrinking the source neighbourhood. All the local extensions already agree on the simplex. Once a smooth filling is in hand, Stokes says that the integral of a closed form over its boundary is zero. One never pulls back a differential form along a merely continuous representative.

Write $i$ for inclusion of smooth simplicial chains in continuous ones and $I$ for integration over smooth simplices. Stokes gives $I(d\eta)=\delta I(\eta)$, with the alternating ordered-face boundary and $(\delta u)(c)=u(\partial c)$. This gives a map on cohomology, but not its inverse. Smooth approximation makes restriction $H(i^*)$ invertible. The additive de Rham theorem makes $H(I)$ invertible: integration agrees with evaluation at a point on convex chart balls, and the two Mayer–Vietoris connecting maps agree by subdivision and Stokes. The passage from charts to a general manifold uses an exhaustion, not a single finite good cover. The period functional is ordinary cochain evaluation after $H(i^*)^{-1}H(I)$.

## Expansion

- Represent every ordinary cycle class by a smooth cycle, over $\mathbb Z$ or $\mathbb R$, and lift any homology between smooth cycles to a smooth filling of their difference. Use a smoothing chain map fixing smooth simplices: compatible approximations on faces and the prism homotopy give both conclusions. Evaluate a closed form by summing the simplex integrals with their chain coefficients; at degree zero this is weighted point evaluation.
- Identify $H^k(\operatorname{Hom}_{\mathbb R}(C_\bullet,\mathbb R))$ with the full algebraic dual of $H_k(C_\bullet)$ for any real chain complex. A functional on cycles modulo boundaries extends from the cycle space to $C_k$, giving a cocycle. A cocycle zero on cycles factors through $\partial:C_k\to B_{k-1}$; extend that factor to $C_{k-1}$ to exhibit a coboundary. No finite-dimensionality or identification with a bidual is needed.
- Deduce that two closed forms have the same periods on every smooth integral $k$-cycle exactly when their difference is exact. Integral cycle classes span after extending scalars to $\mathbb R$ (tensoring integral chains with $\mathbb R$ is exact). If $m[z]=0$ in integral homology for $m>0$, a smooth filling of $mz$ gives $m\int_z\omega=0$ for every closed $\omega$: real periods cannot detect integral torsion.
- Realise every real-linear functional on $H_k(M;\mathbb R)$ as the periods of a closed form, unique modulo exact forms, by inverting the two comparisons and the evaluation isomorphism. For smooth $F:M\to P$, the period of $F^*\omega$ on $z$ equals that of $\omega$ on $F_*z$, by composition on smooth representatives.
- On $T^2=\mathbb R^2/\mathbb Z^2$ let $q$ be the quotient. The translation-invariant forms $dx,dy$ descend, though the coordinate functions do not. For $0\le t\le1$ the positive loops $t\mapsto q(t,0)$ and $t\mapsto q(0,t)$ give rows $(1,0)$ and $(0,1)$ of their period matrix. Each closed one-form has a constant representative $a\,dx+b\,dy$; its two periods recover $a,b$ in precisely that order.
- Write $A=(0,0), B=(1,0), C=(1,1), D=(0,1)$ and $[U,V,W]$ for the affine simplex in that vertex order. Use the signed chain $z=q_*([A,B,C]-[A,D,C])$. Its diagonal has opposite coefficients; the remaining edges are $[B,C]+[A,B]-[D,C]-[A,D]$. After $q$ the two increasing vertical edges coincide as maps, as do the two increasing horizontal edges. Thus $\partial z=0$ as a chain. The two ordered affine maps have determinants $+1,-1$; their integrals of $dx\wedge dy$ are $+1/2,-1/2$. With the chain coefficients the period is $1/2-(-1/2)=1$, the integral on the positively oriented parameter square.
- Every two-form on the torus is closed and has a unique constant representative $c\,dx\wedge dy$ in its class. Evaluation on $z$ reads off $c$; in particular both $[z]$ and the area class are nonzero. Agreement with the one square is a calculation on these parametrisations, not an identification of two homology theories.
- Use [A period from the difference of local primitives](period-from-local-primitives.md) for the sign in the two-open-set Mayer–Vietoris comparison (Berkich, §5, Proposition 5.7(b), pp. 11–12). The passage from local comparisons to the whole manifold by exhaustion is a separate step (Berkich, §5, Theorem 5.8, step 4, pp. 13–14).

## Depends on

- [Integration on parametrised cubes](integration-on-parametrised-cubes.md)
- [Singular cohomology with coefficients](../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)
- [Smooth singular chains](../smooth-manifold-singular-models/smooth-singular-chains.md)
- [Their dual cochains](../smooth-manifold-singular-models/smooth-singular-cochains.md)
- [The real de Rham complex](../real-de-rham-singular-models/real-de-rham-complex.md)
- [The smooth two-torus](../../../../../Topology/manifolds-geometric-topology/fragmentation-norms-on-surface-diffeomorphism-gr/torus-model.md)

## Proof depends on

- [Integration on a smooth simplex](../smooth-manifold-singular-models/integrate-smooth-simplex.md)
- [The prescribed cochain map](../real-de-rham-singular-models/singular-integration-source.md)
- [Constructing this integration map](../../differential-topology/manifold-chern-comparisons/native-smooth-singular-integration.md)
- [The integration comparison](../../differential-topology/manifold-chern-comparisons/native-smooth-singular-integration-quasi.md)
- [Restriction to smooth cochains](../smooth-manifold-singular-models/continuous-to-smooth-cochains.md)
- [The smooth approximation comparison](../../differential-topology/manifold-chern-comparisons/native-continuous-smooth-cochains-quasi.md)
- [Partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Smooth retraction near a closed embedded manifold](../../differential-topology/tubular-smooth-retraction.md)
- [A period from the difference of local primitives](period-from-local-primitives.md)

## Sources

- Danny Calegari, [*Introduction to Differential Geometry*](https://math.uchicago.edu/~dannyc/courses/riem_geo_2019/differential_geometry.pdf#page=25), 26 May 2022, §§3.1–3.3, pp. 25–26, Thm. 3.3.1 (ordered simplex Stokes). Alejandro Ginory, [*De Rham’s Theorem*](https://sites.math.rutgers.edu/~ag930/Some%20Math/deRhamThm.pdf#page=6), §4, Def. 4.1 and Thm. 4.4, pp. 6–9 (smooth approximation on chains).
- Chad Berkich, [*Homology, Cohomology, and the de Rham Theorem*](https://math.uchicago.edu/~may/REU2021/REUPapers/Berkich.pdf#page=10), 2021, §5, Def. 5.5, Props. 5.6–5.7 and Thm. 5.8, pp. 10–14 (the global comparison for the period map).
- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=165), ENS 2009–10, §7.1, pp. 164–166, for evaluation; Prop. 7.3 there assumes finite-dimensional chain groups. Compare Allen Hatcher, [*Algebraic Topology*, §3.1](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=11), Thm. 3.2, p. 195, for integral free chains and the universal coefficient sequence.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=242), ENS 2006–07, §6.2, Lemma 6.29 and Prop. 6.30, pp. 242–244; [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=51), 2018–19, §4.2, Lemma 4.29 and Prop. 4.30, printed pp. 101–102 (PDF sheet 51). Both compute the constant representatives by Fourier coefficients; the loop and triangle integrals above are direct pullbacks.
- Tau Ceti Project, [*Differential geometry*, layer 8, §§8.1–8.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#layer-8-the-de-rham-theorem), for the distinction between smoothing, integration and comparison.
