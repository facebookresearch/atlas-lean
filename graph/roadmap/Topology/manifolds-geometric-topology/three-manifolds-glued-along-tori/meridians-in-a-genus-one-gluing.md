# Meridians in a genus-one gluing

A meridian bounds a disk on its own side of a solid-torus gluing. On the other side, how many times does that same curve go around the core? This winding determines the integral homology of the closed three-manifold. It even determines its fundamental group, but it does not determine the manifold.

## Two maps out of the seam

Take two copies $V_i=D^2\times S^1$ of the **closed** solid torus and identify each point of $\partial V_1$ with its image under a homeomorphism $f:\partial V_1\to\partial V_2$. The result $M$ has no boundary. Mark each torus by the meridian $\mu_i=\partial D^2\times\{1\}$ and the longitude $\lambda_i=\{1\}\times S^1$, oriented by increasing angles. Use columns, from side 1 to side 2: $f_*\mu_1=p\mu_2+q\lambda_2$ and $f_*\lambda_1=r\mu_2+s\lambda_2$. Thus $ps-qr=\pm1$. Orientations chosen in advance on the pieces extend precisely when $f$ reverses their induced boundary orientations. This means determinant $-1$ in two boundary-positive bases, not necessarily in the two written bases: reversing one piece orientation changes the former test relative to the latter. With no prescribed orientations we can always orient the union.

Extend each piece a little way across the seam in a collar. The resulting open sets retract to the respective pieces; their intersection retracts to the **whole** boundary torus. Project each solid torus to its core. In coordinates $(a,b)$ on the first boundary, the inclusion into the first piece induces $(a,b)\mapsto b$; the inclusion into the second, via $f$, induces $(a,b)\mapsto qa+sb$. With core generators $x,y$, the integral Mayer–Vietoris map (first inclusion minus the second in the direct sum) therefore has matrix $\left(\begin{smallmatrix}0&1\\-q&-s\end{smallmatrix}\right)$. Its columns impose $qy=0$ and $x=sy$. The open-cover sequence applies because chains lying in one open set or the other compute singular homology by subdivision; addition of those chains has kernel the differences $(c,-c)$ of chains in their intersection.

On components the map sends $1$ to $(1,-1)$, so there is no extra degree-one class. Each piece retracts to a circle, so $H_2(M)$ is the kernel of the displayed matrix: $b=0$ and $qa=0$. In degree three the connecting map is an isomorphism onto the fundamental-class group of the seam, $H_2(T^2)$. Thus $H_0(M)=H_3(M)=\mathbb Z$, $H_1(M)\cong\mathbb Z/q\mathbb Z$, $H_2(M)\cong\ker(\times q:\mathbb Z\to\mathbb Z)$, and higher groups vanish. The absolute algebraic intersection of $f_*\mu_1$ with $\mu_2$ is $|q|$: it is the determinant of the two slopes in absolute value, not a distinguished letter in every slope convention.

Base the loops at a seam point and use core generators transported there. Van Kampen identifies the two images of **each** boundary generator: $1=y^q$ and $x=y^s$. Eliminating $x$ leaves one generator with relation $y^q=1$. This group is cyclic before abelianization. In particular its commutator subgroup is trivial: abelianizing the presentation gives exactly the relations found independently on $H_1$. Deleting a torus knot would change this argument: the overlap then retracts to an annulus with one generator, not a torus with two.

## Which gluing does a weighted quotient give?

For $q=0$ both middle groups are infinite cyclic. The identity gluing doubles each meridian disk to a sphere, giving $S^1\times S^2$. For $q=\pm1$ both middle groups vanish. The factor swap gives $S^3$: on the unit sphere in $\mathbb C^2$ the regions $|z|\geq|w|$ and $|w|\geq|z|$ have disk coordinates $w$ and $z$ respectively, and their circle coordinates are the phases of $z$ and $w$. On their common boundary the disk phase on either side is the circle coordinate on the other. For $|q|>1$ only $H_1$ survives in the middle degrees, cyclic of order $|q|$.

To see that order in a lens space **without guessing the gluing from its group**, let $n\geq2$, let $r$ now denote a weight prime to $n$, and put $\zeta=e^{2\pi i/n}$. Act on $S^3$ by $(z,w)\mapsto(\zeta z,\zeta^r w)$. A nonzero coordinate has trivial stabilizer, since both weights are units modulo $n$. Hence the simply connected sphere is a covering with cyclic deck group of order $n$. The two regions above also descend to solid tori. On the $z$-large region put $u=z/|z|$; then $(wu^{-r},u^n)$ are disk and circle coordinates downstairs. Indeed the possible roots of the second coordinate give exactly one orbit upstairs. On the $w$-large region use $v=w/|w|$ and $(zv^{-k},v^n)$, where $rk\equiv1\pmod n$.

In turns of the $z,w$ phases the quotient seam has lattice $\Lambda=\mathbb Z^2+\mathbb Z(1/n,r/n)$. Write $e_1,e_2$ for the coordinate unit vectors. In the **target**, the $z$-large torus, disk phase and core phase give the basis $(e_2,(1/n,r/n))$. In the **source**, the $w$-large torus, they give $(e_1,(k/n,1/n))$. For instance, going once around the target circle holds $wu^{-r}$ fixed and advances the phase of $u$ by $1/n$. The seam identification is the identity on $\mathbb R^2/\Lambda$, yet in these two bases its columns are $(-r,n)$ and $((1-rk)/n,k)$. Their determinant is $-1$; the source meridian winds $n$ times around the target core. This recovers $H_1=\mathbb Z/n\mathbb Z$, in agreement with the covering, for **every** allowed weight. The order-five quotients with weights $(1,1)$ and $(1,2)$ have the same groups; Hatcher's Example 2.43 distinguishes their homotopy types. The groups do not classify lens spaces.

## Expansion

- Identify the two core inclusion maps from a collared genus-one seam in meridian–longitude coordinates.
- Compute the integral groups in every degree from the intersection of the two meridians, including intersection zero.
- Present the fundamental group by the two core relations and eliminate one generator before abelianization.
- Identify meridian and longitude bases for each half of the weighted cyclic sphere quotient and recover its gluing matrix.
- Identify the identity double and factor swap as spaces and distinguish what their homology and the finite lens examples detect.

For linear gluings of determinant $+1$ in the bases $(\mu_i,\lambda_i)$, positive winding gives an [explicit universal cover](universal-cover-of-a-linear-genus-one-gluing.md), and nonzero winding determines the [number of connected covers](counting-connected-covers-of-a-linear-genus-one-gluing.md). Separate supporting pages are still needed for the seam-to-core maps, the integral Mayer–Vietoris calculation, the van Kampen presentation, and the weighted-quotient comparison.

## Depends on

- [Closed topological 3-manifold](../linearity-of-3-manifold-groups/closed3-manifold.md)
- [Model space of the two-torus](../fragmentation-norms-on-surface-diffeomorphism-gr/torus-model.md)
- [Integral singular homology](../aspherical-homology-4-spheres/int-homology.md)

## Proof depends on

- [The fundamental group of the circle is infinite cyclic](../../algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)
- [Abelianization of a group](../../../GroupTheory/commutators-and-engel-conditions/abelianization.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=143), ENS 2009–10, E.66, pp. 143, 146 (the gluing and group calculations are indicated, not worked); E.79, pp. 176, 185–186 (weighted quotient). Printed and PDF pages agree.
- Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=371), Orsay 2025–26, 2023 midterm I, p. 371; solutions to (1)–(7), pp. 401–403, especially the two core homomorphisms. Printed and PDF pages agree.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153), §2.2, Example 2.43, pp. 144–146 (PDF 153–155), cellular boundaries of the cyclic quotient; pp. 149–150 (PDF 158–159), the singular open-cover sequence. His [*Notes on Basic 3-Manifold Topology*](https://pi.math.cornell.edu/~hatcher/3M/3M.pdf#page=32), §2.1, pp. 31–32 (PDF 32–33), compare meridian slope with quotient weights.
- Tau Ceti, [sphere splitting](https://github.com/TauCetiProject/TauCeti/blob/510426f4bb9bc65a174b97310d795389b2ff62c4/TauCeti/LowDimTopology/Heegaard/Clifford.lean#L74-L128) and [lens splitting](https://github.com/TauCetiProject/TauCeti/blob/510426f4bb9bc65a174b97310d795389b2ff62c4/TauCeti/LowDimTopology/Heegaard/LensSpace/Splitting.lean#L117-L176), for the two norm regions. The integral [Heegaard quotient](https://github.com/TauCetiProject/TauCeti/blob/510426f4bb9bc65a174b97310d795389b2ff62c4/TauCeti/LowDimTopology/Heegaard/FirstHomology.lean#L82-L137) divides surface homology in degree one by the sum of the two inclusion kernels: here those are precisely the meridian lines. The [unknot filling](https://github.com/TauCetiProject/TauCeti/blob/510426f4bb9bc65a174b97310d795389b2ff62c4/TauCeti/LowDimTopology/DehnSurgery/LensSpace.lean#L148-L179) uses the framing of the removed knot, whose meridian survives in its exterior; the [comparison homeomorphism](https://github.com/TauCetiProject/TauCeti/blob/510426f4bb9bc65a174b97310d795389b2ff62c4/TauCeti/LowDimTopology/DehnSurgery/LensSpace.lean#L262-L281) assumes the boundary gluing isotopic to a matrix map. See the [genus-one tests in the Geometric Topology roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L7586-L7595).
