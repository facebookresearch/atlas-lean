# When a geodesic triangle is flat

For a triangle in a geodesic CAT(0) metric space, matching three side lengths fixes a Euclidean model; it does not make the triangle flat. Flatness here means that an isometry from the **filled** model onto the convex hull in the space takes each marked vertex to its counterpart. Assume the three triangle inequalities are strict. Use global CAT(0) comparison: distances between points on the sides cannot exceed the corresponding Euclidean distances. For geodesic metric spaces, Berg and Nikolaev’s Theorem 6 characterises this condition by the quadrilateral inequality; Sato gives an alternative proof (Theorem 1.1).

At a vertex there are two angles to keep apart. The **model angle** uses the full side lengths. The **Alexandrov angle** measures how two segments leave the vertex: take the limit of the model angles for points at equal arclength tending to zero. Paulin calls this latter angle, not the full-size one, an *angle de comparaison*. Each Alexandrov angle is at most its model angle. Thus a sum of $\pi$ for the three Alexandrov angles forces agreement at every vertex; a sum of $\pi$ for the model angles is automatic.

## From one angle to the whole triangle

Write $A,B,C$ for the vertices and put bars on their models. Shortening either leg of a hinge cannot increase its model angle: CAT bounds the shortened chord by the chord cut from the old model, and at fixed positive radii the Euclidean chord increases strictly with the included angle on $[0,\pi]$. Thus every shortened model angle lies between the germ angle and the original model angle. This also explains why the equal-arclength limit exists here.

Suppose the angle at $A$ agrees with its model. Cut the triangle at a point $P$ inside $BC$. Lay out the two Euclidean comparison triangles for $ABP$ and $APC$ on opposite sides of their common length $AP$. Their angles at the copy of $P$ sum to at least $\pi$: they dominate the two germ angles through $PA$, whose sum bounds the straight angle between $PB$ and $PC$. Here we use the triangle inequality for Alexandrov angles. Subtracting from the two Euclidean angle sums shows that the two model angles at the copy of $A$ sum to **at most** $\pi$. Their sum is therefore the ordinary included angle, not a reflex angle. The chord between the copies of $B$ and $C$ has length at most $BP+PC=BC$. By the cosine law the included angle is at most the outer model angle at $A$. But it is at least the sum of the corresponding germ angles, which is at least the outer germ angle. The two bounds are equal. The chord consequently has length $BC$, so the planar copy of $P$ lies on that chord, at precisely $\bar P$ after identifying the outer models. In particular $AP=|\bar A\bar P|$ (juxtaposition denotes distance).

Now cut the base at any finite list of ordered points. The preceding distance identity gives each smaller triangle its three lengths in the original model. Its model angle at the apex bounds its germ angle above. Adding these bounds gives exactly the outer model angle; the sum of the germ angles is at least the equal outer germ angle. No subdivision can have a positive angle deficit.

Every point of the solid model other than $\bar A$ determines a unique segment from $\bar A$ to the base. Map it to the same arclength on the corresponding segment in $X$, and map $\bar A$ to $A$. Take points on two different segments, even at **unequal** positive radii. The model angle for these radii lies between the germ angle and the full model angle of those segments. Subdivision proved these bounds equal, so the cosine law gives exactly the Euclidean distance between the points. On one segment distance is arclength difference. Thus the map preserves all ambient distances. Every straight chord maps to a geodesic, which is the unique segment between its endpoints in a CAT(0) space; the image is convex. Conversely every convex set containing the vertices contains the base and every segment from $A$ to it. Their union is precisely the image, hence the convex hull; it is compact and therefore also closed.

## How one distance detects flatness

For $P_t$ at fraction $t$ from $B$ to $C$, CAT comparison and Euclidean interpolation give

$$d(A,P_t)^2\le (1-t)AB^2+tAC^2-t(1-t)BC^2.$$

If equality holds for some $0<t<1$, the models of both cut triangles are the corresponding pieces of the original model. Their angles at $\bar P_t$ sum to $\pi$. By the opposing-germ argument at $P_t$ each of these angles agrees with its actual angle. The filling just proved applies to the subtriangle $ABP_t$. In particular its angle at $B$ agrees with its model; since $BP_t$ starts along $BC$, this recovers the **outer** angle at $B$. Applying the filling result at $B$ proves flatness of the original triangle. We have not assumed that distances across the common seam of two flat pieces are Euclidean.

For the chord test take $U$ strictly inside $AB$ and $V$ strictly inside $AC$. If $UV=|\bar U\bar V|$, the model angles at $A$ for the hinges $(U,V)$ and $(B,C)$ agree. The angle for $(B,V)$ lies between them by shortening, so $BV=|\bar B\bar V|$. This is the preceding opposite-side test from $B$. Conversely a marked filling preserves every such measurement and also the angles obtained by shrinking the legs.

In a tripod with three unit arms, the two sides leaving a leaf coincide at first: all three germ angles are zero, although the model angles are $\pi/3$. At the branch, distinct arms instead make angle $\pi$. The distance from a leaf to the midpoint of the opposite side is $1$, not the model altitude $\sqrt{3}$; testing an endpoint would miss this difference. Three distinct collinear vertices have a segment for their hull; with a repeated vertex there need not even be two nonconstant germs. Neither is the strict-triangle case above. No completeness, compactness of balls or extension of geodesics is required: a Euclidean quadrant contains flat triangles yet no complete straight line, let alone a flat plane.

## Expansion

- Equality of the two angles at one vertex forces every distance from that vertex to the opposite side to match the model, and every pair of points in an ordered subdivision of the side to subtend its model angle there.
- Under that one-vertex equality, matching arclength along all segments from the vertex to the opposite side gives a marked isometry of the solid Euclidean triangle onto the ambient convex hull.
- Such a filling exists if and only if one distance from a vertex to a point strictly inside the opposite side matches the model, equivalently if and only if one chord joining the open interiors of two different sides has model length.

The angular triangle inequality controls the sum of germ angles when a third segment is inserted. Alexandrov’s lemma relates a change in the finite comparison angle at a base endpoint to the angle sum at the cut point in the two comparison triangles. The remaining steps are to isolate equality along an ordered subdivision, construct the marked isometry onto the convex hull, and derive the tests using one interior opposite-side distance or one interior chord.

## Depends on

- [CAT(0) metric spaces](is-catzero.md)
- [Distance-realising segments](../../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [The finite comparison angle](../../alexandrov-curvature-bounds/four-point-comparison/comparison-angle.md), at curvature zero.

## Proof depends on

- [Identification of the zero-curvature model angle with the Euclidean angle](../../alexandrov-curvature-bounds/euclidean-four-point-comparison/comparison-angle-zero-eq-angle.md)
- [Triangle inequality for Alexandrov angles](alexandrov-angle-triangle-inequality.md)
- [Alexandrov’s lemma for a point on a side](alexandrov-lemma-for-a-point-on-a-side.md)

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, Definition 3.58, pp. 327–329, and Exercise E.57, p. 336 (angle sum and convex hull).
- S. R. B. Poulsen, [*A gentle introduction to CAT(0) spaces*](https://arxiv.org/pdf/2406.09883v1), v1 of the Aarhus University project report, Proposition 2.1.7 (printed p. 11, PDF p. 12) and Lemma 3.4.5 (printed pp. 20–21, PDF pp. 21–22): the angular triangle inequality and the one-vertex filling argument.
- S. Alexander, V. Kapovitch and A. Petrunin, [*Alexandrov geometry: foundations*](https://arxiv.org/pdf/1903.08539v6), v6, Exercise 9.20, pp. 117–118, and semisolution, p. 277: tests on the boundary map and a remark on its extension, specialised here to curvature zero.
- T. Sato, [*An alternative proof of Berg and Nikolaev’s characterization of CAT(0)-spaces via quadrilateral inequality*](https://www.math.kyoto-u.ac.jp/preprint/2008/08sato.pdf), Theorem 1.1 and §2, preprint pp. 1–3 (the geodesic-space characterisation).
