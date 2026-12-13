# Recovering a roll from its initial position

Throughout, the two embedded surfaces are smooth and without boundary. Prescribing both tracks is a different problem from drawing just one. For two given tracks there is exactly one way to carry the initial ambient alignment along them without rotating inside the tangent or normal spaces. This motion may still slide. When just one track is drawn, the requirement of no sliding instead helps determine the missing track.

## Expansion

- Fix smooth paths $x:I\to M$ and $y:I\to S$ on two smooth surfaces embedded in the same $\mathbb R^n$. At $a\in I$ fix $A_0\in O(n)$ taking the source tangent plane onto the target tangent plane. Split $v\in\mathbb R^n$ at time $t$ into its source tangent and normal components. On each component apply $U_y(t,a)A_0U_x(a,t)$ using that component's parallel transport, then add the results. This gives the unique orthogonal contact motion with $A(a)=A_0$ and neither tangent twist nor normal wobble.
- For these prescribed paths the reconstructed motion rolls without slip exactly when $U_y(a,t)\dot y(t)=A_0 U_x(a,t)\dot x(t)$ for every $t$, using only the tangent transports here. Thus the velocity vectors must match in the initial planes, not just in norm.
- Restricting a no-slip, no-twist ambient motion to the tangent planes gives a family of isometries that both matches velocities and intertwines tangent transport (a development). Conversely, for these embedded paths, any such family lifts to a motion satisfying all three tests: extend its initial tangent map by any isometry of the initial normal spaces and use the two transport formulas. Uniqueness of the lift is relative to this full initial extension.
- If the target is an affine plane, a tangent field on the source is parallel exactly when its image under a no-twist motion is a constant vector in that plane. This test uses no assumption on sliding.
- Suppose instead that only the target path $y:\mathbb R\to S$, the time $a$, the source point $p\in M$ and $A_0\in O(n)$ carrying $T_pM$ onto $T_{y(a)}S$ are prescribed. Near $a$ there is a roll satisfying all three tests with $x(a)=p$ and $A(a)=A_0$; any two such rolls agree on the overlap of their intervals containing $a$. If $M$ is complete for its induced metric the roll exists for all real times. Here the missing path comes from the development theorem; normal transport lifts that development to ambient space.

## Depends on

- [Velocity matching at contact](contact-velocities.md)
- [Intertwining transport in the two orthogonal spaces](rotation-tests.md)

The two-track construction uses the existence, uniqueness and isometry of both tangent and normal parallel transport (Robbin–Salamon, §3.1). These are inputs to the reconstruction, not consequences of prescribing the two paths. For one track, Theorem 3.38 supplies the missing path and its tangent development, including continuation on a complete source; the normal extension then fixes the ambient motion.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §3.3.3, Remarks 3.32–3.33 and (3.19), p. 158; §3.3.4, Definition 3.35 and Lemma 3.36, p. 159; Theorem 3.38 and Corollary 3.41, pp. 160–161 (the base path here is on the target surface).
