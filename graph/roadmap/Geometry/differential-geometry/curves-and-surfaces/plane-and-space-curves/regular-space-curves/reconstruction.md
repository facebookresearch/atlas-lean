# Recovering shape from bending and twist

Prescribe a positive curvature $k(s)$ and a signed torsion $q(s)$ on an arclength interval. With smooth data there is a unit-speed space curve with these invariants. Fixing a point and a positively oriented initial Frenet frame fixes the curve; otherwise the ambiguity is an orientation-preserving isometry of space. Paulin’s finite-regularity version gives a $C^m$ curve when $m\ge3$, $k$ is $C^{m-2}$ and $q$ is $C^{m-3}$.

In the plane, signed curvature need not be positive. For $m\ge2$, prescribing a $C^{m-2}$ signed curvature determines an arclength-parametrised $C^m$ curve up to a rotation and a translation.

For the frame $F$ with columns $T,N,B$, let $A$ be the skew matrix in $F'=FA$ determined by the Frenet equations. A positive orthonormal initial frame specifies a unique frame solution on the whole interval. Paulin also treats the case in which all matrices $A(s)$ commute with one another: it is exactly the constant-ratio case $q/k=\mathrm{constant}$, and then $F(s)=F(s_0)\exp(\int_{s_0}^s A(u)\,du)$. Under an ambient Euclidean isometry with linear part $Q$, curvature is unchanged and signed torsion acquires the factor $\det Q$. Reversing the arclength parameter leaves both scalars unchanged.

## Expansion

Distinguish the planar and spatial initial data and the associated uniqueness statements. The frame equation and its commuting-coefficient case have different hypotheses.

## Depends on

- [The signed frame equations](frame.md)
- [Integration of a prescribed unit tangent](prescribed-tangent.md)

## Proof depends on

- [Existence and uniqueness for a continuous homogeneous linear system](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Commuting coefficients in a state-transition matrix](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/state-transition-matrix-of-a-time-varying-system-is-not-the-exponential-of-the-integral.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §5F, Th. 5.14 and proof, pp. 51–53 (smooth prescribed data and initial frames); §§6A–B, Th. 6.2, pp. 54–56 (the plane construction with signed data).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.1.1, Prop. 8.1, p. 301 (signed planar data), and §8.1.2, pp. 303–307, especially Prop. 8.3, Lemma 8.4 and the remark following its proof (regularity, proper motions and commuting systems). With $B'=-qN$ here, the input for Paulin's torsion in equation (35) is $-q$.
