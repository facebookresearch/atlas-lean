# Mohr–Mascheroni theorem

For every finite point set $S\subset\mathbb R^2$ containing at least two distinct points, its [straightedge-and-compass closure](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md) and [compass-only closure](compass-only-point-constructions/compass-only-point-constructions.md) agree:

$$
C(S)=M(S).
$$

Thus every point obtainable by a finite straightedge-and-compass construction is obtainable using the compass alone. A line is represented by two distinct constructed points; the theorem does not say that a compass draws a straight line. Circles have a constructed center and pass through a constructed point. Distance transfer can itself be achieved with a collapsing compass, so preserving the opening when moving the instrument is not an additional assumption. The assertion gives a finite construction for each target, not a uniform bound on the number of compass steps over all configurations.

## Proof sketch

The constructive proof supplies compass-only simulations of the two operations involving lines: intersecting two nonparallel lines represented by pairs of points, and intersecting a line with a circle. It follows Hungerbühler's constructions: Construction 1 intersects a circle with a line that misses its center by reflecting the center in the line, Construction 2 bisects a segment and Remark 1 doubles it, Construction 3 intersects a circle with a line through its center, Construction 4 finds the foot of a perpendicular, and Construction 5 intersects two lines through the intersecting-chords relation. Induction on the original finite construction then gives the inclusion $C(S)\subseteq M(S)$, and the reverse inclusion follows from the permitted operations.

The distance-transfer compass used by Hungerbühler and the UCLA worksheet can be simulated with the collapsing compass by the compass-only construction presented as Algorithm CO by Toussaint. To transfer a positive length $|BC|$ to a marked center $A$, the case $A=B$ is immediate. Otherwise let $D,D'$ be the intersections of the circles centered at $A$ through $B$ and at $B$ through $A$. If $|AC|=|BC|$, the circle centered at $A$ through $C$ already suffices. In the remaining case the circles centered at $D$ and $D'$ through $C$ meet again at a point $E$, the reflection of $C$ in the perpendicular bisector of $AB$. That reflection exchanges $A$ and $B$, so $|AE|=|BC|$. The equality case also covers $C=D$ or $C=D'$, avoiding zero-radius circles.

For a circle tangent to the line through distinct marked points $A,B$, reflect its center $O$ in that line, using the circles centered at $A$ and $B$ through $O$. The reflected center $O'$ is twice the radius from $O$. Transfer the given radius to $O'$ as above; this new circle and the original one are tangent at the desired point, which their circle–circle intersection marks. Circle–circle tangencies are already permitted in $M(S)$.

Hungerbühler's constructions also choose auxiliary points and circles freely. In $M(S)$ each choice is a construction from marked points. Let the circle $K$ have center $O$ and marked point $W$, and put $R=|OW|$.

- In Construction 1, the reflected circle is centered at the reflection of $O$ and passes through the reflection of $W$. Each reflection uses the circles centered at the two marked points of the line, and a point of the line is its own reflection.
- In Construction 3, for the line through $O$ and a marked point $P\neq O$, the point $A$ on $K$ is $W$. If $W$ lies on the line, the targets are $W$ and its reflection in $O$, which doubling gives; if $P$ lies on $K$, they are $P$ and its reflection in $O$. If the line through $W$ and $P$ is tangent to $K$, $A$ is the reflection of $W$ in $O$ instead; that line is not tangent, because the two tangency points from $P$ are $W$ and its reflection in the line $OP$. The circle $K_1$ through $A$ and $B$ with radius larger than $R$ is centered at a marked point of the perpendicular bisector of $AB$. Start from the two intersections $Z_0,Z_1$ of the circles centered at $A$ through $B$ and at $B$ through $A$, and repeatedly double the segment from $Z_0$ (Remark 1) until the center is far enough. The chord $CD$ of $K_1$ of length $2R$ starts at $C=A$; its length is that of the marked segment from $W$ to its reflection in $O$, transferred to $A$. The point $E$ with $|P'E|=|PB|$ and the circles centered at $B$ with radii $|EC|$ and $|ED|$ are transfers too.
- In Construction 5, the large circle through $Q_1$ and $C$ is centered at a point obtained in the same way on the perpendicular bisector of $Q_1C$. Its radius minus its distance to $L$ tends to $0$, and $|Q_1N|>0$ because the lines are not parallel, so the circle centered at $L$ with radius $|Q_1N|$ eventually meets it. If that circle is tangent to it, the next center of the sequence is used, so that the line through $L$ and $D$ misses the center, as Construction 1 requires. If $Q_1$ lies on $P_1P_2$, the intersection is $Q_1$; if $L$ lies on $Q_1Q_2$, it is $L$.

Every circle used is then centered at a marked point and passes through a marked point, and every intersection used is nonempty and finite. Which intersection point to mark and how often to double depend only on the configuration, so each target has a finite derivation in $M(S)$.

## Depends on

- [Straightedge-and-compass point constructions](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md).
- [Compass-only point constructions](compass-only-point-constructions/compass-only-point-constructions.md).

## Proof depends on

None beyond the statement prerequisites.

## Sources

- Anton Petrunin, [*Euclidean plane and its relatives: a minimalist introduction*](https://arxiv.org/abs/1302.1630v25), arXiv v25, July 7, 2025, Chapter 19 §F, Theorem 19.19 and the following reduction to line–line and line–circle intersections.
- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), arXiv v2, December 25, 2017; published in *Proceedings of the American Mathematical Society* 147 (2019), 91–102, §1, for the theorem and the representation of a line by two points.
- Norbert Hungerbühler, [*A short elementary proof of the Mohr–Mascheroni theorem*](https://doi.org/10.1080/00029890.1994.11997027), *The American Mathematical Monthly* 101(8) (1994), 784–787, Constructions 1–5 and Remark 1, for the proof route.
- UCLA Math Circle, [*Mohr-Mascheroni Theorem*](https://circles.math.ucla.edu/circles/lib/data/Handout-275-319.pdf), October 16, 2011, Theorem 1 and tasks 1–9, which pose the steps of Hungerbühler's proof as exercises, with a distance-transfer compass. The worksheet states that a tangency point can be found by a sequence of basic steps, leaving the method as an exercise, and task 1 asks for the reflection in a line; the arguments above make the tangency case, the collapsing-compass convention and the auxiliary choices explicit.
- Godfried Toussaint, *A new look at Euclid's second proposition*, *The Mathematical Intelligencer* 15(3) (1993), 12–23, p. 22, “Algorithm CO”, for the compass-only transfer of a distance by reflection in the perpendicular bisector, and for its singular case of a point equidistant from the two centers.
- Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), arXiv v1, May 31, 2018, §3, for the distinction between finite constructions and a uniform step bound.
