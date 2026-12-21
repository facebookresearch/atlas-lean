# Poncelet's porism for two circles

Let $C$ and $D$ be circles in the Euclidean plane with $D$ inside $C$: the radius of $D$ is positive and $|O_C O_D| + r_D < r_C$. From every point of $C$ there are exactly two lines tangent to $D$, and each meets $C$ in a second point. Call a sequence $Y_0, Y_1, \dots, Y_n$ of points of $C$ a *Poncelet path* if for each $i < n$ the points $Y_i \ne Y_{i+1}$ span a line tangent to $D$, and for each $0 < i < n$ the lines $Y_{i-1} Y_i$ and $Y_i Y_{i+1}$ are the two different tangents from $Y_i$. Let $n \ge 3$. If there is a Poncelet path with $Y_n = Y_0$ whose lines $Y_{n-1} Y_n$ and $Y_0 Y_1$ are the two different tangents from $Y_0$, then every Poncelet path $Y'_0, \dots, Y'_n$ of length $n$ also satisfies $Y'_n = Y'_0$, with $Y'_{n-1} Y'_n$ and $Y'_0 Y'_1$ the two tangents from $Y'_0$.

The length counts steps, not necessarily the least period.

In words: if one closed $n$-gon is inscribed in $C$ and circumscribed about $D$, then such an $n$-gon closes from every starting point of $C$. For $n = 3$ the condition is [Euler's relation](../triangle-geometry/triangle-circles/euler-oi.md) $|O_C O_D|^2 = r_C^2 - 2 r_C r_D$, and for $n = 4$ it is [Fuss's relation](../../polygon-geometry/polygons/tangential-and-bicentric-quadrilaterals/fuss-theorem.md).

## Depends on

None.

## Proof depends on

- [The two tangent choices on a Poncelet circle](poncelet-map-on-concentric-levels.md): identify the two tangent choices as mutually inverse maps.
- [A rotation coordinate for Poncelet chords](rotation-coordinate-for-poncelet-chords.md): use the same rotation coordinate at every starting point.
- [Successive rotations add their angles](../angles/euclidean-affine-spaces/oriented-angles/plane-rotations/composition.md): add the signed angle once per step.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §1, pp. 1–2, Figure 1 and the closing statement on p. 2, with the proof in §4, pp. 11–12.
- S. Tabachnikov, [*Geometry and Billiards*](https://doi.org/10.1090/stml/030), Student Mathematical Library 30, American Mathematical Society, 2005, §4.1, Theorem 4.7 and its proof, Exercise 4.8 (not read; unverified).
- W. E. Byerly, [*The In- and-Circumscribed Quadrilateral*](https://doi.org/10.2307/1967103), *Annals of Mathematics* 10 (1909), pp. 123–128 (not read; unverified).
- Wikipedia, [*Poncelet's closure theorem*](https://en.wikipedia.org/wiki/Poncelet%27s_closure_theorem), sections “Statement” and “Proof sketch” (not read; unverified).
- Wikipedia, [*Bicentric quadrilateral*](https://en.wikipedia.org/wiki/Bicentric_quadrilateral), section “Fuss's theorem” (not read; unverified).
