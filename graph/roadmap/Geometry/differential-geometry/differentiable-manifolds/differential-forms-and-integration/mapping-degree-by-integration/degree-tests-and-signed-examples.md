# What the signed count detects

Degree counts preimages with their orientations. It gives a lower bound on the size of each regular fibre, but it can vanish even for a surjection. Circle powers, the antipode and a branched sphere map illustrate three different ways the local signs enter the count.

Take a smooth map $f:M\to N$ of closed oriented Hausdorff second-countable manifolds of the same positive real dimension, with $N$ nonempty and connected. Write $\deg f=D(f)$ for the integral multiplier. At any regular value $y$, let $p$ count the points where the differential preserves orientation and $q$ the points where it reverses orientation. Then

$$
\deg f=p-q,\qquad \# f^{-1}(y)=p+q.
$$

## Expansion

- **Size and cancellation.** Derive the lower bound $\# f^{-1}(y)\ge |\deg f|$ for a regular value from $|p-q|\le p+q$. For the converse to the surjectivity test, check the map from two counterclockwise circles to one that is the identity on the first component and complex conjugation on the second. Each fibre has one point of each sign, and the two component contributions cancel.
- **Coverings and circle powers.** Establish that an $s$-sheeted covering by orientation-preserving local diffeomorphisms has degree $s$. On the counterclockwise unit circle, compute the angular derivative $k$ of $z\mapsto z^k$ and count the $|k|$ preimages of each value for $k\ne 0$. Each preimage contributes the sign of $k$, so the degree is $k$, including for negative powers. For $k=0$, the map is constant, not a covering, and any value other than $1$ has empty fibre and gives degree zero.
- **The antipode.** Use the outward normal first to orient $S^n$. The antipode carries the outward normal at $x$ to the outward normal at $-x$, so the local sign is the ambient determinant sign of $-I$ on $\mathbb R^{n+1}$, not the sign obtained by identifying the bare tangent hyperplanes. Its single sheet gives degree $(-1)^{n+1}$, hence $+1$ on $S^1$ and $-1$ on $S^2$.
- **Polynomial maps of the Riemann sphere.** With the complex orientation, check that a polynomial $P(z)=\sum_{j=0}^{m}a_jz^j$ with $m\ge 1$ and $a_m\ne0$ extends smoothly by $P(\infty)=\infty$, using the reciprocal-coordinate expression $w^m/(a_m+a_{m-1}w+\cdots+a_0w^m)$. Choose a finite $b$ outside the images of the zeros of $P'$. Use the fundamental theorem of algebra with multiplicities and the simple-root criterion to count $m$ roots of $P-b$, each with positive real Jacobian determinant $|P'(z)|^2$, giving degree $m$. For $P(z)=z^m$ with $m>1$, distinguish the single critical preimage of zero from a regular sheet. Treat a constant polynomial separately as a constant map of degree zero.

## Depends on

- [Measuring degree on a regular fibre](signed-fibres-over-regular-values.md)

## Proof depends on

- [The multiplier of the top-form integral](degree-as-integral-multiplier.md)
- [Degree of a map from a disjoint union](degree-of-a-disjoint-union.md) for the two-circle example.
- The angular coordinate on the circle and the outward-normal-first orientation of a sphere fix the signs. In the polynomial example use the fundamental theorem of algebra with root multiplicities, the simple-root criterion, and the real determinant of complex multiplication.
- [Regular values are dense in equal dimensions](regular-values-are-dense.md)
- [Mapping degree is an integer](mapping-degree-is-integral.md)
- [A regular fibre has the parity of the degree](regular-fibre-degree-parity.md)
- [Nonzero degree forces surjectivity](nonzero-degree-forces-surjectivity.md)

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=274), ENS, 2006–07, §6.6.1, pp. 270 and 274, Porisme 6.61(1–3, 5), the circle example and Ex. E.143(1–2) (the polynomial case of the exercise).
- F. Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=66), Paris-Saclay, 2018–19, §4.6.1, Porisme 4.61 and Ex. E.38, printed pp. 131–132 (two-up PDF p. 66).
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=201), Orsay, 2025–26, §5.5, pp. 201–202, examples (4–5) and note 114.
- Tau Ceti Project, [Differential geometry roadmap, §10.5 and checks for §§10.3–10.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2716-L2766).
