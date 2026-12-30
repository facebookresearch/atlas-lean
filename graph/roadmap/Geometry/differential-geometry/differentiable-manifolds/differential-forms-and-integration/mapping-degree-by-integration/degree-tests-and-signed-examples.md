# What the signed count detects

Degree counts preimages with their orientations. It gives a lower bound on the size of each regular fibre, but it can vanish even for a surjection. Circle powers, the antipode and a branched sphere map illustrate three different ways the local signs enter the count.

Take a smooth map $f:M\to N$ of closed oriented Hausdorff second-countable manifolds of the same positive real dimension, with $N$ nonempty and connected. Write $\deg f=D(f)$ for the integral multiplier. At any regular value $y$, let $p$ count the points where the differential preserves orientation and $q$ the points where it reverses orientation. Then

$$
\deg f=p-q,\qquad \# f^{-1}(y)=p+q.
$$

## Expansion

- **Size, parity and surjectivity.** A regular value exists, so the degree is an integer. Every regular fibre has at least $\lvert\deg f\rvert$ points and has the parity of $\deg f$: subtract the signed count from the cardinality to get $2q$. A missed value is regular with no preimages, so nonzero degree forces surjectivity. The converse fails: map two counterclockwise circles to one by the identity on the first and complex conjugation on the second. Every value has two preimages, one of each sign, so this surjection has degree zero.
- **Circles traversed in either direction.** For an $s$-sheeted covering by local diffeomorphisms with every sheet orientation preserving, the degree is $s$. On the counterclockwise unit circle take $z\mapsto z^k$ for a nonzero integer $k$. In angle coordinates the derivative is $k$; each value has $\lvert k\rvert$ preimages, all with its sign, so the degree is $k$, including for negative powers. At $k=0$ the map is constant, not a covering: any value other than $1$ has empty fibre and gives degree zero.
- **The antipode.** Orient $S^n$ by putting its outward normal first. The antipode carries that normal at $x$ to the outward normal at $-x$. Thus its tangent sign in the two induced orientations is the determinant sign of $-I$ on the ambient $(n+1)$-space, not the sign obtained by identifying the two tangent hyperplanes without their normals. There is one sheet, giving degree $(-1)^{n+1}$: $+1$ on the circle and $-1$ on the two-sphere.
- **A branched map.** Give the Riemann sphere its complex orientation. A complex polynomial $P$ of degree $m\ge 1$ extends smoothly by $P(\infty)=\infty$: in reciprocal coordinates the expression is $w^m/(a_m+a_{m-1}w+\cdots+a_0w^m)$, with $a_m\ne0$. Choose a finite value $b$ outside the images of the zeros of $P'$. The polynomial $P-b$ has $m$ simple roots and the real Jacobian determinant at each is $\lvert P'(z)\rvert^2>0$. The resulting degree is $m$. For $P(z)=z^m$ with $m>1$, the fibre over zero has one *critical* point; counting it as one regular sheet would give the wrong answer. A constant polynomial instead gives a constant map of degree zero.

## Depends on

- [Measuring degree on a regular fibre](signed-fibres-over-regular-values.md)

## Proof depends on

- [The multiplier of the top-form integral](degree-as-integral-multiplier.md)
- [Degree of a map from a disjoint union](degree-of-a-disjoint-union.md) for the two-circle example.
- The angular coordinate on the circle and the outward-normal-first orientation of a sphere fix the signs. In the polynomial example use the fundamental theorem of algebra with root multiplicities, the simple-root criterion, and the real determinant of complex multiplication.

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=274), ENS, 2006–07, §6.6.1, pp. 270 and 274, Porisme 6.61(1–3, 5), the circle example and Ex. E.143(1–2) (the polynomial case of the exercise).
- F. Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=66), Paris-Saclay, 2018–19, §4.6.1, Porisme 4.61 and Ex. E.38, printed pp. 131–132 (two-up PDF p. 66).
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=201), Orsay, 2025–26, §5.5, pp. 201–202, examples (4–5) and note 114.
- Tau Ceti Project, [Differential geometry roadmap, §10.5 and checks for §§10.3–10.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2716-L2766).
