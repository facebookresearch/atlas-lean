# A dual Hesse form in the symbolic cube but not the ordinary square

Work in $S=\mathbb C[x,y,z]$, and fix a primitive cube root of unity $\varepsilon$. Let $Z\subset\mathbb P^2(\mathbb C)$ consist of the three coordinate points $[1:0:0]$, $[0:1:0]$, $[0:0:1]$ and the nine points

$$
[1:\varepsilon^a:\varepsilon^b],\qquad a,b\in\{0,1,2\}.
$$

These are the twelve points of the dual Hesse configuration in §2 of Dumnicki, Szemberg and Tutaj-Gasińska, with the nine noncoordinate points written in the chart $x=1$. For $P\in Z$ let $\mathfrak p_P$ denote its homogeneous point ideal. The radical homogeneous ideal $I=\bigcap_{P\in Z}\mathfrak p_P$ has the generators of Lemma 2.1:

$$
I=\bigl(z(x^3-y^3),\ x(y^3-z^3),\ y(z^3-x^3)\bigr).
$$

Its third symbolic power is $I^{(3)}=\bigcap_{P\in Z}\mathfrak p_P^3$. In contrast, $I^2$ is the ordinary product ideal $I\cdot I$. Theorem 2.2 gives the following witness:

$$
F=(x^3-y^3)(y^3-z^3)(z^3-x^3)\ \in\ I^{(3)}\setminus I^2.
$$

## Depends on

- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/proj-space.md) and [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/vanishing-set.md), for homogeneous coordinates and vanishing of forms at the specified points.
- For the reduced points in §§1–2 (v3, pp. 1–2), [Point Ideal](../../../../AlgebraicGeometry/not-yet-classified/nagata-curve-degree-bound/point-ideal.md) defines $\mathfrak p_P$ and [Has Multiplicity At Least](../../../../AlgebraicGeometry/not-yet-classified/nagata-curve-degree-bound/has-multiplicity-at-least.md) identifies vanishing to order at least three at $P$ with membership in $\mathfrak p_P^3$.

## Proof depends on

- The nine defining lines and their incidences with the twelve points, as listed in §2 (v3, p. 2), for membership in the symbolic power.
- The three quartic generators in Lemma 2.1 (v3, pp. 2–3) and the coefficient comparison after restriction to the coordinate lines in the proof of Theorem 2.2 (p. 4), for nonmembership in the ordinary square.

## Expansion

Formalize the witness in Theorem 2.2 for this point ideal, using the symbolic and ordinary powers in the displayed order.

## Sources

- Marcin Dumnicki, Tomasz Szemberg and Halszka Tutaj-Gasińska, [*Counterexamples to the $I^{(3)}\subset I^2$ containment*](https://doi.org/10.1016/j.jalgebra.2013.06.039), *Journal of Algebra* **393** (2013), 24–29. Locators for [arXiv:1301.7440v3](https://arxiv.org/pdf/1301.7440v3): symbolic powers, p. 1; Huneke's Question 1.2 and the dual Hesse configuration, p. 2; Lemma 2.1, pp. 2–3; Theorem 2.2 and proof, p. 4.
