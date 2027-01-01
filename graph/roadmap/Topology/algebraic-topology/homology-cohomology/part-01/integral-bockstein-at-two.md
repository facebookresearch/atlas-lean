# Exactness for the integral Bockstein at two

For a space $X$, write $r$ for reduction of integral singular cohomology modulo
two and $\mathbb F_2=\mathbb Z/2\mathbb Z$. Let $\beta_q$ be the connecting map
for $0\to\mathbb Z\xrightarrow{\times 2}\mathbb Z\to\mathbb F_2\to0$.
For every integer $q\ge0$ the following sequence is exact at the three interior
groups:

$$
H^q(X;\mathbb Z)\xrightarrow{\times 2} H^q(X;\mathbb Z)
\xrightarrow{r} H^q(X;\mathbb F_2)\xrightarrow{\beta_q}
H^{q+1}(X;\mathbb Z)\xrightarrow{\times 2} H^{q+1}(X;\mathbb Z).
$$

In particular, the kernel of $\beta_2$ consists of the degree-two classes that
lift to integral cohomology. The image of $\beta_1$ is the subgroup of
$H^2(X;\mathbb Z)$ killed by two.

## Depends on

- [Singular cohomology with coefficients](../singular-cohomology-coefficients.md)

## Proof depends on

- [Exactness of singular cochains at two](exactness-of-singular-cochains-at-two.md)
- [Computing the integral Bockstein at two on cocycles](integral-bockstein-on-cocycles.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md): use the cochain shape with $i=q$ and $j=q+1$.

## Expansion

Check the coefficient sequence and the degree-two application against the
sources. With the cocycle formula for $\beta_q$ fixed, distinguish the
kernel of reduction, the obstruction to lifting a mod-two class, and the
image of the connecting map in integral cohomology.

## Sources

- Arun Debray, [*Characteristic Classes*](https://adebray.github.io/lecture_notes/u17_characteristic_classes.pdf), UT Austin summer minicourse notes, 2020 PDF, §3.1, Example 3.2, p. 10, integral coefficient sequence.
- Daniel S. Freed and Edward Witten, [*Anomalies in String Theory with D-Branes*](https://arxiv.org/pdf/hep-th/9907189v2), Asian Journal of Mathematics 3 (1999), arXiv:hep-th/9907189v2, §1, (1.5)–(1.6), pp. 5–6, for degree two.
