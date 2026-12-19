# Local Kummer lifts in the Cassels–Tate construction

Let $A$ be an abelian variety over a number field $K$, let $m\ge 1$ be an integer and let $a\in\text{Ш}(K,A)[m]$. Fix a class $b\in H^1(K,A[m])$ mapping to $a$ under the inclusion of $A[m]$ into $A$. For a place $v$ of $K$ write $b_v$ for its localization and $\delta_{v,n}:A(K_v)\to H^1(K_v,A[n])$ for the Kummer map for multiplication by $n$.

For each $v$ there exists a lift $b_{v,1}\in\operatorname{im}(\delta_{v,m^2})$ of $b_v$ under

$$
H^1(K_v,A[m^2])\xrightarrow{[m]_*}H^1(K_v,A[m]).
$$

The arrow is induced by multiplication by $m$ on torsion points.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for the abelian variety
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md), for $\text{Ш}(K,A)$ and localization
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for the multiplication isogenies

## Proof depends on

- [The long exact sequence of continuous cohomology](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/long-exact-sequence-for-continuous-cohomology.md), for local Kummer exactness at $m$ and $m^2$ on discrete geometric points
- [Naturality of the connecting homomorphism](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/naturality-of-the-connecting-homomorphism.md), for comparison of the two local connecting maps under multiplication by $m$ on torsion and the identity on the target abelian variety

## Expansion

- Give the two local Kummer sequences and compare their connecting maps under multiplication by $m$ on the torsion coefficients.
- Use local triviality of $a$ to choose a point representing $b_v$ under $\delta_{v,m}$ and track the same point at level $m^2$, including the archimedean places.

## Sources

- J. S. Milne, [*Arithmetic Duality Theorems*](https://www.jmilne.org/math/Books/ADTnot.pdf#page=87), 2nd ed. (2006), Chapter I, proof of Proposition 6.9, pp. 78–79, case $r=1$, especially the first diagram on p. 79 and the local lift immediately below it.
