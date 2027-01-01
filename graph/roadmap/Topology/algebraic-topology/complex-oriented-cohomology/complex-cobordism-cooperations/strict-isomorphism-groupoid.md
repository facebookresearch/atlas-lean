# The groupoid of formal group laws and strict isomorphisms

Let $L$ be the Lazard ring, $U$ its universal one-dimensional commutative
formal group law, and $W=L[B_1,B_2,\ldots]$. For every commutative ring
$R$ with unit, ring maps $W\to R$ correspond naturally and bijectively
to triples $(F,f,G)$ of two one-dimensional commutative formal group
laws over $R$ and a strict isomorphism $f:F\to G$.

For a map $h:W\to R$, the law $F$ comes from $U$ by $h|_L$, and

$$
f(T)=T+\sum_{i\geq 1}h(B_i)T^{i+1},\qquad
G(X,Y)=f\big(F(f^{-1}(X),f^{-1}(Y))\big).
$$

Here $f^{-1}$ is the inverse under substitution. The source law and
the coefficients of the strict series can be chosen independently.

The groupoid of these laws and arrows gives $(L,W)$ its Hopf algebroid
structure. The left unit is the inclusion of $L$, and the right unit
classifies the target law. The counit represents the identity series
$T$, so it sends every $B_i$ to zero. Conjugation represents inversion.
For the coproduct $W\to W\otimes_L W$, use the right unit in the first
factor and the left unit in the second. A composable pair with series
$f_1$ in the first factor and $f_2$ in the second gives the series
$f_2(f_1(T))$.

In the homological grading the coefficient of $X^iY^j$ in $U$ has degree
$2(i+j-1)$ and $|B_i|=2i$. For a graded-commutative test ring $R$, use
degree-preserving maps and the groupoid of graded laws and strict
isomorphisms: the laws and series are homogeneous of degree $-2$ when
$X,Y,T$ all have degree $-2$.

## Depends on

- [Lazard ring](../lazard-ring.md)
- [Commutativity of a formal group law](../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)
- [Strict isomorphisms of formal group laws](../formal-group-isomorphisms.md)
- [Groupoid](../../../../CategoryTheory/examples-of-categories/groupoids-and-connected-categories/groupoid.md)

## Proof depends on

- [Base change preserves commutativity of the universal law](../universal-formal-group-laws/comm-map-universal.md)
- [Base change of the universal law along a classifying map](../universal-formal-group-laws/map-classify.md)
- [Uniqueness of a map from the Lazard ring on coefficients](../universal-formal-group-laws/hom-ext.md)
- [Substituting the inverse into a strict isomorphism](../formal-group-law-height-and-strict-isomorphisms/subst-symm.md)
- [Substituting a strict isomorphism into its inverse](../formal-group-law-height-and-strict-isomorphisms/symm-subst.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., revision of 29 April 2026, Definition A1.1.1 (pp. 303–304), Theorem A2.1.8 and the grading following it (pp. 343–344), Definition A2.1.14, Proposition A2.1.15 and Theorem A2.1.16 with its proof (pp. 346–347).
- Jacob Lurie, [*Formal Groups*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture11.pdf), Harvard Math 252x, Lecture 11 (27 April 2010), p. 1, Claim 1 and the action on laws, for the target formula.
