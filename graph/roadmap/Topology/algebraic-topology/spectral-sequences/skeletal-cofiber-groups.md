# Generalized homology and cohomology of a skeletal cofiber

Let $X$ be a finite CW complex, $X^s$ its $s$-skeleton, and $I_s$ the set of its
$s$-cells. Put $X^{-1}=\varnothing$ and write $Y_+$ for $Y$ with a disjoint
basepoint. For $s\geq 0$ use the pointed cofiber

$$
Q_s=X^s_+/X^{s-1}_+.
$$

Use characteristic maps to label the sphere summands of $Q_s$ by $I_s$,
with $S^s$ viewed as the $s$-fold reduced suspension of $S^0$. In degree zero
$Q_0$ is the set of vertices with an extra basepoint, one pointed $S^0$ per vertex.

Let $T$ be a spectrum, with reduced theories $\widetilde T_*$ and
$\widetilde T^*$. Use $T_t(\mathrm{pt})=\widetilde T_t(S^0)$ and
$T^t(\mathrm{pt})=\widetilde T^t(S^0)$ for the unreduced coefficients.
For every $t\in\mathbb Z$ the following maps are isomorphisms:

$$
\bigoplus_{e\in I_s} T_t(\mathrm{pt})
  \longrightarrow \widetilde T_{s+t}(Q_s),
\qquad
\widetilde T^{s+t}(Q_s)
  \longrightarrow \prod_{e\in I_s} T^t(\mathrm{pt}).
$$

On the homology summand for $e$, suspend $s$ times and apply the map induced
by the sphere inclusion. The cohomology coordinate for $e$ is restriction to
that sphere followed by $s$ inverse suspensions. If $I_s$ is empty, $Q_s$ is
a point and both groups vanish.

## Depends on

- [CW complexes](../homotopy-theory/cw-complex.md)
- [Quotient by a based subcomplex](../../not-yet-classified/based-cwcomplex/quotient.md)
- [Wedges of based CW complexes](../../not-yet-classified/based-cwcomplex/wedge.md)
- [Reduced suspension](../../not-yet-classified/based-cwcomplex/suspension.md)
- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology.md)
- [Cohomology represented by a spectrum](../stable-homotopy-theory/spectrum-cohomology.md)

## Proof depends on

- [The quotient of consecutive skeleta](../homology-cohomology/singular-homology/cw-skeleta-quotient-wedge-of-spheres.md): the characteristic maps give the sphere inclusions in positive dimensions for nonempty $X$.
- [Suspension in generalized homology](../../not-yet-classified/suspension/reduced-suspension-nat-iso-2.md)
- [Reduced generalized cohomology theories](../stable-homotopy-theory/generalized-cohomology.md): the suspension and wedge axioms specify the cohomology coordinates.

## Expansion

Isolate the finite wedge isomorphism for reduced homology represented by a
spectrum and the comparison of reduced and unreduced suspension on pointed
spheres.

## Sources

- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, author's online edition, §1.3, pp. 4–5, (1.3.2), and Appendix A, Proposition A.2.3 and A.3.4–A.3.6, for suspension, the represented theories and the wedge convention.
- Haynes Miller, [*Lectures on Algebraic Topology II*](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch2/), MIT 18.906, Spring 2020, §15, p. 47, for relative CW skeleta, here with the extra basepoint as the initial subcomplex. The two coordinate formulas with this basepoint convention are derived here.
