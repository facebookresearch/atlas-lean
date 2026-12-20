# A chosen standard étale presentation of an algebra

Let $S$ be a commutative unital algebra over a commutative ring $R$ with identity. A **standard étale presentation** of $S$ over $R$ specifies a standard étale pair $(f,g)$ and an element $x\in S$. It requires $f(x)=0$, requires $g(x)$ to be a unit, and requires the evaluation map

$$
R[X][Y]/(f(X),Yg(X)-1)\longrightarrow S,\qquad X\longmapsto x,\quad Y\longmapsto g(x)^{-1},
$$

to be bijective. Thus the element $x$ is part of the presentation, not just an element whose existence is asserted.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.144.1, Tag 00UB](https://stacks.math.columbia.edu/tag/00UB), for the standard étale ring map given by a localized polynomial quotient.
- J. S. Milne, [*Lectures on Étale Cohomology*](https://www.jmilne.org/math/CourseNotes/LEC.pdf), v2.21 (22 March 2013), Chapter I, §2, p. 22, paragraph on standard étale morphisms, for an isomorphism with the localized monic model. The pinned presentation records a pair and the chosen image of its root coordinate.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePresentation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L260 "StandardEtalePresentation").
