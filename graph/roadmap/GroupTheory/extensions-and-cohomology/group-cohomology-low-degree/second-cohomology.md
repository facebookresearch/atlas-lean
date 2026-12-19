# Second cohomology as a quotient of two-cocycles

Let $G$ be a group acting by linear automorphisms on a module $A$ over a commutative ring $R$. Let $Z^2(G,A)$ be the module of functions $c:G\times G\to A$ satisfying

$$
c(g,h)+c(gh,j)=g\cdot c(h,j)+c(g,hj)\qquad(g,h,j\in G).
$$

Let $B^2(G,A)$ consist of the functions $\delta b$ obtained from arbitrary maps $b:G\to A$ by

$$
(\delta b)(g,h)=g\cdot b(h)-b(gh)+b(g).
$$

Then $H^2(G,A)$ is isomorphic as an $R$-module to $Z^2(G,A)/B^2(G,A)$.

## Remarks

For an abelian group $A$ with a $G$-action by automorphisms, Milne identifies degree-two cohomology with the quotient of cocycles by coboundaries as abelian groups (*Class Field Theory*, II §1, Proposition 1.17, pp. 64–65).

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter II, §1, inhomogeneous differential and Proposition 1.17, pp. 64–65, in degree two (abelian-group coefficients).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [groupCohomology.H2Iso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupCohomology/LowDegree.lean#L1030 "groupCohomology.H2Iso") (the isomorphism over a commutative coefficient ring).
