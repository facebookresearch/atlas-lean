# First cohomology as crossed homomorphisms modulo principal ones

Let $R$ be a commutative ring, $G$ a group, and $A$ an $R$-module on which $G$ acts by $R$-linear automorphisms. Inside the module of functions $G\to A$, let $Z^1(G,A)$ consist of the crossed homomorphisms: those $d$ satisfying

$$
d(gh)=d(g)+g\cdot d(h)\qquad(g,h\in G).
$$

Let $B^1(G,A)$ consist of the principal crossed homomorphisms, the functions $g\mapsto g\cdot a-a$ for a single $a\in A$. There is an $R$-linear isomorphism

$$
H^1(G,A)\cong Z^1(G,A)/B^1(G,A).
$$

## Remarks

For an abelian group $A$ with a $G$-action by automorphisms, Milne gives the quotient description as an isomorphism of abelian groups (*Class Field Theory*, II §1, Example 1.18(a), p. 65).

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter II, §1, Example 1.18(a), p. 65 (abelian-group coefficients).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [groupCohomology.H1Iso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupCohomology/LowDegree.lean#L961 "groupCohomology.H1Iso") (the isomorphism over a commutative coefficient ring).
