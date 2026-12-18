# Hilbert’s tenth problem transfers through reduction modulo an ideal

Let $R_1\subseteq R_2\subseteq R_3$ be commutative rings with the same identity. Suppose $R_1$ and $R_2$ have computable presentations (elements have natural-number codes with decidable validity and equality and computable ring operations) and the inclusion $R_1\subseteq R_2$ is computable on those codes. Let $I$ be an ideal of $R_3$ generated in $R_3$ by finitely many elements of $R_2$. Assume $R_1\cap I=\{0\}$ and that $R_1+I=\{a+b:a\in R_1,\ b\in I\}$ is Diophantine over $R_3$ with coefficients in $R_2$.

If there is an algorithm deciding whether a finite system of polynomial equations with coefficients in $R_2$ has a simultaneous solution in $R_3$, then there is an algorithm deciding whether a finite system with coefficients in $R_1$ has a simultaneous solution in $R_1$. In both decision problems the number of variables is an arbitrary positive integer.

## Depends on

- [Diophantine sets with coefficients in a subring](diophantine-sets-with-coefficients.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Hilbert's tenth problem over a computably presented ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-tenth-decidable-over.md)

## Proof depends on

None.

## Sources

- Laurent Moret-Bailly and Alexandra Shlapentokh, "Diophantine undecidability of holomorphy rings of function fields of characteristic 0", Ann. Inst. Fourier (Grenoble) 59 (2009), 2103–2118, doi:10.5802/aif.2484, arXiv:0805.3458v2, Definition 2.4 and Proposition 2.7.
