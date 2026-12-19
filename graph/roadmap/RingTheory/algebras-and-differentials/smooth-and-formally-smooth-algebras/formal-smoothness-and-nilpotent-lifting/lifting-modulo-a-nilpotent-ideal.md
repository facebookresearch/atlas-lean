# Lifting an algebra map through a nilpotent ideal

Suppose $A$ is a formally smooth commutative algebra over a commutative ring $R$ with identity. Let $B$ be a commutative unital $R$-algebra and $I$ an ideal of $B$ such that $I^n=0$ for some positive integer $n$. Given an $R$-algebra map $g:A\to B/I$, there exists an $R$-algebra map $h:A\to B$ satisfying $q\circ h=g$, where $q:B\to B/I$ is reduction. A single exponent must annihilate the ideal; no finite-presentation hypothesis on $A$ is needed.

## Sources

- Alex Scheffelin, [*Formal Smoothness*](https://sites.math.washington.edu/~jarod/courses/math581J-fall21/formal-smoothness.pdf), 10 November 2021, §1.1, Remark 1.1.2, p. 1, for successive lifting through powers of a nilpotent ideal; the zero ideal in the source gives ordinary formal smoothness.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.138.1, Tag 00TI](https://stacks.math.columbia.edu/tag/00TI), for the initial square-zero case.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.FormallySmooth.exists_lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L123 "Algebra.FormallySmooth.exists_lift").
