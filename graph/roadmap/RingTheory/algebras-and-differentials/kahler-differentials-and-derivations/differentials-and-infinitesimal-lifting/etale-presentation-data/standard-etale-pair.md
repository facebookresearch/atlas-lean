# Polynomial data for a standard étale presentation

Let $R$ be a commutative ring with identity. A **standard étale pair** over $R$ consists of polynomials $f,g\in R[X]$, with $f$ monic, satisfying the following condition: there exist $u,v\in R[X]$ and an integer $n\ge 0$ such that

$$
f'(X)u(X)+f(X)v(X)=g(X)^n.
$$

Here $f'$ is the formal derivative. The condition requires existence of the identity, not a distinguished choice of $u,v,n$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.144.1, Tag 00UB](https://stacks.math.columbia.edu/tag/00UB), for the formulation requiring the image of the derivative to be a unit after imposing $f=0$ and inverting $g$. The pinned structure expresses that condition by a polynomial identity.
- J. S. Milne, [*Lectures on Étale Cohomology*](https://www.jmilne.org/math/CourseNotes/LEC.pdf), v2.21 (22 March 2013), Chapter I, §2, p. 22, paragraph on standard étale morphisms, for the localized quotient formulation with a monic defining polynomial.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePair](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L47 "StandardEtalePair").
