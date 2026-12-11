# The kernel after quotienting by the square of a kernel

Let $R$ be a commutative ring with identity, $A,B$ commutative $R$-algebras, and $f:A\to B$ an $R$-algebra homomorphism. Put $I=\ker(f)$ and write $q:A\to A/I^2$ for the projection. For the induced homomorphism $\bar f:A/I^2\to B$, given by $\bar f(q(a))=f(a)$, its kernel as an ideal in $A/I^2$ is $q(I)$. This does not require $f$ to be onto $B$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(1.6), pp. 3–4, for factoring a ring map through a quotient by an ideal it annihilates.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [conormal module for a quotient map](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41004-L41023), the case in which $f$ is the quotient by $I$; the pinned kernel formula allows arbitrary algebra homomorphisms.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AlgHom.ker_kerSquareLift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L181 "AlgHom.ker_kerSquareLift").
