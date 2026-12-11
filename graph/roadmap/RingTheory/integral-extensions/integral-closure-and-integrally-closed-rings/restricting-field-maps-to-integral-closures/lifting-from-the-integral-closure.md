# Lifting an algebra map by clearing base denominators

Let $A$ be an integral domain, $K$ its field of fractions, and $L/K$ an algebraic field extension. Let $j:B\hookrightarrow L$ identify a commutative $A$-algebra with the elements of $L$ integral over $A$. Let $L'$ be any extension field of $K$, and let $C$ be a commutative $A$-algebra equipped with a unital ring homomorphism $v:C\to L'$. The maps from $A$ to the ambient fields through the indicated algebras agree with those through $K$.

Given an $A$-algebra map $u:B\to C$, its **lift** $\ell(u):L\to L'$ is the $K$-algebra map obtained by extending $v\circ u$ across the nonzero denominators from $A$. In fraction notation it sends

$$\frac{j(b)}{d}\longmapsto\frac{v(u(b))}{d}\qquad(b\in B,\ d\in A\setminus\{0\}),$$

with $d$ viewed through the structure map on the indicated side. The target $C$ need not itself be an integral closure; $v$ need not be injective.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 5.1 and its proof, pp. 18–19, for extending a ring map by inverting elements whose images are units; Proposition 6.7 and the proof of Corollary 6.8, p. 27, for nonzero denominators from the base domain in an algebraic extension of its fraction field.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [galLift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean#L88 "galLift").
