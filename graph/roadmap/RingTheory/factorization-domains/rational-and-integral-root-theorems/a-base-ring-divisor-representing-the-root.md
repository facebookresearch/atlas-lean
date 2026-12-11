# A monic root is represented by a divisor of the constant coefficient

Let $A$ be a unique factorization domain, $\iota:A\to K$ its inclusion in a fraction field, and $p\in A[X]$ a monic polynomial. For each $x\in K$ at which $p$ vanishes, there is an element $c\in A$ satisfying both

$$x=\iota(c)\qquad\text{and}\qquad c\mid p(0)\quad\text{in }A.$$

The same $c$ represents the given root and divides the constant coefficient. That coefficient is allowed to vanish.

## Sources

- Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml#L830-L854), polynomial factorization, corollary immediately following Gauss’s lemma: for a monic integer polynomial with nonzero constant term and a rational root, the corollary gives an integer root dividing that constant. The statement here identifies a representative of the specified root and also allows zero constant term.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_integer_of_is_root_of_monic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L118 "exists_integer_of_is_root_of_monic").
