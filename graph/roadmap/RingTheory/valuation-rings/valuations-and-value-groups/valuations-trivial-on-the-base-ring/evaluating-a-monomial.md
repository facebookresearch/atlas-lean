# The value of a monomial with nonzero base coefficient

Let $A$ be a commutative semiring, $B$ a unital ring with an $A$-algebra structure, and $\iota:A\to B$ its structure map. Let $v$ be a multiplicative nonarchimedean valuation on $B$ with values in a linearly ordered commutative group with zero. Suppose $v(\iota(a))=1$ for every nonzero $a\in A$. For every $a\ne0$ in $A$, every $n\in\mathbb N$ and every $w\in B$, evaluation of $aX^n$ at $w$ satisfies

$$v\bigl(\iota(a)w^n\bigr)=v(w)^n.$$

There is no size or nonvanishing condition on $w$. The exponent may be zero, and multiplication in $B$ need not be commutative.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08 (19 July 2020), §7, pp. 105–106, for multiplicativity and the trivial absolute value on a field.
- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, version of 23 September 2026, §1, Theorem 1.22, p. 15, for valuations on a rational function field trivial on its constants. The pinned monomial formula allows an arbitrary element of a ring algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.valuation_aeval_monomial_eq_valuation_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/IsTrivialOn.lean#L41 "Polynomial.valuation_aeval_monomial_eq_valuation_pow").
