# Lifting the restriction recovers the field map

Let $A$ be an integral domain with fraction field $K$, let $L/K$ be algebraic, and let $L'/K$ be a field extension. Identify commutative $A$-algebras $B$ and $B'$ with the integral closures of $A$ in $L$ and $L'$, respectively, by their given compatible embeddings.

For any $K$-algebra map $f:L\to L'$, first restrict it to the map $r(f):B\to B'$ on integral elements. Lift this restricted map back to the ambient fields by extending across nonzero denominators of $A$. The resulting $K$-algebra map is the original map:

$$\ell(r(f))=f.$$

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 5.1, pp. 18–19, for uniqueness of extension across a localization, and the proof of Corollary 6.8, p. 27, for the requisite fraction presentations. The displayed restriction–lifting identity is the pinned statement.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [galLift_galRestrict'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean#L127 "galLift_galRestrict'").
