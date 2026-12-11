# Restricting the lift recovers the integral-closure map

Let $A$ be an integral domain with fraction field $K$, let $L/K$ be algebraic, and let $L'/K$ be a field extension. Identify commutative $A$-algebras $B$ and $B'$ with the integral closures of $A$ in $L$ and $L'$, respectively, by their given compatible embeddings.

Start with any $A$-algebra map $u:B\to B'$. Lift it to the $K$-algebra map $\ell(u):L\to L'$ by extending across nonzero base denominators. Restrict that field map to the two integral closures. Then

$$r(\ell(u))=u\qquad\text{as maps }B\to B'.$$

Here the equality is in $B'$ itself, not just an equality between values written in the larger field.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [galRestrict'_galLift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean#L135 "galRestrict'_galLift").
