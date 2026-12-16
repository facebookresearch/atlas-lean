# Multiplication-preserving maps preserve idempotent elements

Let $M$ and $N$ be sets with binary multiplications, and let $f:M\to N$ satisfy $f(xy)=f(x)f(y)$ for all $x,y\in M$. If $e\in M$ satisfies $ee=e$, then $f(e)f(e)=f(e)$ in $N$. The multiplications need not be associative and $f$ need not preserve an identity.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (1.11), p. 5, for a ring homomorphism between commutative rings; the general multiplicative-map setting is not in the source.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [IsIdempotentElem.map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Idempotent.lean#L110 "IsIdempotentElem.map").
