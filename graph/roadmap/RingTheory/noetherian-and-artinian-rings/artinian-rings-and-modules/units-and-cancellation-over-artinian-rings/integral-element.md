# An integral element over an Artinian base is a unit exactly when it is a non-zero-divisor

Let $R$ be a commutative Artinian ring with identity, $A$ an associative unital $R$-algebra, and $a\in A$ integral over $R$. Integrality means that some monic polynomial with coefficients in $R$ vanishes at $a$, using the given central action of $R$ on $A$. Then

$$a\text{ is a unit in }A\quad\Longleftrightarrow\quad
\forall x\in A,\quad (ax=0\Rightarrow x=0)\ \text{and}\ (xa=0\Rightarrow x=0).$$

The Artinian hypothesis is on $R$, the integrality hypothesis on the **one element** $a$, and both annihilator tests take place in $A$. The algebra need not be commutative, finite as a module, or integral over $R$ as a whole.

## Related results

- [A finite-dimensional algebra over a field is Artinian](../finite-dimensional-algebra-artinian.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.isUnit_iff_nonZeroDivisor_of_isIntegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Algebra.lean#L44 "IsArtinianRing.isUnit_iff_nonZeroDivisor_of_isIntegral").
