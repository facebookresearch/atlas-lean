# The quotient projection as an algebra homomorphism

Let $R$ be a commutative semiring, $A$ a ring with identity equipped with an $R$-algebra structure, and $I$ a two-sided ideal of $A$. Write $\iota:R\to A$ for the structure map. Give $A/I$ the $R$-algebra structure with structure map $r\mapsto \iota(r)+I$.

The **quotient projection** is the $R$-algebra homomorphism

$$
q_I:A\longrightarrow A/I,\qquad a\longmapsto a+I.
$$

The ring $A$ need not be commutative. The definition includes $I=A$, when the target is the zero ring.

## Sources

- Mathlib, [`Ideal.Quotient.mkₐ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L378-L381) in `Mathlib.RingTheory.Ideal.Quotient.Operations`, with the [algebra structure on the quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L360-L370).
