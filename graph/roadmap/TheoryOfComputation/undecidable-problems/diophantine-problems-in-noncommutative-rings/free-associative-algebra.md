# Free associative algebra

Let $R$ be a commutative semiring with identity and $A$ any set. The free associative unital $R$-algebra $R\langle A\rangle$ consists of expressions built from scalars in $R$ and letters in $A$ using addition and multiplication, modulo the relations of a unital associative semiring in which the scalars act centrally. The scalar map preserves $0$, $1$, addition and multiplication. No commutation relations are imposed on the letters.

The generator map sends $a\in A$ to the class of the expression consisting of $a$ alone. The construction also allows $A$ to be empty and $0=1$ in $R$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the expressions, relations and quotient defining `FreeAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAlgebra.lean#L56-L168) and [the generator map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAlgebra.lean#L304-L305).
