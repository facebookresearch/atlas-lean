# Word expansion of elements of a free associative algebra

Let $R$ be a commutative semiring with identity and $A$ any set. Write $A^*$ for the monoid of finite words in $A$ under concatenation, including the empty word. There is an $R$-algebra isomorphism

$$
R\langle A\rangle \simeq R[A^*]
$$

from the [free associative algebra](free-associative-algebra.md) to the monoid algebra of words. It sends each generator to the corresponding one-letter word with coefficient $1$.

An element on the right is a family of coefficients $c_w\in R$ indexed by words $w$, with only finitely many nonzero. Addition is coefficientwise; the coefficient at $w$ in the product of families $c$ and $d$ is $\sum_{uv=w}c_u d_v$. The inverse isomorphism evaluates each word as the ordered product of its letters, with the empty product equal to $1$, and sums these products with their coefficients.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`FreeAlgebra.equivMonoidAlgebraFreeMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAlgebra.lean#L446-L454), [words and concatenation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeMonoid/Basic.lean#L51-L136), [monoid algebra coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L71-L81), [addition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L197-L201), [multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L499-L515) and [evaluation of formal sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Basic.lean#L228-L246).
