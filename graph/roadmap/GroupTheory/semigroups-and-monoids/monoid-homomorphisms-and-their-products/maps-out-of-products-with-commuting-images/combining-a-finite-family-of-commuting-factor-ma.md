# Combining a finite family of commuting factor maps

Let $I$ be a finite index set, $(N_i)_{i\in I}$ a family of monoids in a common universe, $M$ a monoid, and $f_i:N_i\to M$ monoid homomorphisms. Assume every value of $f_i$ commutes with every value of $f_j$ whenever $i\ne j$. The homomorphism from the product of the $N_i$ to $M$ sends $x$ to the product over $i\in I$ of $f_i(x_i)$, independent of the order. For an empty index set this product is $1$.

Source: [Mathlib, `MonoidHom.noncommPiCoprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/NoncommPiCoprod.lean#L104 "MonoidHom.noncommPiCoprod").
