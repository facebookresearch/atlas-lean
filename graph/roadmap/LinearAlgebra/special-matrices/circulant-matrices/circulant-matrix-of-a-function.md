# Circulant matrix of a function on the index set

Let $I$ be a set with a subtraction $(i,j)\mapsto i-j$, for example an additive group, and let $v$ be a function from $I$ to a set $A$. The **circulant matrix** of $v$ has rows and columns indexed by $I$ and entries

$$
\operatorname{circ}(v)_{ij}=v(i-j).
$$

For $I=\mathbb Z/n\mathbb Z$ with $n\ge1$, column $0$ lists the values of $v$, and each column is the one before it shifted down cyclically by one place. The definition needs neither a finite index set nor any operation on the entries. With $v(j-i)$ in place of $v(i-j)$ one gets the transpose of this matrix.

## Sources

- Pinned Mathlib: [Matrix.circulant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Circulant.lean#L51 "Matrix.circulant") and [Matrix.circulant_col_zero_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Circulant.lean#L58 "Matrix.circulant_col_zero_eq").
