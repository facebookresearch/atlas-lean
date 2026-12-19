# Putting a family on the diagonal

Let $I$ be the row and column index type, with a way to decide whether two indices are equal, let $A$ be a type with a specified zero, and let $v:I\to A$ be a family of entries. Its diagonal matrix has entry $v(i)$ at $(i,i)$ for each $i\in I$ and entry zero at $(i,j)$ when $i,j\in I$ are distinct.

Source: Mathlib, [`Matrix.diagonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Diagonal.lean#L50 "Matrix.diagonal").
