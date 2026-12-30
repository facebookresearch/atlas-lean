# Computing the Smith normal form of an integer matrix

There is an algorithm that takes an integer matrix $A$ of size $m\times n$, where $m,n\ge0$, given by $m$, $n$ and its entries, and returns integer matrices $P$ and $Q$, invertible over $\mathbb Z$ (determinant $\pm1$), of sizes $m\times m$ and $n\times n$, an integer $r$ with $0\le r\le\min(m,n)$ and positive integers $d_1\mid d_2\mid\cdots\mid d_r$ such that $PAQ$ has the entries $d_1,\ldots,d_r$ in the places $(1,1),\ldots,(r,r)$ and zeros elsewhere. It uses only elementary row and column operations: exchanging two rows or two columns, multiplying one by $-1$, and adding an integer multiple of one to another. For the zero matrix, and for a matrix with no rows or no columns, it returns $r=0$ and identity matrices.

In particular the row span of $A$ in $\mathbb Z^n$ is carried by $x\mapsto xQ$ onto the span of the vectors $d_ie_i$, $i\le r$, so $\mathbb Z^n/(\text{row span of }A)\cong\mathbb Z^{n-r}\oplus\bigoplus_{i\le r}\mathbb Z/d_i\mathbb Z$. This is the [Smith normal form](smith-normal-form.md) of the row span, computed.

## Depends on

- [Smith normal form](smith-normal-form.md)

## Proof depends on

- [Recursive functions are Turing-computable](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md), for the passage from the procedure to a multi-stack machine

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
