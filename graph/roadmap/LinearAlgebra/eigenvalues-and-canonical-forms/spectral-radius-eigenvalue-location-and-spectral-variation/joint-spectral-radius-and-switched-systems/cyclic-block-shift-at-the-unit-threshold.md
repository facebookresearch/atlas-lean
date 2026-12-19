# The unit threshold under a cyclic shift of blocks

Let $A_1,\ldots,A_m$ be rational $n\times n$ matrices with $m,n\ge1$.
On blocks $x_1,\ldots,x_m\in\mathbb R^n$ let $D=\operatorname{diag}(A_1,\ldots,A_m)$ and
let $T$ act by

$$
T(x_1,\ldots,x_m)=(x_2,\ldots,x_m,x_1).
$$

For $m=1$ take $T=I_n$. The two matrices $D,T$ have size $mn\times mn$, and
their joint spectral radius satisfies

$$
\rho(D,T)\le1\quad\Longleftrightarrow\quad\rho(A_1,\ldots,A_m)\le1.
$$

## Depends on

- [Block diagonal matrices](../../../matrix-algebra/infinite-and-stable-matrix-algebras/block-diagonal/block-diagonal.md)
- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md): use the product norm limit.
- [Multiplication of block diagonal matrices](../../../matrix-algebra/infinite-and-stable-matrix-algebras/block-diagonal/block-diagonal-comp.md)
- [Entries of a diagonal block](../../../matrix-algebra/infinite-and-stable-matrix-algebras/block-diagonal/block-diagonal-apply-same.md)
- [Entries between different blocks](../../../matrix-algebra/infinite-and-stable-matrix-algebras/block-diagonal/block-diagonal-apply-ne.md)

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [*The boundedness of all products of a pair of matrices is undecidable*](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), Systems & Control Letters 41 (2000), §2, proof of Theorem 1, p. 138, first paragraph, the block diagonal matrix and cyclic permutation.
