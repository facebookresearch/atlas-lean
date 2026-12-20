# The comparison map for any product of algebras

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. For each $i$ in a set $I$, let $B_i$ be a unital associative $R$-algebra. The $S$-algebra structures on the tensor products below come from $A$; the $B_i$ need not be $S$-algebras.

Tensoring each coordinate projection $\prod_{j\in I}B_j\to B_i$ with the identity on $A$ gives the coordinates of one $S$-algebra homomorphism

$$\theta:A\otimes_R\Bigl(\prod_{i\in I}B_i\Bigr)\longrightarrow\prod_{i\in I}(A\otimes_R B_i).$$

For $a\in A$ and $b=(b_i)_{i\in I}$, the $i$th coordinate of $\theta(a\otimes b)$ is $a\otimes b_i$. The product here consists of all tuples; neither finite support nor finiteness of $I$ is required to define the map.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.5), p. 49, for tensoring maps of modules, and (8.22), p. 53, for multiplication of pure tensors in a tensor product of commutative algebras. The arbitrary-product algebra map over semirings is the pinned construction.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.piRightHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L46 "Algebra.TensorProduct.piRightHom").
