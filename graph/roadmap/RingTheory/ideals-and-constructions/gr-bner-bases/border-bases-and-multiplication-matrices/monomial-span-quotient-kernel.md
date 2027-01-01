# The kernel of the quotient map on the monomial span

Let $K$ be a field, let $n\geq1$ be an integer, and put $P=K[x_1,\ldots,x_n]$. Let $O=\{t_1,\ldots,t_\mu\}$ be a finite nonempty order ideal of monomials in $P$, and let $W=\operatorname{span}_K(O)$. For any ideal $I$ of $P$, let $q:P\to P/I$ be the quotient map $f\mapsto f+I$. Then the kernel of the restricted $K$-linear map $q|_W:W\to P/I$ is $I\cap W$, viewed as a subspace of $W$. In particular, the indexed family $(t_i+I)_{i=1}^\mu$ is linearly independent over $K$ if and only if $I\cap W=\{0\}$. Neither assertion requires a border prebasis.

## Proof

For $w\in W$, the equation $q(w)=0$ means precisely that $w\in I$. Thus $q|_W$ has kernel $I\cap W$. The distinct monomials $t_i$ form a basis of $W$, so each element of the kernel has unique coefficients in that basis, and those coefficient tuples are exactly the linear relations among the classes $t_i+I$. Therefore the family of classes is linearly independent exactly when the kernel is zero.

## Depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Sources

- S. Kaspar, [*Computing border bases without using a term ordering*](https://arxiv.org/pdf/1104.2724v1), Beitr. Algebra Geom. 54 (2013), 211–223. This is the kernel calculation underlying the independence part of Definition 2.2(b)(i)–(ii), arXiv:1104.2724v1, §2, p. 2.
