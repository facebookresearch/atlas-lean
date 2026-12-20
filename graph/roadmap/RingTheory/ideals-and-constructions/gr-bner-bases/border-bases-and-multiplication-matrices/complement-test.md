# A vector space complement test for a border basis

Let $K$ be a field, let $n\geq 1$ be an integer, and put $P=K[x_1,\ldots,x_n]$. Let $O=\{t_1,\ldots,t_\mu\}$ be a finite nonempty set of monomials closed under taking divisors. Write $\partial O=\{b_1,\ldots,b_\nu\}=(\bigcup_{k=1}^n x_kO)\setminus O$ for its border and $W=\operatorname{span}_K(O)$ for its monomial span in $P$.

Let $I$ be an ideal of $P$ containing an $O$-border prebasis $G=\{g_1,\ldots,g_\nu\}$. Thus for every $j$ with $1\leq j\leq\nu$, the polynomial $g_j$ has the form $b_j-\sum_{i=1}^\mu\alpha_{ij}t_i$ with $\alpha_{ij}\in K$. The following conditions are equivalent:

1. The indexed family $(t_i+I)_{i=1}^\mu$ is a $K$-basis of $P/I$.
2. $I\cap W=\{0\}$.
3. $P=I\oplus W$ as $K$-vector spaces: every $f\in P$ has a unique decomposition as an element of $I$ plus an element of $W$.

When these conditions hold, $I$ is zero-dimensional, meaning that $P/I$ has Krull dimension zero. The containment $G\subseteq I$ is a hypothesis of the equivalence; zero-dimensionality is not.

## Proof

The border relations give $P=I+W$, so the restriction of the quotient map to $W$ is surjective. Its kernel is $I\cap W$. Since the distinct monomials $t_i$ form a basis of $W$, their images form a basis of $P/I$ exactly when the restriction is injective, which proves the equivalence of (1) and (2). The sum $P=I+W$ is direct exactly when the intersection is zero, giving (3).

Under these conditions $P/I$ is nonzero and finite-dimensional over $K$. Its quotient by any prime ideal is a finite-dimensional integral domain over $K$. Multiplication by any nonzero element of that domain is an injective linear endomorphism, hence surjective, so the element is invertible. Thus every prime ideal of $P/I$ is maximal, and the nonzero ring $P/I$ has Krull dimension zero.

## Depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Border relations with tails in the order ideal](prebasis.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)

## Proof depends on

- [Border relations make the order ideal span the quotient](border-relations-span-quotient.md)
- [The kernel of the quotient map on the monomial span](monomial-span-quotient-kernel.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)

## Sources

- S. Kaspar, [*Computing border bases without using a term ordering*](https://arxiv.org/pdf/1104.2724v1), Beitr. Algebra Geom. 54 (2013), 211–223. In arXiv:1104.2724v1, §2, p. 2, Definition 2.2(a) specifies the prebasis, and Definition 2.2(b)(i)–(iii) and the sentence immediately following it give the equivalence and zero-dimensionality conclusion.
