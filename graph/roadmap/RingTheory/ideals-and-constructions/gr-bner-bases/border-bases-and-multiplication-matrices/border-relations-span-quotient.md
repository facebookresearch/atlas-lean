# Border relations make the order ideal span the quotient

Let $K$ be a field, let $n\geq1$ be an integer, and put $P=K[x_1,\ldots,x_n]$. Let $O$ be a finite nonempty order ideal of monomials in $P$, and put $W=\operatorname{span}_K(O)$. If an ideal $I$ of $P$ contains an $O$-border prebasis, then $P=I+W$ as $K$-vector spaces. Equivalently, the classes of $O$ span $P/I$ over $K$.

## Proof

Let $q:P\to P/I$ be the quotient map. Since $O$ is nonempty and closed under divisors, $1\in O$, so $q(1)\in q(W)$. For each $t\in O$ and $1\leq k\leq n$, either $x_kt\in O$ or $x_kt$ lies in the border of $O$. In the latter case the prebasis relation for $x_kt$ says that $x_kt$ differs from an element of $W$ by an element of $I$. In both cases $q(x_kt)\in q(W)$. By linearity, $q(W)$ is therefore closed under multiplication by each $q(x_k)$. Starting with $q(1)$ and multiplying by the variable classes gives the class of every monomial. Since monomials span $P$, it follows that $q(W)=P/I$. For each $f\in P$ this gives $w\in W$ with $q(f)=q(w)$, so $f-w\in I$ and $P=I+W$.

## Depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Border relations with tails in the order ideal](prebasis.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Border relations with tails in the order ideal](prebasis.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Sources

- S. Kaspar, [*Computing border bases without using a term ordering*](https://arxiv.org/pdf/1104.2724v1), Beitr. Algebra Geom. 54 (2013), 211–223. The spanning step in Definition 2.2(b)(i)–(iii) follows from Definition 2.1 and the relations in Definition 2.2(a); arXiv:1104.2724v1, §2, p. 2.
