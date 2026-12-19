# A squarefree-power criterion for the least critical exponent of a height-one monomial ideal

Work in the standard graded ring $S=K[x_1,\ldots,x_n]$, where $K$ has prime characteristic $p$ and is $F$-finite: $[K:K^p]$ is finite. Let $I=(m_1,\ldots,m_t)$ have height one, with each $m_i$ a monomial. Number the variables so that $x_1$ divides all the $m_i$. Write $d_i$ for the exponent of $x_1$ in $m_i$.

For $\lambda\ge 0$, write $I^{[\lambda]}$ for the generalized Frobenius power, not the ordinary power. At a nonnegative integer $k=\sum_j k_jp^j$ in base $p$, take the product of the bracket powers $(I^{k_j})^{[p^j]}$ over its nonzero digits; the empty product is $S$. At $k/q$, where $q=p^e$, take the $q$th Frobenius root of $I^{[k]}$. At a real exponent use the eventual ideal along exponents in $\mathbb Z[1/p]$ decreasing to it from above.

The critical exponent attached to the constant monomial $1$ is the **least critical exponent** (Definition 2.11 and Remark 2.12):

$$\operatorname{lce}(I)=\lambda_{\mathbf 0}(I)=\sup\{\lambda\ge0:1\in I^{[\lambda]}\}.$$

**Francisco–Mastroeni–Mermin–Schweig, Proposition 4.3.** Put $d=d_1$. Assume that $d_i>d$ for each $i>1$ and that $m_1=m^d$, where the monomial $m$ is squarefree (no variable occurs twice in it). Then $\operatorname{lce}(I)=1/d$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md) and [Characteristic of a field](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) specify the coefficient field; $K^p$ is the subfield of $p$th powers in $K$.
- The monomials generate an [Ideal of a ring](../../../ideal.md). Its height is the least [Height of a prime ideal](../../../../local-rings/krull-dimension/height-of-prime-ideal.md) among the primes containing it.
- [Sum, intersection and product of two ideals](../../../operations-on-ideals/sum-intersection-product-of-ideals.md) gives the ordinary multiplication used on the digits of $k$, while [Frobenius power of an ideal](../bracket-power.md) describes $J^{[q]}$ at $q=p^e$.
- [The least ideal defining a Frobenius root](../least-root.md) characterizes $J^{[1/q]}$ by containment of $J$ in a bracket power; this is the root used to pass from $k$ to $k/q$.

## Proof depends on

- Put the exponent vectors of the generators in the columns of $A$; any nonnegative witness $u$ for the constant monomial has $Au<\mathbf 1$ coordinatewise, so the $x_1$ row gives $d\sum_i u_i\le (Au)_1<1$, bounding the supremum by $1/d$ (pp. 4–8, 16–17).
- The first column has only $0$ and $d$ as entries, so truncating the nonterminating base-$p$ expansion of $1/d$ in the first coordinate and taking all other coordinates zero gives carry-free witnesses strictly below the bound whose sums converge to $1/d$ (Definition 2.26, p. 9; alternative proof, p. 17).

## Expansion

Formalize Proposition 4.3 using the critical exponent for $1$, with a separate bound from the common-variable row and a sequence of witnesses from the squarefree-power column.

## Related results

- [Relative critical exponent of a power of the homogeneous maximal ideal](https://github.com/facebookresearch/atlas-lean/blob/ab30711c470f39fe78aa844908d9b9727a983027/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/critical-exponents-of-maximal-ideal-powers/relative-critical-exponent-formula.md) computes a relative exponent for an ordinary power of the maximal ideal against a diagonal ideal; it does not give this height-one criterion.

## Sources

- Christopher A. Francisco, Matthew Mastroeni, Jeffrey Mermin and Jay Schweig, *Computing generalized Frobenius powers of monomial ideals*, *Illinois Journal of Mathematics* **69** (2025), no. 4, 583–612. DOI `10.1215/00192082-12306519`; Zbl 1586.13005. Locators for [arXiv:2005.14643v1](https://arxiv.org/abs/2005.14643v1): standing assumptions and powers, pp. 1–3; Notation 2.4, p. 4; Definition 2.11 and Remark 2.12, p. 5; Proposition 2.16 and Theorem 2.24, pp. 6 and 8; truncation convention, p. 9; Proposition 4.3 and its two arguments, pp. 16–17.
