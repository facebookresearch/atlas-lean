# Total residue defines the Hahn coefficient field

Let $k$ be a field and $\Gamma$ an abelian group with a translation-invariant total order. Write $K=k((t^\Gamma))$ for the Hahn field: its elements are formal sums $\sum_{q\in\Gamma}c_qt^q$ with $c_q\in k$ and well-ordered support, meaning that every nonempty subset of $\{q:c_q\ne 0\}$ has a least element. Addition is coefficientwise, and multiplication is by convolution of coefficients. The monomial $t^q$ has coefficient $1$ at exponent $q$ and $0$ elsewhere. Identify $k$ with the subfield of constant series, and let $\operatorname{res}:K\to k$ send a series to its coefficient at exponent $0$. Then an element $x\in K$ belongs to the constant subfield if and only if $\operatorname{res}(xy)=\operatorname{res}(x)\operatorname{res}(y)$ for every $y\in K$. The product on the right is taken in $k$, and the formula uses no parameters.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)

## Proof depends on

None.

## Sources

- K. Kartas, "Valued fields with a total residue map", Journal of Mathematical Logic 24(3) (2024), article 2450005, doi:10.1142/S0219061324500053; arXiv:2203.02374v2, Lemma 2.1.1, p. 9.
