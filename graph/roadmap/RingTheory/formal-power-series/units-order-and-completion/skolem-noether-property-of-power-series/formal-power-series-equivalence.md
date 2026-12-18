# The Skolem–Noether property for a formal power series algebra

Fix a field $F$. A unital associative $F$-algebra $T$ has the **Skolem–Noether property** if the following holds. Take any finite-dimensional central simple $F$-algebra $R$ and any unital $F$-algebra homomorphism $\varphi:R\to R\otimes_F T$. There must be a unit $c\in (R\otimes_F T)^\times$ such that

$$
\varphi(x)=c(x\otimes 1_T)c^{-1}\qquad\text{for all }x\in R.
$$

Thus one unit conjugates the standard copy of $R$ to the prescribed map, not a different unit for each $x$ (Definition 1.2).

**Theorem (Brešar–Hanselka–Klep–Volčič, 9.1).** Let $S$ be a unital associative $F$-algebra and let $S[[\xi]]$ denote formal power series in one variable $\xi$ commuting with every coefficient. Then $S$ has the Skolem–Noether property if and only if $S[[\xi]]$ has it. The coefficients in $S$ need not commute with one another, and $S$ need not be finite-dimensional over $F$.

## Depends on

- For the test algebra $R$, [Simplicity of a ring and its two-sided ideals](../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-ring.md) excludes two-sided ideals other than $0$ and $R$; centrality says that the center is $F\cdot 1_R$. The finite-dimensionality assumption here is on $R$.
- For $R\otimes_F T$ use [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) for the underlying vector space; multiplication is determined by $(r\otimes a)(s\otimes b)=rs\otimes ab$, in that order.
- In $S[[\xi]]$ the coefficient of $\xi^n$ in a product of series with coefficients $a_i$ and $b_j$ is $\sum_{i+j=n}a_i b_j$. In particular taking the constant coefficient is a unital $F$-algebra homomorphism and sends each constant series back to its coefficient.

## Proof depends on


- If $S$ has the property, identify $R\otimes_F S[[\xi]]$ with $(R\otimes_F S)[[\xi]]$ using a finite basis of $R$ and conjugate the constant term of $\varphi$ to the standard inclusion; Lemma 4.1 and the constant-term comparison in (9.2)–(9.3) then give an intertwining series $c$ with $\varphi(x)c=c(x\otimes1)$ for the normalized map and with nonzero scalar constant term, so [Units of the power series ring](../unit-criterion.md) makes $c$ invertible (pp. 18–19).
- Conversely, include the target of a map $R\to R\otimes_F S$ as constant series and apply the property for $S[[\xi]]$; evaluation at $\xi=0$ sends the resulting conjugating unit and its inverse to inverse elements of $R\otimes_F S$ and recovers the original map (p. 19).
- [Tensoring the test algebra with a power series algebra](tensor-product-series-comparison.md)
- [Basis intertwiners for a tensor product homomorphism](basis-intertwiners.md)
- [Conjugation of a normalized power series homomorphism](normalized-series-conjugation.md)
- [Conjugation descends to the constant coefficient](constant-coefficient-conjugation.md)

## Expansion

For the normalized series conjugation, discharge the spanning hypothesis for the original finite-dimensional central simple test algebra $R$: every $F$-linear endomorphism of $R$ is a finite sum of operators $x\mapsto uxv$ with $u,v\in R$. This is Brešar, *Introduction to Noncommutative Algebra*, Lemma 1.25, cited in Section 2 and in the proof of Lemma 4.1 of *Skolem–Noether algebras*. The constant-coefficient specialization requires no spanning hypothesis and retains the same test algebra $R$.

## Related results

- The [Skolem–Noether theorem](../../../../Algebra/associative-algebras/skolem-noether.md) concerns automorphisms of a central simple algebra itself; the property above tests maps into a tensor product.

## Sources

- Matej Brešar, Christoph Hanselka, Igor Klep and Jurij Volčič, *Skolem–Noether algebras*, *Journal of Algebra* **498** (2018), 294–314, DOI `10.1016/j.jalgebra.2017.11.045`. Locators for [arXiv:1706.08976v1](https://arxiv.org/abs/1706.08976v1): conventions p. 1; Definition 1.2 p. 2; Lemma 4.1 pp. 6–7; Theorem 9.1 and proof pp. 18–19.
