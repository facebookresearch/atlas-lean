# The generating locus of a fixed tuple is open

Let $R$ be a commutative Noetherian ring with identity and $A$ a finitely generated $R$-module with an $R$-bilinear multiplication, not assumed associative, commutative, or unital. On the set $\operatorname{Spec}R$ of prime ideals, take the topology with basic opens $D(s)=\{\mathfrak q:s\notin\mathfrak q\}$ for $s\in R$. At a prime $\mathfrak p$, let $R_{\mathfrak p}$ and $A_{\mathfrak p}$ be the localizations obtained by inverting $R\setminus\mathfrak p$. Put $k(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ and $A(\mathfrak p)=A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}$ with the induced multiplication. This quotient identifies with $A_{\mathfrak p}\otimes_{R_{\mathfrak p}}k(\mathfrak p)$. Write $a(\mathfrak p)$ for the image of $a\in A$. A tuple generates a fiber if its smallest containing subspace closed under multiplication is the whole fiber; no identity is adjoined.

For any integer $r\ge 0$ and any fixed tuple $(a_1,\ldots,a_r)$ in $A$, the primes $\mathfrak p$ for which $(a_1(\mathfrak p),\ldots,a_r(\mathfrak p))$ generates $A(\mathfrak p)$ form an open subset of $\operatorname{Spec}R$.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md)

## Proof depends on

- [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md)

## Sources

- Uriya A. First and Zinovy Reichstein, "On the number of generators of an algebra", C. R. Math. Acad. Sci. Paris 355 (2017), no. 1, 5–9, doi:10.1016/j.crma.2016.11.015; arXiv:1610.08156v3, Lemma 2.2, p. 2.
