# Extendibility to a generating tuple is open

Let $R$ be a commutative Noetherian ring with identity and $A$ a finitely generated $R$-module with an $R$-bilinear multiplication, not assumed associative, commutative, or unital. Give the prime spectrum $\operatorname{Spec}R$ the topology with basic opens $D(s)=\{\mathfrak q:s\notin\mathfrak q\}$ for $s\in R$. For a prime $\mathfrak p$, invert $R\setminus\mathfrak p$ to obtain $R_{\mathfrak p}$ and $A_{\mathfrak p}$, and put $k(\mathfrak p)=R_{\mathfrak p}/\mathfrak p R_{\mathfrak p}$. The fiber $A(\mathfrak p)=A_{\mathfrak p}\otimes_{R_{\mathfrak p}}k(\mathfrak p)$ is the quotient $A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}$ with the induced multiplication. Let $a(\mathfrak p)$ denote the image in the fiber of $a\in A$. A tuple generates the fiber if the smallest subspace containing its entries and closed under multiplication is the whole fiber, without adjoining an identity.

Fix integers $0\le i\le n$ and a tuple $(a_1,\ldots,a_i)$ in $A$. The primes $\mathfrak p$ at which $(a_1(\mathfrak p),\ldots,a_i(\mathfrak p))$ can be completed by $n-i$ elements of $A(\mathfrak p)$ to a generating $n$-tuple form an open subset of $\operatorname{Spec}R$.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md)

## Proof depends on

- [The generating locus of a fixed tuple is open](fixed-tuple-generation-is-open.md)

## Sources

- Uriya A. First and Zinovy Reichstein, "On the number of generators of an algebra", C. R. Math. Acad. Sci. Paris 355 (2017), no. 1, 5–9, doi:10.1016/j.crma.2016.11.015; arXiv:1610.08156v3, Lemma 2.3, pp. 2–3.
