# Dimension bounds for strata of extendible fiber tuples

Let $R$ be a commutative Noetherian ring with identity. Let $X=\operatorname{Max}R$ have the subspace topology from the prime spectrum, whose basic opens are the sets of primes omitting a fixed element of $R$. For each subspace $Y$ of $X$, take $\dim Y$ to be the supremum of lengths of strict chains of nonempty irreducible closed subsets of $Y$, with $\dim\varnothing=-\infty$. Here a closed subset is irreducible if it is nonempty and is not the union of two proper closed subsets, and chain length counts strict inclusions. Assume $d=\dim X$ is a finite nonnegative integer.

Let $A$ be a finitely generated $R$-module with an $R$-bilinear multiplication, not assumed associative, commutative, or unital. For $\mathfrak m\in X$, write $k(\mathfrak m)=R/\mathfrak m$ and $A(\mathfrak m)=A\otimes_R k(\mathfrak m)=A/\mathfrak m A$ with its quotient multiplication, and write $a(\mathfrak m)$ for the image of $a\in A$. A tuple generates a fiber if the smallest subspace containing its entries and closed under multiplication is the whole fiber, without adjoining an identity. Fix an integer $n\ge 0$ and assume every fiber admits a generating $n$-tuple.

For every integer $0\le j\le n+d$, there are $a_1,\ldots,a_j\in A$ and a partition $X=F_0\sqcup\cdots\sqcup F_n$ into locally closed subsets, possibly empty. Each $F_i$ is an intersection of an open and a closed subset of $X$. The partition and tuple can be chosen so that:

- For $1\le i\le n$ and every $\mathfrak m\in F_i$, there are indices $t_1,\ldots,t_i\in\{1,\ldots,j\}$, not required to be distinct, such that $(a_{t_1}(\mathfrak m),\ldots,a_{t_i}(\mathfrak m))$ extends by $n-i$ elements of $A(\mathfrak m)$ to a generating $n$-tuple there.
- For $0\le i<n$, one has $\dim F_i\le d+i-j$.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Extendibility to a generating tuple is open](fiber-tuple-extendibility-is-open.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Krull dimension drops on proper closed subsets of irreducible sets](../../../../Topology/general-topology/topological-krull-dim-add-one-le-of-is-c.md)

## Sources

- Uriya A. First and Zinovy Reichstein, "On the number of generators of an algebra", C. R. Math. Acad. Sci. Paris 355 (2017), no. 1, 5–9, doi:10.1016/j.crma.2016.11.015; arXiv:1610.08156v3, dimension footnote on p. 1 and the partition claim and its induction in §3, p. 3.
