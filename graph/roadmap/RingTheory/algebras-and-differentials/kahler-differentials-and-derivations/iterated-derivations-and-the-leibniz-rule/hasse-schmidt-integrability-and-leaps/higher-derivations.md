# Hasse–Schmidt derivations of a commutative algebra

Let $A$ be a commutative algebra over a commutative ring $k$. A Hasse–Schmidt derivation of length $m$ consists of $k$-linear maps $D_i:A\to A$ indexed by $0\leq i\leq m$, with $D_0=\mathrm{id}_A$ and

$$D_j(ab)=\sum_{u+v=j}D_u(a)D_v(b)$$

for every $a,b\in A$ and every index $j$. Here $m$ can be a positive integer or $\infty$; in the latter case there is a map for every nonnegative index. There is no requirement in this definition that the maps be iterates of one operator.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated algebra](../../../generators-and-presentations-of-algebras/finitely-generated-algebra.md), for the algebra structure over the base ring only; no finite generation is assumed.
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

None; this is a definition.

## Expansion

Bundle the linear coefficient maps with the convolution identity at each allowed index. At index one the two terms in that identity are the ordinary Leibniz rule.

## Related results

- [Hasse differentiation of order $k$](https://github.com/facebookresearch/atlas-lean/blob/c605a479d4a56120230d32215c8943153ae10832/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), for a specific operator family on a polynomial ring.
- [The product rule for Hasse differentiation](https://github.com/facebookresearch/atlas-lean/blob/c605a479d4a56120230d32215c8943153ae10832/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md), for its coefficientwise product identity.
- [Leibniz rule for iterated derivations](../iterated-leibniz-rule/iterate-mul.md), for iterates of an ordinary derivation.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Definition 1.1 and the discussion below it, p. 2. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
