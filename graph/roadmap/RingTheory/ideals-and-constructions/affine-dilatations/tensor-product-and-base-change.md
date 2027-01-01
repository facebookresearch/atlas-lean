# Tensor product of commutative algebras and base change

All rings on this page are [commutative with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). For [modules](../../../Algebra/modules/module.md) $M$ and $N$ over a ring $R$, $M\otimes_R N$ is the module of [formal sums of bilinear generators](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md) $m\otimes n$.

**Tensor product of algebras.** Let $\sigma:R\to S$ and $\tau:R\to T$ be ring maps, so that $S$ and $T$ are commutative $R$-algebras. Then $S\otimes_R T$ is again a commutative $R$-algebra:

- generators multiply factor by factor, $(s\otimes t)(s'\otimes t')=ss'\otimes tt'$, and the identity is $1\otimes 1$;
- $r\in R$ goes to $\sigma(r)\otimes 1=1\otimes\tau(r)$;
- each factor maps to it by an $R$-algebra map, $\iota_S(s)=s\otimes 1$ and $\iota_T(t)=1\otimes t$.

Commutativity of $S\otimes_R T$ uses that both factors are commutative. The same product exists for noncommutative algebras, but it need not be commutative: for a field $k$, $M_2(k)\otimes_k k$ is the matrix ring $M_2(k)$.

**Base change.** Let $S$ and $R'$ be $R$-algebras and put $S'=S\otimes_R R'$. The base change of $R\to S$ along $R\to R'$ is the ring map $\iota_{R'}:R'\to S'$. For an $S$-module $M$, the base change is the $S'$-module $M\otimes_R R'$, on which $s\otimes r'$ sends $m\otimes x$ to $sm\otimes r'x$. This is an action because $m\otimes x\mapsto sm\otimes r'x$ is well defined on $M\otimes_R R'$, is $R$-bilinear in $(s,r')$, and is multiplicative in it.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module](../../../Algebra/modules/module.md)
- [Formal sums of bilinear generators](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)

## Proof depends on

None.

## Sources

- Mathlib, namespace `Algebra.TensorProduct`: [`tmul_mul_tmul`, `instAlgebra`, `algebraMap_apply'`, `includeLeft`, `includeRight` and `instCommRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Basic.lean), for the product, the algebra structure, the maps of the factors and commutativity.
- The Stacks Project, *Commutative Algebra*, [Tag 00CW](https://stacks.math.columbia.edu/tag/00CW), [Tag 05G4](https://stacks.math.columbia.edu/tag/05G4), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, bilinear maps and base change.
- Allen Altman and Steven Kleiman, _A Term of Commutative Algebra_, 2013, https://web.mit.edu/18.705/www/13Ed.pdf: (8.22), p. 53, tensor product of algebras.
