# Reindexing preserves convolution when exponents add compatibly

Let $G$ and $D$ be partially ordered additive commutative monoids in which translation preserves and reflects the order. Suppose $i:G\hookrightarrow D$ is an order embedding satisfying $i(a+b)=i(a)+i(b)$ for every $a,b\in G$. Let $R$ have a commutative additive monoid and a multiplication that distributes on both sides and has absorbing zero; multiplication need not be associative or have a unit.

For any Hahn series $x,y$ on $G$ with coefficients in $R$, extension by zero carries their convolution product to the product of the extensions:

$$i_*(xy)=(i_*x)(i_*y).$$

Unlike the coefficientwise sum, the coefficient of a product at an exponent involves pairs of exponents whose sum is that exponent.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.embDomain_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Multiplication.lean#L839 "HahnSeries.embDomain_mul").
