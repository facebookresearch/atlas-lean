# Divided powers are determined by ordinary powers over a rational algebra

Let $A$ be a commutative semiring with identity equipped with a $\mathbb Q$-algebra structure, and let $I$ be an ideal carrying divided powers $\gamma$. For $x\in I$ and any integer $n\geq0$,

$$
\gamma_n(x)=\left(\frac{1}{n!}\right)\mathbin{\cdot} x^n,
$$

where the dot is the scalar action of $\mathbb Q$ on $A$.

## Related results

- [Ideals with divided powers are divided-power ideals](../../../../Algebra/polynomials/multivariate-polynomials/deep-power-sum-congruences/is-divided-power-ideal-2.md)

## Sources

- The Stacks Project, *Divided Power Algebra*, [Lemma 23.2.2 (Tag 07GM)](https://stacks.math.columbia.edu/tag/07GM), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (1), which gives $n!\gamma_n(x)=x^n$ for $n\ge1$, with $n!$ invertible over $\mathbb Q$; the index-zero normalization is in Definition 23.2.1. The formal statement uses the rational scalar action on a commutative semiring.
- Mathlib: [DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DividedPowers/RatAlgebra.lean#L290 "DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul").
