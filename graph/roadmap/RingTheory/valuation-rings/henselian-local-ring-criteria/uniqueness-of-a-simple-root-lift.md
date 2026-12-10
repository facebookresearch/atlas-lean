# Uniqueness of a lift of a simple root over a local ring

Let $R$ be a commutative local ring with maximal ideal $\mathfrak m$ and let $f\in R[T]$. Suppose $a,b\in R$ are roots of $f$ with $a-b\in\mathfrak m$. If the formal derivative satisfies $f'(a)\notin\mathfrak m$, then $a=b$. Neither monicity of $f$ nor a Henselian hypothesis on $R$ is required.

## Remarks

The formal statement tests the difference for being a nonunit and the derivative for being a unit; in a local ring these are the corresponding maximal-ideal conditions.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.2, Tag 06RR](https://stacks.math.columbia.edu/tag/06RR).
- Mathlib: [IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L249 "IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub").
