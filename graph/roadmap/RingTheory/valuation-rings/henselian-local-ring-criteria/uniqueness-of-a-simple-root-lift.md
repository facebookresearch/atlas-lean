# Uniqueness of a lift of a simple root over a local ring

Let $R$ be a commutative local ring, $f\in R[T]$ any polynomial, and $f'$ its formal derivative. Suppose $a,b\in R$ satisfy $f(a)=f(b)=0$. If $a-b$ is not a unit of $R$ and $f'(a)$ is a unit of $R$, then $a=b$. No Henselianity assumption is needed.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.2, Tag 06RR](https://stacks.math.columbia.edu/tag/06RR), for the same local-ring result stated using congruence of the roots modulo the maximal ideal and a derivative outside that ideal.
- Mathlib: [IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L249 "IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub").
