# The subring cut out by an infinite support bound

Let $\Gamma$ be a partially ordered commutative additive monoid in which every translation preserves and reflects the order. Let $R$ be a unital ring whose multiplication is not required to commute. For any infinite cardinal $\kappa$, the **subring of support size less than $\kappa$** is the subring of Hahn series over $R$ with carrier

$$\{f:|\operatorname{supp}(f)|<\kappa\},\qquad\operatorname{supp}(f)=\{\gamma:f_\gamma\ne0\}.$$

Its ring operations and identity are inherited from the ambient Hahn series ring. The bound on the support is strict: at $\kappa=\aleph_0$ the carrier consists of the series with finite support.

## Sources

- S. Kuhlmann and M. Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v3), arXiv:2107.03362v3 (11 April 2022), §2, p. 5, for the finite-support group ring inside a Hahn field. The pinned subring construction is for every infinite cutoff with the exponent and coefficient hypotheses above.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSuppLTSubring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L190 "HahnSeries.cardSuppLTSubring").
