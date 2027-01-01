# Countably additive contents are countably subadditive

Let $\mathcal R$ be a family of subsets of a set $S$ containing $\varnothing$ and closed under binary unions
and set differences. Let $m:\mathcal P(S)\to[0,\infty]$ be zero on $\varnothing$ and finitely additive on
$\mathcal R$. Suppose that for each pairwise disjoint sequence $(A_n)_{n\ge 0}$ in $\mathcal R$ with
$\bigcup_n A_n\in\mathcal R$ one has $m(\bigcup_n A_n)=\sum_n m(A_n)$.

Then every sequence $(B_n)_{n\ge 0}$ in $\mathcal R$ with $\bigcup_n B_n\in\mathcal R$, without any
disjointness assumption, satisfies

$$
m\left(\bigcup_{n\ge 0} B_n\right)\le\sum_{n\ge 0}m(B_n).
$$

## Sources

- [Mathlib, `MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AddContent.lean#L638-L654) and [`MeasureTheory.AddContent.IsSigmaSubadditive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AddContent.lean#L147-L150).
- [Mathlib, `MeasureTheory.IsSetRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/SetSemiring.lean#L68-L73) and [`MeasureTheory.AddContent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AddContent.lean#L72-L81).
