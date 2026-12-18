# Haar measure of a dilate

Let $E$ be a finite-dimensional real normed space with its Borel σ-algebra, and let $\mu$ be an additive Haar measure
on $E$, applied to arbitrary subsets of $E$ as its outer measure. For every real number $r$ and every set
$s \subseteq E$, the dilate $r s = \{r x : x \in s\}$ has measure

$$
\mu(r s) = |r|^{\dim E}\, \mu(s).
$$

For $E = \mathbb R^d$ with Lebesgue measure, dilating a set by $r$ multiplies its volume by $|r|^d$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the result: [`MeasureTheory.Measure.addHaar_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L362 "MeasureTheory.Measure.addHaar_smul").
