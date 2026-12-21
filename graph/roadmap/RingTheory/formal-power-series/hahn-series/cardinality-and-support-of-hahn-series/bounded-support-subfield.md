# The subfield cut out by an uncountable support bound

Let $k$ be a field and $\Gamma$ a linearly ordered abelian group with translation-invariant order. Fix an uncountable cardinal $\kappa$. The **subfield of support size less than $\kappa$** has as its elements the series $f\in k((\Gamma))$ for which

$$\bigl|\{\gamma\in\Gamma:f_\gamma\ne0\}\bigr|<\kappa.$$

The field operations are those of the ambient Hahn field. The cutoff condition here is $\aleph_0<\kappa$, not $\aleph_0\le\kappa$; there is no regularity hypothesis on $\kappa$.

## Sources

- S. Kuhlmann and M. Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v3), arXiv:2107.03362v3 (11 April 2022), Example 3.6.4(ii), p. 17, for an **uncountable regular** cardinal. The pinned definition also allows singular uncountable cardinals.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSuppLTSubfield](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L207 "HahnSeries.cardSuppLTSubfield").
