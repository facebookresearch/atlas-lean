/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Weighted envy-freeness up to one good

The weighted envy-freeness up to one good predicate `IsWEF1`, and its agreement with EF1
(`isWEF1_iff_isEF1_of_equal_entitlements`) when all entitlements are equal and strictly
positive.

## References

M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in
Indivisible Item Allocation*, ACM Transactions on Economics and Computation 9(3) (2021);
AAMAS 2020; arXiv:1909.10502.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- Weighted envy-freeness up to one good for additive valuations: entitlements are strictly
positive, and for every nonempty compared bundle, removing some good from that bundle
eliminates weighted envy. Both bundle values use the comparing agent's valuation. -/
def IsWEF1 {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι) : Prop :=
  (∀ i, 0 < w i) ∧
    ∀ i j, (bundle A j).Nonempty →
      ∃ g ∈ bundle A j,
        bundleValue v i ((bundle A j).erase g) / w j ≤ value v A i / w i

/-- For finite agents and finite indivisible goods with additive real valuations (no nonnegativity
assumption is needed), weighted envy-freeness up to one good coincides with envy-freeness up to one
good when all entitlements are equal and strictly positive. The common entitlement need not be one.
An allocation assigns each good to exactly one agent.

Chakraborty, Igarashi, Suksompong, and Zick work with nonnegative valuations; the equivalence for
arbitrary real valuations is derived here.

Source: M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick,
*Weighted Envy-Freeness in Indivisible Item Allocation*, ACM Transactions on Economics and
Computation 9(3) (2021); AAMAS 2020; arXiv:1909.10502. -/
public theorem isWEF1_iff_isEF1_of_equal_entitlements
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι)
    (hw : ∀ i, 0 < w i)
    (h_equal : ∀ i j, w i = w j) :
    IsWEF1 v w A ↔ IsEF1 v A
    := by
  constructor
  · rintro ⟨-, hWEF1⟩ i j hne
    obtain ⟨g, hmem, hle⟩ := hWEF1 i j hne
    refine ⟨g, hmem, ?_⟩
    rw [h_equal j i] at hle
    exact (div_le_div_iff_of_pos_right (hw i)).mp hle
  · intro hEF1
    refine ⟨hw, fun i j hne => ?_⟩
    obtain ⟨g, hmem, hle⟩ := hEF1 i j hne
    refine ⟨g, hmem, ?_⟩
    rw [h_equal j i]
    exact (div_le_div_iff_of_pos_right (hw i)).mpr hle

end MathlibExt.GameTheory.FairDivision.Indivisible

end
