/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InverseComplex
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Fractions

/-!
# Translating chains into the inverse positive monoid

A common positive target of the support translates a whole chain into the
inverse monoid. Thus to fill cycles in the group complex it suffices to fill
cycles whose vertices are all inverses of positive words.
-/

@[expose] public section

namespace ThompsonCubical

open ThompsonPL

/-- All group-ring coefficients of the chain are supported on inverses of positive words. -/
def InInverseCone {n : ℕ} (c : Chains n) : Prop :=
  ∀ σ g, (c σ).coeff g ≠ 0 → ∃ u, g = (ofPositive u)⁻¹

/-- Left translate all vertices of a chain by the same group element. -/
noncomputable def translate {n : ℕ} (w : splitGroup) (c : Chains n) : Chains n :=
  MonoidAlgebra.of ℤ splitGroup w • c

private theorem translate_coeff {n : ℕ} (w : splitGroup) (c : Chains n) (σ : Label n)
    (g : splitGroup) : ((translate w c) σ).coeff g = (c σ).coeff (w⁻¹ * g) := by
  change (MonoidAlgebra.single w (1 : ℤ) * c σ).coeff g = _
  simp

/-- Every finite chain is a single left translate of an inverse-monoid-supported chain. -/
theorem exists_translate {n : ℕ} (c : Chains n) :
    ∃ w y, InInverseCone y ∧ c = translate w y := by
  classical
  let s := c.support.biUnion fun σ ↦ (c σ).coeff.support
  obtain ⟨w, hw⟩ := finite_commonTarget s
  refine ⟨w, translate w⁻¹ c, ?_, ?_⟩
  · intro σ g hg
    rw [translate_coeff, inv_inv] at hg
    have hσ : σ ∈ c.support := Finsupp.mem_support_iff.mpr (by
      intro e
      simp [e] at hg)
    obtain ⟨u, hu⟩ := hw (w * g) (Finset.mem_biUnion.mpr ⟨σ, hσ, Finsupp.mem_support_iff.mpr hg⟩)
    refine ⟨u, eq_inv_of_mul_eq_one_left ?_⟩
    exact mul_left_cancel (show w * (g * ofPositive u) = w * 1 by simpa [mul_assoc] using hu)
  · simp only [translate, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

/-- Left translation commutes with the group-ring linear cubical boundary. -/
theorem boundary_translate {n : ℕ} (w : splitGroup) (c : Chains (n + 1)) :
    boundary n (translate w c) = translate w (boundary n c) := (boundary n).map_smul _ _

/-- To fill every positive-degree cycle, it suffices to fill inverse-monoid-supported cycles. -/
theorem fill_of_inverseCone {n : ℕ} (fill : ∀ y : Chains (n + 1), InInverseCone y →
    boundary n y = 0 → ∃ x, boundary (n + 1) x = y) (c : Chains (n + 1)) (hc : boundary n c = 0) :
    ∃ x, boundary (n + 1) x = c := by
  obtain ⟨w, y, hy, rfl⟩ := exists_translate c
  rw [boundary_translate] at hc
  have he := congrArg (translate w⁻¹) hc
  simp only [translate, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, smul_zero] at he
  obtain ⟨x, hx⟩ := fill y hy he
  exact ⟨translate w x, by rw [boundary_translate, hx]⟩

end ThompsonCubical
