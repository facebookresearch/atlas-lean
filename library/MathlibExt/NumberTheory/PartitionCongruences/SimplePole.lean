/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.FrickeFactors
import Mathlib.Tactic

/-!
# The missing pole order at eleven

Subtracting a suitable Eisenstein series reduces the two weight-two
limits to the common limit criterion. Applying this to a weight-zero
function times the eta product rules out a nonzero simple-pole term.
-/

open Function UpperHalfPlane PowerSeries ModularForm MetaMathlibExt Filter CongruenceSubgroup
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Manifold Topology MatrixGroups

namespace MathlibExt.PartitionCongruences

/-- The Fourier expansion of the weight-two Eisenstein difference at nonzero level, from
`ModularForm.hasSum_eisensteinTwoCoeff_mul_cexp_pow`. -/
public theorem eisenstein_expansion (p : ℕ) [NeZero p] :
    HasQSeries (PowerSeries.mk (fun n ↦ (eisensteinTwoCoeff p n : ℂ)))
      ⇑(eisensteinTwoGamma0 p) := by
  intro z
  rw [eisensteinTwoGamma0_apply]
  simpa [Periodic.qParam] using hasSum_eisensteinTwoCoeff_mul_cexp_pow p z

/-- The Fourier expansion of the level eleven eta product after dividing
out its leading power of the Fourier parameter. -/
public theorem regular_product :
    HasQSeries ((pentagonalSeries ℂ) ^ 2 * (expand 11 (by decide) (pentagonalSeries ℂ)) ^ 2)
      (Eta.product / seriesParam) := by
  apply HasQSeries.unshift 1
  have he : seriesParam * (Eta.product / seriesParam) = Eta.product := by
    funext z
    exact mul_div_cancel₀ _ (Periodic.qParam_ne_zero _)
  rw [pow_one, pow_one, he]
  exact product_expansion

private theorem weight_two_limits {f : ℍ → ℂ} {b : ℂ}
    (hg : ∀ γ ∈ Gamma0 11, f ∣[(2 : ℤ)] γ = f) (hd : MDiff f)
    (hi : Tendsto f atImInfty (𝓝 0))
    (ho : Tendsto (fun z : ℍ ↦ f (frickeArg 11 z) / (11 * (z : ℂ)) ^ 2)
      atImInfty (𝓝 b)) : b = 0 := by
  let c := 11 * b / 120
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hl : Tendsto (⇑(eisensteinTwoGamma0 11)) atImInfty (𝓝 10) := by
    convert (eisenstein_expansion 11).limit using 2
    norm_num [← coeff_zero_eq_constantCoeff_apply, eisensteinTwoCoeff_zero]
  have hz : 0 + c * 10 = 0 := by
    apply common_limit (p := 11) (f := f + c • ⇑(eisensteinTwoGamma0 11)) _
      (hd.add ((ModularFormClass.holo _).const_smul c)) (hi.add (hl.const_mul c))
    · rw [show 0 + c * 10 = b + (-c / 11) * 10 by dsimp [c]; ring]
      refine (ho.add (hl.const_mul (-c / 11))).congr' (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eisenstein_fricke]
      push_cast
      have he := z.ne_zero
      field_simp
    · intro γ hγ
      have hs : ⇑(eisensteinTwoGamma0 11) ∣[(2 : ℤ)] γ = ⇑(eisensteinTwoGamma0 11) :=
        SlashInvariantFormClass.slash_action_eq _ _ (Subgroup.mem_map_of_mem _ hγ)
      rw [SlashAction.add_slash, hg γ hγ]
      congr 1
      funext z
      rw [SL_slash_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
        ← SL_slash_apply, hs]
  dsimp [c] at hz
  linear_combination 12 / 11 * hz

/-- For a holomorphic `Γ₀(11)`-invariant function tending to zero at
infinity, any finite limit of `q(z) f(-1/(11z))` at infinity is zero. -/
public theorem simple_limit {f : ℍ → ℂ} {b : ℂ}
    (hg : ∀ γ ∈ Gamma0 11, ∀ z : ℍ, f (γ • z) = f z) (hd : MDiff f)
    (hi : Tendsto f atImInfty (𝓝 0))
    (ho : Tendsto (fun z ↦ seriesParam z * f (frickeArg 11 z)) atImInfty (𝓝 b)) : b = 0 := by
  have hr : Tendsto (Eta.product / seriesParam) atImInfty (𝓝 1) := by
    simpa [euler_lead] using regular_product.limit
  have hz : b * 1 * (-1 / 11) = 0 := by
    apply weight_two_limits (f := f * Eta.product) _ (hd.mul Eta.product_md)
      (by simpa using! hi.mul product_expansion.limit)
    · refine ((ho.mul hr).mul_const (-1 / 11)).congr' (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.div_apply, Pi.mul_apply, Eta.product_fricke]
      have he := z.ne_zero
      have hq : seriesParam z ≠ 0 := Periodic.qParam_ne_zero _
      field_simp
    · intro γ hγ
      funext z
      rw [SL_slash_apply, Pi.mul_apply, hg γ hγ, mul_assoc, ← SL_slash_apply,
        Eta.product_slash γ hγ]
      rfl
  simpa using hz

end MathlibExt.PartitionCongruences
