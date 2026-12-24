/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Physics.LangevinOrientationPolarization

/-!
# Weak- and strong-force limits of the freely jointed chain

At small force, the mean extension follows a linear spring law with a cubic remainder.
For a nonempty chain the inverse law has a remainder cubic in the extension. At large positive
reduced force `φ`, the Langevin function differs from `1 - 1/φ` by `o(1/φ)`.

## References

* [W. Kuhn and F. Grün, *Beziehungen zwischen elastischen Konstanten und Dehnungsdoppelbrechung
  hochelastischer Stoffe* (pp. 248–271)][kuhn1942beziehungen] (not read; unverified).
* [A. Tokmakoff, *Concepts in Biophysical Chemistry* (§9.3)][tokmakoffBiophysicalChemistry].
-/

namespace WantedExt.Biology.Biophysics.FreelyJointedChainWanted

open Asymptotics Filter Topology

-- The dimensionless function is the same one that describes dipole orientation.
private lemma langevin_weak : (fun x => langevin x - x / 3) =O[𝓝 0] (fun x => x ^ 3) := by
  obtain ⟨_, ⟨_, _, _, _, h⟩, _⟩ := MathlibExt.Physics.langevin_orientation_polarization
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  exact h

-- For positive x the error is exp (-x) / sinh x, and sinh x is at least x.
private lemma langevin_strong :
    (fun x => langevin x - (1 - 1 / x)) =o[atTop] (fun x => 1 / x) := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hc] with x hx hexp
  have hs := Real.sinh_pos_iff.mpr hx
  have herr : langevin x - (1 - 1 / x) = Real.exp (-x) / Real.sinh x := by
    rw [langevin, ite_eq_right hx.ne', ← Real.cosh_sub_sinh, sub_div, div_self hs.ne']
    ring
  change ‖langevin x - (1 - 1 / x)‖ ≤ c * ‖1 / x‖
  rw [herr, Real.norm_of_nonneg (div_pos (Real.exp_pos _) hs).le,
    Real.norm_of_nonneg (one_div_pos.mpr hx).le, ← mul_div_assoc, mul_one]
  exact div_le_div₀ hc.le hexp hx (Real.self_le_sinh_iff.mpr hx.le)

-- A nonzero linear response makes force and extension comparable near zero.
private lemma inverse_cubic {r : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : (fun f => r f - a * f) =O[𝓝 0] (fun f => f ^ 3)) :
    (fun f => f - r f / a) =O[𝓝 0] (fun f => r f ^ 3) := by
  have hscale := isBigO_self_const_mul ha (fun f : ℝ => f) (𝓝 0)
  have heq : r ~[𝓝 0] (fun f => a * f) :=
    (h.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 3))).trans_isBigO hscale
  have hinv := (h.const_mul_left (-a⁻¹)).trans ((hscale.trans heq.isBigO_symm).pow 3)
  apply hinv.congr_left
  intro f
  field_simp [ha]
  ring

/-- **Weak- and strong-force limits** (Tokmakoff, Section 9.3). As `φ → 0`,
`L(φ) - φ/3 = O(φ³)`, hence (for `k_B, T, ℓ > 0`, `n : ℕ` and a unit vector `e`)
`⟨r⟩(f) - n ℓ² f / (3 k_B T) = O(f³)` as `f → 0`, and if moreover `n > 0`, the inverse spring
law `f - 3 k_B T ⟨r⟩(f) / (n ℓ²) = O(⟨r⟩(f)³)` as `f → 0`. As `φ → ∞`,
`L(φ) - (1 - 1/φ) = o(1/φ)`.

Source: Kuhn and Grün (1942); Tokmakoff, Section 9.3. -/
public theorem langevin_asymptotics (n : ℕ) (kB T ℓ : ℝ) (hkB : 0 < kB) (hT : 0 < T)
    (hℓ : 0 < ℓ) (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    (fun φ => langevin φ - φ / 3) =O[𝓝 0] (fun φ => φ ^ 3) ∧
      (fun f => meanExtension n kB T ℓ e f - n * ℓ ^ 2 * f / (3 * kB * T)) =O[𝓝 0]
        (fun f => f ^ 3) ∧
      (0 < n → (fun f => f - 3 * kB * T * meanExtension n kB T ℓ e f / (n * ℓ ^ 2)) =O[𝓝 0]
        (fun f => meanExtension n kB T ℓ e f ^ 3)) ∧
      (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) := by
  let b := ℓ / (kB * T)
  let a := n * ℓ ^ 2 / (3 * kB * T)
  have hb : Tendsto (fun f : ℝ => b * f) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id).tendsto (0 : ℝ)
  have hforward : (fun f => meanExtension n kB T ℓ e f - a * f) =O[𝓝 0]
      (fun f => f ^ 3) := by
    have h := (langevin_weak.comp_tendsto hb).const_mul_left (n * ℓ)
    apply (h.trans ((isBigO_const_mul_self b (fun f : ℝ => f) (𝓝 0)).pow 3)).congr_left
    intro f
    dsimp only [Function.comp_apply]
    rw [(partitionFunction_and_meanExtension n kB T ℓ hkB hT hℓ e he f).2.2,
      show f * ℓ / (kB * T) = b * f by dsimp [b]; ring]
    dsimp [a, b]
    ring
  refine ⟨langevin_weak, ?_, ?_, langevin_strong⟩
  · simpa only [a, div_mul_eq_mul_div] using hforward
  · intro hn
    have ha : 0 < a := by dsimp [a]; positivity
    apply (inverse_cubic ha.ne' hforward).congr_left
    intro f
    dsimp [a]
    rw [div_div_eq_mul_div]
    ring

end WantedExt.Biology.Biophysics.FreelyJointedChainWanted
