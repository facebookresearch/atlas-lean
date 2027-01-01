/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordMoments.Distribution
public import Domains.Biology.Phylogenetics.FordMoments.Centering
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error bounds for the five centered Ford moments

The normalized insertion identity gives a triangular system. The cherry mean controls the
pitchfork mean and cherry second moment, which in turn bound the mixed moment, then the
pitchfork second moment. At `α = 1` the forcing of the cherry second moment vanishes.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for
  the Ford model", Theoretical Population Biology 149 (2023), 27–38,
  <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850:
  Corollary 4.4, Theorems 4.5–4.6 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.FordMoments

open FordAlphaModel Filter Asymptotics

/-- Mean of a count test depending on the model parameter and the number of leaves. -/
def residual (α : ℝ) (test : ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  mean α n (test α n)

/-- Common order of the errors after subtracting the affine terms of the moments. -/
def decay (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 * (1 - α)))

/-- The finite product giving the exact correction to the affine cherry mean for `n ≥ 3`. -/
def cherryCorrection (α : ℝ) (n : ℕ) : ℝ :=
  offset α * ∏ i ∈ Finset.Ico 3 n, ((i : ℝ) - 2 + α) / (i - α)

private theorem power_step {p α x : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ α) (hd : 0 < x - α) :
    (x - α - p) * x ^ (-p) ≤ (x - α) * (x + 1) ^ (-p) := by
  have hx : 0 < x := by linarith
  have ht : 0 < (x + 1) / x := by positivity
  have hl : Real.log ((x + 1) / x) ≤ 1 / (x - α) := by
    calc Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 := Real.log_le_sub_one_of_pos ht
         _ = 1 / x := by field_simp; ring
         _ ≤ 1 / (x - α) := one_div_le_one_div_of_le hd (by linarith)
  have hs : (x - α - p) / (x - α) ≤ ((x + 1) / x) ^ (-p) := by
    rw [Real.rpow_def_of_pos ht]
    apply le_trans _ (Real.add_one_le_exp _)
    calc (x - α - p) / (x - α) = 1 / (x - α) * (-p) + 1 := by field_simp; ring
         _ ≤ _ := add_le_add_left (mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr hp)) _
  rw [Real.div_rpow (by positivity) hx.le, div_le_div_iff₀ hd (by positivity)] at hs
  exact hs.trans_eq (mul_comm _ _)

-- In the slowest recursion the exponent equals the contraction coefficient and the forcing
-- vanishes. In the other recursions the excess contraction absorbs the forcing.
private theorem recurrence_bound {α p r : ℝ} {f g : ℕ → ℝ} (ha : 0 ≤ α) (hp : 0 ≤ p)
    (hr : p ≤ r) (step : ∀ᶠ n in atTop,
      (n - α) * f (n + 1) = (n - α - r) * f n + g n)
    (forcing : g =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p))
    (border : p = r → ∀ᶠ n in atTop, g n = 0) :
    f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p) := by
  obtain ⟨K, hK, bound⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |g n| ≤ (r - p) * K * (n : ℝ) ^ (-p) := by
    rcases hr.eq_or_lt with he | hl
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [border he] with n hn
      simp [hn]
    obtain ⟨B, hB, hb⟩ := isBigO_iff'.mp forcing
    have hd := sub_pos.mpr hl
    refine ⟨B / (r - p), by positivity, ?_⟩
    filter_upwards [hb] with n hn
    rw [mul_div_cancel₀ _ hd.ne']
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-p))] using hn
  have eventuallyLarge : ∀ᶠ n : ℕ in atTop, α + r < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((step.and bound).and eventuallyLarge)
  have hn : 0 < (N : ℝ) := by linarith [(hN N le_rfl).2]
  let C := max K (|f N| / (N : ℝ) ^ (-p))
  have hKC : K ≤ C := le_max_left _ _
  have hC := hK.trans hKC
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop N] with n h
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-p))]
  induction n, h using Nat.le_induction with
  | base => exact (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ (-p))).mp (le_max_right _ _)
  | succ n h ih =>
    obtain ⟨⟨eq, hg⟩, large⟩ := hN n h
    have hd : 0 < (n : ℝ) - α := by linarith
    have hcoef : 0 ≤ (n : ℝ) - α - r := by linarith
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hd
    calc
      (n - α) * |f (n + 1)| = |(n - α) * f (n + 1)| := by
        rw [abs_mul, abs_of_pos hd]
      _ ≤ |(n - α - r) * f n| + |g n| := by rw [eq]; exact abs_add_le _ _
      _ ≤ (n - α - r) * (C * (n : ℝ) ^ (-p)) + (r - p) * C * (n : ℝ) ^ (-p) := by
        rw [abs_mul, abs_of_nonneg hcoef]
        exact add_le_add (mul_le_mul_of_nonneg_left ih hcoef)
          (hg.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKC (sub_nonneg.mpr hr)) (by positivity)))
      _ = C * ((n - α - p) * (n : ℝ) ^ (-p)) := by ring
      _ ≤ C * ((n - α) * ((n : ℝ) + 1) ^ (-p)) :=
        mul_le_mul_of_nonneg_left (power_step hp ha hd) hC
      _ = _ := by ring

variable {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}

include hα

private theorem step_eq (hn : 2 ≤ n) (test : ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (he : ∀ a c, fourTerms α n a c (test α (n + 1)) = g a c) :
    (n - α) * residual α test (n + 1) = mean α n g := by
  unfold residual
  rw [mean_step hα hn, Nat.cast_succ]
  exact congrArg (mean α n) (funext fun a ↦ funext (he a))

private theorem cherry_rec (hn : 2 ≤ n) :
    (n - α) * residual α cherryTest (n + 1) =
      (n - α - 2 * (1 - α)) * residual α cherryTest n := by
  rw [step_eq hα hn cherryTest ((n - α - 2 * (1 - α)) • cherryTest α n) (cherry_step hα n),
    map_smul]
  rfl

/-- The exact correction follows by iterating the homogeneous cherry recursion from size
three, when there is one cherry. -/
theorem cherry_exact (hn : 3 ≤ n) : residual α cherryTest n = cherryCorrection α n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : residual α cherryTest 2 = 1 - (fordMu α * 2 + offset α) := by
      change (↑(cherryCount initTree) : ℝ) - (fordMu α * (↑(2 : ℕ) : ℝ) + offset α) = _
      simp [initTree, cherryCount]
    have e := cherry_rec hα (n := 2) le_rfl
    rw [h2] at e
    norm_num [cherryCorrection] at e ⊢
    apply mul_left_cancel₀ (by linarith [hα.2] : (2 : ℝ) - α ≠ 0)
    rw [e]
    have hk : 0 < 3 - 2 * α := by linarith [hα.2]
    unfold fordMu offset
    field_simp (disch := first | positivity | linarith)
    ring
  | succ n hn ih =>
    have hd := denominator_pos hα (n := n) (by omega)
    apply mul_left_cancel₀ hd.ne'
    rw [cherry_rec hα (by omega), ih]
    unfold cherryCorrection
    rw [Finset.prod_Ico_succ_top hn]
    field_simp
    ring

omit hα in
private theorem small_forcing {α r : ℝ} (ha : α ∈ Set.Icc (0 : ℝ) 1)
    (hr : 2 * (1 - α) < r) (f g : ℕ → ℝ)
    (eq : ∀ n : ℕ, 2 ≤ n → (n - α) * f (n + 1) = (n - α - r) * f n + g n)
    (hg : g =O[atTop] decay α) : f =O[atTop] decay α := by
  refine recurrence_bound ha.1 (by linarith [ha.2]) hr.le ?_ hg (fun e ↦ (hr.ne e).elim)
  filter_upwards [eventually_ge_atTop 2] with n hn using eq n hn

/-- All five centered tests have expectations of order `n^(-2(1-α))`, including the
endpoint `α = 1` where the bound is constant. -/
theorem centered_bounds :
    (residual α cherryTest =O[atTop] decay α) ∧ (residual α pitchTest =O[atTop] decay α) ∧
    (residual α ccTest =O[atTop] decay α) ∧ (residual α acTest =O[atTop] decay α) ∧
    (residual α aaTest =O[atTop] decay α) := by
  have hc : residual α cherryTest =O[atTop] decay α := by
    refine recurrence_bound (g := fun _ ↦ 0) (r := 2 * (1 - α)) hα.1 (by linarith [hα.2])
      le_rfl ?_ (IsBigO.of_bound 0 (by simp)) (fun _ ↦ by simp)
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [cherry_rec hα hn, add_zero]
  have ha : residual α pitchTest =O[atTop] decay α := by
    refine small_forcing (r := 3 - 2 * α) hα (by linarith) _ _ ?_ (hc.const_mul_left (2 - α))
    intro n hn
    rw [step_eq hα hn pitchTest ((n - α - (3 - 2 * α)) • pitchTest α n +
      (2 - α) • cherryTest α n) (pitch_step hα n), map_add, map_smul, map_smul]
    rfl
  have hcc : residual α ccTest =O[atTop] decay α := by
    let w := 2 * (1 - α) * (1 - 2 * fordMu α)
    refine recurrence_bound (r := 4 * (1 - α)) hα.1 (by linarith [hα.2])
      (by linarith [hα.2]) ?_ (hc.const_mul_left (-w)) ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [step_eq hα hn ccTest ((n - α - 4 * (1 - α)) • ccTest α n - w • cherryTest α n)
        (cc_step hα n), map_sub, map_smul, map_smul, neg_mul, ← sub_eq_add_neg]
      rfl
    · intro e
      have h : α = 1 := by linarith
      simp [w, h]
  have hac : residual α acTest =O[atTop] decay α := by
    let u := 2 * (1 - α) * fordNu α - (2 - α) * fordMu α
    let v := (3 - 2 * α) * fordMu α - (1 - α)
    refine small_forcing (r := 5 - 4 * α) hα (by linarith [hα.2]) _ _ ?_
      (((hcc.const_mul_left (2 - α)).add (hc.const_mul_left u)).add (ha.const_mul_left v))
    intro n hn
    rw [step_eq hα hn acTest ((n - α - (5 - 4 * α)) • acTest α n +
      (2 - α) • ccTest α n + u • cherryTest α n + v • pitchTest α n) (ac_step hα n)]
    simp only [map_add, map_smul, smul_eq_mul, residual, add_assoc]
  refine ⟨hc, ha, hcc, hac, ?_⟩
  let u := (2 - α) * (1 - 2 * fordNu α)
  let v := 2 * (3 - 2 * α) * fordNu α - 1
  refine small_forcing (r := 2 * (3 - 2 * α)) hα (by linarith [hα.2]) _ _ ?_
    (((hac.const_mul_left (2 * (2 - α))).add (hc.const_mul_left u)).add (ha.const_mul_left v))
  intro n hn
  rw [step_eq hα hn aaTest ((n - α - 2 * (3 - 2 * α)) • aaTest α n +
    (2 * (2 - α)) • acTest α n + u • cherryTest α n + v • pitchTest α n) (aa_step hα n)]
  simp only [map_add, map_smul, smul_eq_mul, residual, add_assoc]

end Domains.Biology.Phylogenetics.FordMoments
