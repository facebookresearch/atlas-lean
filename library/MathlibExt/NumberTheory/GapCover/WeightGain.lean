/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ShiftParameters
import Mathlib.Tactic

/-!
# Arbitrarily large gain in the distinguished model

Choose the number of scales first, then the small-prime cutoff, and finally
the truncation bound. There are twice as many shifts each time one scale is
added. The ordinary cost per shift grows only linearly in the scale count,
while the mass from a missing root gains its square.
-/

open Finset Real Filter
open Nat.SquareInterval (density density_pos)

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {m k w R : ℕ} {A b C D G : ℝ}

private lemma scale_budget (hD : 1 ≤ D) (hm : 0 < m) (hk : k = 2 ^ m)
    (hb : 0 < b) (h : log R = 100 * k * m * D ^ 2 * b) :
    2 ^ m * b ≤ log R ∧ k * (4 * m * D ^ 2 * b) + 2 * D * (2 : ℝ) ^ m * b ≤ log R / 8 := by
  have hk' : 0 < k := hk.symm ▸ (by positivity : 0 < 2 ^ m)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk'' : (2 : ℝ) ^ m = k := by exact_mod_cast hk.symm
  have h₁ : D ≤ (m : ℝ) * D ^ 2 :=
    le_trans (by nlinarith : D ≤ D ^ 2) (le_mul_of_one_le_left (sq_nonneg _) hm')
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (k : ℝ) * b)
  have h₃ := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (k : ℝ) * b)
  rw [h, hk'']
  constructor <;> linarith [show 0 ≤ (k : ℝ) * b by positivity]

private lemma scale_gain (hG : 0 < G) (hC : 8 ≤ C) (hD : 1 ≤ D)
    (hbig : 1600 * G * C * D ^ 3 ≤ m) (hm : 0 < m) (hk : 0 < k) (hb : 0 < b)
    (hA : A = b / (2 * C * primeExp w)) (hT : log R = 100 * k * m * D ^ 2 * b) :
    G * log R * density w * (8 * D * A) ≤ k * ((m : ℝ) * A) ^ 2 := by
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  have hp : 0 < primeExp w := exp_pos _
  have ha : 0 < A := by rw [hA]; positivity
  rw [hT]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (unitDensity_le w) (by positivity :
      0 ≤ G * (100 * k * m * D ^ 2 * b))) (by positivity : 0 ≤ 8 * D * A)) ?_
  rw [hA]
  field_simp
  linarith

/-- A mixture of `k` shifts with nonnegative coefficients whose sum squared is at most `R`,
ordinary mass at least one, and the same positive distinguished mass `M` at each shift. Its
distinguished cost is at most `M log R / 8` at each shift and `k M` dominates the ordinary
mass times `G log R` times the primorial unit density. -/
public structure GainData (w R k : ℕ) {L : Type} [Fintype L] (a : L → ℝ)
    (U : L → gapPrimes w R → Finset (Fin k)) (G M : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ a t
  total : (∑ t, a t) ^ 2 ≤ R
  ordinary : 1 ≤ mixMass (fun i => i.val) a U ∅
  pos : 0 < M
  mass : ∀ j, mixMass (fun i => i.val) a U {j} = M
  cost : ∀ j, mixCost (fun i => i.val) a U {j} ≤ M * log R / 8
  gain : G * log R * density w * mixMass (fun i => i.val) a U ∅ ≤ k * M

private lemma gain_data (H : LevelBounds (fun i : gapPrimes w R => i.val) m b A D)
    (hA : 1 ≤ A) (hG : 0 < G) (hk : 0 < k) (hR : 1 < R)
    (hcost : k * (4 * m * D ^ 2 * b) + 2 * D * (2 : ℝ) ^ m * b ≤ log R / 8)
    (hg : G * log R * density w * (8 * D * A) ≤ k * ((m : ℝ) * A) ^ 2)
    (ht : (∑ t : Fin k → Fin m, scaleCoeff levelWeight t) ^ 2 ≤ R) :
    ∃ M : ℝ, GainData w R k (scaleCoeff levelWeight)
      (active (fun i => i.val) (level b : Fin m → ℝ)) G M := by
  let X (d : Bool) := ∑ t, scaleWeight (fun i : gapPrimes w R => i.val)
    (level b : Fin m → ℝ) levelWeight d t
  have h₁ : 1 ≤ X false := hA.trans (ordinary_mass H).1
  have h₂ : 0 < X true := by
    have hm := H.count
    have ha := H.base
    exact lt_of_lt_of_le (by positivity) (missing_mass H)
  have h₃ : 0 < X false := zero_lt_one.trans_le h₁
  refine ⟨X true * X false ^ (k - 1), fun t => ?_, ht, ?_, by positivity, fun j => ?_,
    fun j => ?_, ?_⟩
  · unfold scaleCoeff levelWeight
    positivity
  · rw [mixMass_eq_prod]
    simpa [X] using one_le_pow₀ (n := k) h₁
  · exact mixMass_singleton _ _ _ _
  · have hc := level_cost_le H j hcost
    dsimp only at hc
    rw [mixMass_singleton] at hc
    exact hc
  · have he : mixMass (fun i : gapPrimes w R => i.val) (scaleCoeff (k := k) levelWeight)
        (active (fun i => i.val) (level b : Fin m → ℝ)) ∅ =
        X false ^ k := by simp [mixMass_eq_prod, X]
    have he' : X false ^ k = X false * X false ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [he, he', ← mul_assoc, ← mul_assoc (k : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hl : 0 < log R := log_pos (by exact_mod_cast hR)
    have hu := density_pos w
    exact (mul_le_mul_of_nonneg_left (ordinary_mass H).2 (by positivity)).trans
      (hg.trans (mul_le_mul_of_nonneg_left (missing_mass H) (by positivity)))

/-- For each `G > 0` there exist a positive number `m` of scales and a positive number `k` of
shifts such that for every sufficiently large `w` and then every sufficiently large `R`, the
primorial offsets satisfy `ShiftData` on the primes in `(w,R]`. There exist active sets `U`
for each scale vector and prime and a mass `M` satisfying `GainData` with coefficients
`scaleCoeff levelWeight` and gain `G`. -/
public theorem weight_gain (hG : 0 < G) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ R : ℕ in atTop,
      ShiftData (fun p : gapPrimes w R => p.val) R (offsets w k) ∧
      ∃ (U : (Fin k → Fin m) → gapPrimes w R → Finset (Fin k)) (M : ℝ),
        GainData w R k (scaleCoeff levelWeight) U G M := by
  obtain ⟨C, hC, hp⟩ := prime_moments
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  let D := 2 * C ^ 2
  have hD : 1 ≤ D := by unfold D; nlinarith
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1600 * G * C * D ^ 3)
  have hm' : 0 < m := by exact_mod_cast (show (0 : ℝ) < m from lt_trans (by positivity) hm)
  let k := 2 ^ m
  have hk : 0 < k := by unfold k; positivity
  refine ⟨m, k, hm', hk, ?_⟩
  filter_upwards [eventually_shiftData hk, eventually_ge_atTop N] with w hw hwN
  let B := 100 * (k : ℝ) * m * D ^ 2
  have hB : 0 < B := by unfold B; positivity
  let b := fun R : ℕ => log R / B
  have hb : Tendsto b atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const hB
  filter_upwards [eventually_gt_atTop 1, hb.eventually (eventually_ge_atTop 2),
    (tendsto_exp_atTop.comp hb).eventually (eventually_ge_atTop (w : ℝ)),
    hb.eventually (eventually_ge_atTop (2 * C * primeExp w)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop
      ((∑ t : Fin k → Fin m, scaleCoeff levelWeight t) ^ 2))] with R hR hbR h₁ h₂ h₃
  have he : log R = 100 * k * m * D ^ 2 * b R := (mul_div_cancel₀ _ hB.ne').symm
  have hb' : 0 < b R := lt_of_lt_of_le (by norm_num) hbR
  have hq := scale_budget hD hm' (show k = 2 ^ m from rfl) hb' he
  have H := prime_level_bounds hC (w := w)
    (fun n hn => ⟨(hN n (hwN.trans hn)).1,
      (hN n (hwN.trans hn)).2.1.trans (hN n (hwN.trans hn)).2.2⟩)
    hbR h₁ hm' (by omega : 0 < R) hq.1
  have hew : 0 < primeExp w := exp_pos _
  have hA : 1 ≤ b R / (2 * C * primeExp w) := (one_le_div (by positivity)).mpr h₂
  exact ⟨hw R hR, _, gain_data H hA hG hk hR hq.2
    (scale_gain (w := w) hG hC hD hm.le hm' hk hb' rfl he) h₃⟩

end

end MathlibExt.NumberTheory.GapCover
