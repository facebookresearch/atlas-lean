/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern021
public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern101
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentClass211
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderDiagonal
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Weak ascent sequences and the generating function of the Catalan numbers

* `paths_010_021_eq_011`: for every length there are as many weak ascent sequences that avoid `010`,
  `021`, `100`, `101`, `102`, `110`, `120`, `201` and `210` as ones that avoid `011`, `101`, `110`
  and `201`.
* `paths_021_120_eq_101`: the same for the patterns `021`, `120`, `201`, `210` and the patterns
  `101`, `102`, `110`, `201`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open PowerSeries

-- The numbers `asc n j` are the coefficients of the powers of a series, that of the Catalan
-- numbers.
private theorem gf_asc : ∃ C : ℚ⟦X⟧, C = 1 + X * C ^ 2 ∧
    ∀ j, gf (fun n => asc n j) = C ^ (j + 1) := by
  let A (j : ℕ) : ℚ⟦X⟧ := gf fun n => asc n j
  have hA (j : ℕ) : A j = 1 + X * ∑ i ∈ Finset.range (j + 1), A (i + 1) := by
    rw [← gf_sum]
    exact gf_eq rfl fun n => rfl
  have h1 := hA 0
  rw [Finset.sum_range_one] at h1
  have hm (j : ℕ) : A (j + 1) = A j * A 0 := by
    refine sub_eq_zero.mp (eq_zero_of_dvd (d := fun j => A (j + 1) - A j * A 0)
      (fun n ih j => ?_) j)
    have h : A (j + 1) - A j * A 0 =
        X * ∑ i ∈ Finset.range (j + 1), (A (i + 1 + 1) - A (i + 1) * A 0) := by
      have h2 := hA (j + 1)
      rw [Finset.sum_range_succ'] at h2
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination h2 - A 0 * hA j - h1
    rw [h, pow_succ']
    exact mul_dvd_mul_left X (Finset.dvd_sum fun i _ => ih _)
  refine ⟨A 0, ?_, fun j => ?_⟩
  · linear_combination h1 + X * hm 0
  · induction j with
    | zero => exact (pow_one _).symm
    | succ j ih => exact (hm j).trans (by rw [show A j = A 0 ^ (j + 1) from ih, ← pow_succ])

private theorem sum_powers {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (j : ℕ) :
    X * C * ∑ i ∈ Finset.range j, C ^ (i + 1) = C ^ j - 1 := by
  simp only [pow_succ, ← Finset.sum_mul]
  linear_combination geom_sum_mul C j - (∑ i ∈ Finset.range j, C ^ i) * hC

/-! ### The patterns `021`, `120`, `201` and `210` -/

section

local notation "F₀" => forbid [21, 120, 201, 210]

private theorem zeros021_series : ∃ C : ℚ⟦X⟧, C = 1 + X * C ^ 2 ∧
    ∃ m, m * (2 - C + X * C) = 2 * C - 1 ∧
      C * (1 - X) * (gf fun n => zeros021 F₀ n 1) = C * (1 - X) * (m * C) + C - m := by
  obtain ⟨C, hC, hasc⟩ := gf_asc
  let E (j : ℕ) : ℚ⟦X⟧ := gf fun n => zeros021 F₀ n j
  let M (j : ℕ) : ℚ⟦X⟧ := gf fun n => open021 F₀ n true false true false j
  let W (j : ℕ) : ℚ⟦X⟧ := gf fun n => open021 F₀ n true false true true j
  have hN (j : ℕ) : 1 + X * ∑ i ∈ Finset.range j, gf (fun n => asc n (i + 1)) = C ^ j := by
    simp only [hasc]
    have h : ∑ i ∈ Finset.range j, C ^ (i + 1 + 1) = C * ∑ i ∈ Finset.range j, C ^ (i + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pow_succ' _ _
    rw [h]
    linear_combination sum_powers hC j
  have hF := open021_false (F := F₀) (by simp)
  have hE (j : ℕ) : E j = 1 + X * (E (j + 1) + ∑ i ∈ Finset.range j, M (i + 1)) := by
    rw [← gf_sum, ← gf_add]
    exact gf_eq rfl fun n => by simp [zeros021]
  have hM (j : ℕ) : M j = C ^ j + X * (W j + M (j + 1)) := by
    have h : M j = 1 + X * (W j + M (j + 1) + ∑ i ∈ Finset.range j, gf fun n => asc n (i + 1)) := by
      rw [← gf_sum, ← gf_add, ← gf_add]
      exact gf_eq rfl fun n => by simp [open021, hF]
    linear_combination h + hN j
  have hW (j : ℕ) : W j = C ^ j + X * (W (j + 1) + M (j + 1)) := by
    have h : W j = 1 + X * (W (j + 1) + M (j + 1) +
        ∑ i ∈ Finset.range j, gf fun n => asc n (i + 1)) := by
      rw [← gf_sum, ← gf_add, ← gf_add]
      exact gf_eq rfl fun n => by simp [open021, hF]
    linear_combination h + hN j
  have hMW := eq_zero_of_dvd (d := fun i : Bool × ℕ =>
      if i.1 then M i.2 - M 0 * C ^ i.2 else W i.2 - W 0 * C ^ i.2) (fun n ih i => by
    have ihM (j : ℕ) : X ^ n ∣ M j - M 0 * C ^ j := by simpa using ih (true, j)
    have ihW (j : ℕ) : X ^ n ∣ W j - W 0 * C ^ j := by simpa using ih (false, j)
    have h0 := hM 0
    have h1 := hW 0
    obtain ⟨_ | _, j⟩ := i
    · have h : W j - W 0 * C ^ j = X * ((W (j + 1) - W 0 * C ^ (j + 1)) -
          C ^ j * (W 1 - W 0 * C ^ 1) + ((M (j + 1) - M 0 * C ^ (j + 1)) -
            C ^ j * (M 1 - M 0 * C ^ 1))) := by
        linear_combination hW j - C ^ j * h1
      simp only [Bool.false_eq_true, ite_false]
      rw [h, pow_succ']
      exact mul_dvd_mul_left X (dvd_add (dvd_sub (ihW _) ((ihW 1).mul_left _))
        (dvd_sub (ihM _) ((ihM 1).mul_left _)))
    · have h : M j - M 0 * C ^ j = X * ((W j - W 0 * C ^ j) + ((M (j + 1) - M 0 * C ^ (j + 1)) -
            C ^ j * (M 1 - M 0 * C ^ 1))) := by
        linear_combination hM j - C ^ j * h0
      simp only [ite_true]
      rw [h, pow_succ']
      exact mul_dvd_mul_left X (dvd_add (ihW _) (dvd_sub (ihM _) ((ihM 1).mul_left _))))
  have hM' (j : ℕ) : M j = M 0 * C ^ j := sub_eq_zero.mp (by simpa using hMW (true, j))
  have hW' (j : ℕ) : W j = W 0 * C ^ j := sub_eq_zero.mp (by simpa using hMW (false, j))
  refine ⟨C, hC, M 0, ?_, ?_⟩
  · have h0 := hM 0
    have h1 := hW 0
    rw [hM' 1] at h0 h1
    rw [hW' 1] at h1
    generalize M 0 = m at *
    generalize W 0 = w at *
    linear_combination (C * h0 - m * hC) + X * C * (C * h1 - w * hC) - m * (1 + X * C) * hC - hC
  · have h := eq_zero_of_dvd (d := fun j =>
        C * (1 - X) * E j - C * (1 - X) * (M 0 * C ^ j) - C + M 0) (fun n ih j => by
      have h : C * (1 - X) * E j - C * (1 - X) * (M 0 * C ^ j) - C + M 0 =
          X * (C * (1 - X) * E (j + 1) - C * (1 - X) * (M 0 * C ^ (j + 1)) - C + M 0) := by
        have h1 := hE j
        have h2 : ∑ i ∈ Finset.range j, M (i + 1) = M 0 * ∑ i ∈ Finset.range j, C ^ (i + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hM' _
        rw [h2] at h1
        linear_combination C * (1 - X) * h1 + (1 - X) * M 0 * sum_powers hC j -
          (1 - X) * M 0 * C ^ j * hC
      rw [h, pow_succ']
      exact mul_dvd_mul_left X (ih _)) 1
    linear_combination h

end

public theorem paths_021_120_eq_101 (n : ℕ) :
    paths (forbid [21, 120, 201, 210]) n start = paths (forbid [101, 102, 110, 201]) n start := by
  rw [paths_start_zeros021 rfl rfl rfl rfl]
  obtain ⟨C, hC, m, hm, hE⟩ := zeros021_series
  have hP : AscentProfile.flagsOf {[1, 0, 1], [1, 0, 2], [1, 1, 0], [2, 0, 1]} =
      forbid [101, 102, 110, 201] := by decide
  have hsub : ({[1, 0, 1], [1, 0, 2], [1, 1, 0], [2, 0, 1]} : Finset (List ℕ)) ⊆
      lengthThreePatterns := by decide
  have hC0 : constantCoeff C = 1 := by simpa using congrArg constantCoeff hC
  have h1 := weakAscent_class211_generatingFunction (1 - 2 * X * C)
    (by linear_combination (-4 * X) * hC) (by simp)
  have h2 : (PowerSeries.mk fun n : ℕ =>
      ((weakAscentAvoiders {[1, 0, 1], [1, 0, 2], [1, 1, 0], [2, 0, 1]} n).ncard : ℚ)) =
        1 + X * gf fun n => paths (forbid [101, 102, 110, 201]) n start := by
    ext n
    cases n with
    | zero => simp [ncard_weakAscentAvoiders_zero hsub]
    | succ n => simp [gf, coeff_succ_X_mul, coeff_one, ncard_weakAscentAvoiders hsub, hP]
  rw [h2] at h1
  refine congrFun (gf_injective (a₁ := fun n => zeros021 (forbid [21, 120, 201, 210]) n 1)
    (a₂ := fun n => paths (forbid [101, 102, 110, 201]) n start) (sub_eq_zero.mp ?_)) n
  generalize (gf fun n => zeros021 (forbid [21, 120, 201, 210]) n 1) = E at *
  generalize (gf fun n => paths (forbid [101, 102, 110, 201]) n start) = a at *
  have h3 : C * ((1 + X * E) * (2 * (1 - X) * (1 - 4 * X - X ^ 2)) -
      ((2 - 3 * X - X ^ 2) * (1 - 2 * X * C) - X - X ^ 2)) = 0 := by
    linear_combination 2 * (1 - 4 * X - X ^ 2) * X * hE + (-2*X^4*C^3 + 4*X^3*C^3 + 6*X^3*C^2 -
      2*X^3*C - 2*X^2*C^3 - 8*X^2*C^2 + 2*X^2*C + 6*X^2 + 2*X*C^2 - 2*X) * hm -
      (2*X^4*C^2*m - 6*X^3*C^2*m - 4*X^3*C^2 + 2*X^3*C + 2*X^3*m + 6*X^2*C^2*m + 8*X^2*C^2 +
        4*X^2*C - 4*X^2*m - 6*X^2 - 2*X*C^2*m - 4*X*C^2 - 6*X*C + 2*X*m + 2*X) * hC
  have h4 : (1 + X * E) * (2 * (1 - X) * (1 - 4 * X - X ^ 2)) =
      (2 - 3 * X - X ^ 2) * (1 - 2 * X * C) - X - X ^ 2 := by
    linear_combination (1 - X * C) * h3 - ((1 + X * E) * (2 * (1 - X) * (1 - 4 * X - X ^ 2)) -
      ((2 - 3 * X - X ^ 2) * (1 - 2 * X * C) - X - X ^ 2)) * hC
  have h5 : (E - a) * (X * (2 * (1 - X) * (1 - 4 * X - X ^ 2))) = 0 := by
    linear_combination h4 - h1
  refine (mul_eq_zero.mp h5).resolve_right fun h => ?_
  have h6 := (mul_eq_zero.mp h).resolve_left X_ne_zero
  exact two_ne_zero (α := ℚ) (by simpa [map_ofNat] using congrArg constantCoeff h6)

/-! ### The patterns `011`, `101`, `110` and `201` -/

private noncomputable def E (j : ℕ) : ℚ⟦X⟧ := gf fun n => rise n true 0 j

private noncomputable def R (t j : ℕ) : ℚ⟦X⟧ := gf fun n => rise n false t j

private theorem E_eq (j : ℕ) : E j = 1 + X * (E (j + 1) + ∑ k ∈ Finset.range j, R k (j - k)) := by
  simp only [E, R]
  rw [← gf_sum, ← gf_add]
  exact gf_eq rfl fun n => by simp [rise]

private theorem R_eq (t j : ℕ) : R t j = 1 + X * (E j + ∑ i ∈ Finset.range t, R i j +
    ∑ k ∈ Finset.range j, R (t + k) (j - k)) := by
  simp only [E, R]
  rw [← gf_sum, ← gf_add, ← gf_sum, ← gf_add]
  exact gf_eq rfl fun n => by simp [rise]

private theorem E_one {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) : E 1 = C ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y * (1 + X * C) = X * C := ⟨X * C * (1 + X * C)⁻¹, by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]⟩
  have hX : X ∣ y := ⟨C - y * C, by linear_combination hy⟩
  have hV := diag_succ hX 1
  change diag y 1 = 1 + y * diag y 1 at hV
  have h2 := diag_succ hX fun j => E (j + 1)
  let D (t : ℕ) : ℚ⟦X⟧ := diag y fun j => R t (j + 1)
  have hD (t : ℕ) : D t = diag y 1 + X * (diag y (fun j => E (j + 1)) +
      ∑ i ∈ Finset.range t, D i + diag y fun k => D (t + k)) := by
    have h : D t = diag y fun j => (1 : ℕ → ℚ⟦X⟧) j + X * (E (j + 1) +
        ∑ i ∈ Finset.range t, R i (j + 1) +
          ∑ k ∈ Finset.range (j + 1), R (t + k) (j + 1 - k)) := by
      simp only [D]; congr 1; funext j; exact R_eq t (j + 1)
    rw [h, diag_add, diag_mul hX, diag_add, diag_add, diag_sum, diag_shift hX fun k => R (t + k)]
  have h1 : diag y (fun j => E (j + 1)) =
      diag y 1 + X * (diag y (fun j => E (j + 1 + 1)) + diag y D) := by
    have h : diag y (fun j => E (j + 1)) = diag y fun j => (1 : ℕ → ℚ⟦X⟧) j + X * (E (j + 1 + 1) +
        ∑ k ∈ Finset.range (j + 1), R k (j + 1 - k)) := by
      congr 1; funext j; exact E_eq (j + 1)
    rw [h, diag_add, diag_mul hX, diag_add, diag_shift hX R]
  have hgeo : diag y (fun k => (1 + X * C) ^ k) = C := by
    have h := diag_succ hX fun k => (1 + X * C) ^ k
    have h' : diag y (fun k => (1 + X * C) ^ (k + 1)) =
        (1 + X * C) * diag y fun k => (1 + X * C) ^ k := by
      rw [← diag_mul hX]; congr 1; funext k; exact pow_succ' _ _
    rw [h', pow_zero] at h
    linear_combination C * h - (diag y fun k => (1 + X * C) ^ k) * hC +
      C * (diag y fun k => (1 + X * C) ^ k) * hy
  have hgeo' (a : ℚ⟦X⟧) : diag y (fun k => a * (1 + X * C) ^ k) = a * C := by
    rw [diag_mul hX, hgeo]
  have hsum (t : ℕ) : X * C * ∑ i ∈ Finset.range t, (1 + X * C) ^ i = (1 + X * C) ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ]; linear_combination ih
  let c := diag y 1 + X * diag y fun j => E (j + 1)
  have hD' (t : ℕ) : D t = c * C * (1 + X * C) ^ t := by
    refine sub_eq_zero.mp (eq_zero_of_dvd (d := fun t => D t - c * C * (1 + X * C) ^ t)
      (fun n ih t => ?_) t)
    have h1 : diag y (fun k => D (t + k) - c * C * (1 + X * C) ^ (t + k)) =
        diag y (fun k => D (t + k)) - c * C * (1 + X * C) ^ t * C := by
      have h2 : diag y (fun k => c * C * (1 + X * C) ^ (t + k)) = c * C * (1 + X * C) ^ t * C := by
        rw [← hgeo' (c * C * (1 + X * C) ^ t)]; congr 1; funext k; ring
      rw [diag_sub, h2]
    have h : D t - c * C * (1 + X * C) ^ t = X * (∑ i ∈ Finset.range t,
        (D i - c * C * (1 + X * C) ^ i) +
          diag y fun k => D (t + k) - c * C * (1 + X * C) ^ (t + k)) := by
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination hD t + c * hsum t - c * (1 + X * C) ^ t * hC
    rw [h, pow_succ']
    exact mul_dvd_mul_left X (dvd_add (Finset.dvd_sum fun i _ => ih i) (dvd_diag hX fun k => ih _))
  have hH : diag y D = c * C * C := by
    rw [← hgeo' (c * C)]; congr 1; funext k; exact hD' k
  rw [hH] at h1
  have h : X * (E 1 - C ^ 2) = 0 := by
    linear_combination -X * h2 + y * h1 - (X * (diag y fun j => E (j + 1)) + y * diag y 1) * hC +
      (C * diag y 1 - (1 - X * C) * diag y fun j => E (j + 1)) * hy + X * C ^ 2 * hV
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left X_ne_zero)

public theorem paths_010_021_eq_011 (n : ℕ) :
    paths (forbid [10, 21, 100, 101, 102, 110, 120, 201, 210]) n start =
      paths (forbid [11, 101, 110, 201]) n start := by
  rw [paths_start_zeros021 rfl rfl rfl rfl, paths_start_rise]
  obtain ⟨C, hC, hasc⟩ := gf_asc
  have h0 := open021_false (F := forbid [10, 21, 100, 101, 102, 110, 120, 201, 210]) (by simp)
  have h1 (j : ℕ) :
      zeros021 (forbid [10, 21, 100, 101, 102, 110, 120, 201, 210]) n j = asc n j := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => simp [zeros021, ih, asc_succ, h0]
  rw [h1]
  exact congrFun (gf_injective (a₁ := fun n => asc n 1) (a₂ := fun n => rise n true 0 1)
    ((hasc 1).trans (E_one hC).symm)) n

end MetaMathlibExt.WeakAscentProfile
