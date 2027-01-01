/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern011
public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern021
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderDiagonal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Two sets of patterns with the same quadratic generating function

* `paths_011_100_eq_021`: for every length there are as many weak ascent sequences that avoid `011`,
  `100`, `101`, `110` and `201` as ones that avoid `011`, `021`, `101`, `110`, `201` and `210`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open PowerSeries

private theorem diag_one : diag X 1 * (1 - X) = 1 := by
  have h := diag_succ (dvd_refl X) 1
  change diag X 1 = 1 + X * diag X 1 at h
  linear_combination h

/-! ### The patterns `011`, `100`, `101`, `110` and `201` -/

section

local notation "F₀" => forbid [11, 100, 101, 110, 201]

private noncomputable def T (t j : ℕ) : ℚ⟦X⟧ := gf fun n => fall F₀ n t j

private theorem T_eq (t j : ℕ) : T t j = 1 + X * (∑ i ∈ Finset.range t, T i j +
    ∑ k ∈ Finset.range j, T (t + k) (j - k)) := by
  rw [T, gf_eq (b := fun n => ∑ i ∈ Finset.range t, fall F₀ n i j +
    ∑ k ∈ Finset.range j, fall F₀ n (t + k) (j - k)) rfl fun n => by simp [fall], gf_add, gf_sum,
    gf_sum]
  rfl

private noncomputable def D (t : ℕ) : ℚ⟦X⟧ := diag X fun j => T t (j + 1)

private theorem D_eq (t : ℕ) : D t = diag X 1 + X * (∑ i ∈ Finset.range t, D i +
    diag X fun k => D (t + k)) := by
  have h : D t = diag X fun j => (1 : ℕ → ℚ⟦X⟧) j + X * (∑ i ∈ Finset.range t, T i (j + 1) +
      ∑ k ∈ Finset.range (j + 1), T (t + k) (j + 1 - k)) := by
    rw [D]; congr 1; funext j; exact T_eq t (j + 1)
  rw [h, diag_add, diag_mul dvd_rfl, diag_add, diag_sum, diag_shift dvd_rfl fun k => T (t + k)]
  rfl

private theorem D_mul (t : ℕ) : D (t + 1) * D 0 = D 1 * D t := by
  have hd (t : ℕ) : diag X (fun k => D (t + k + 1) * D 0 - D 1 * D (t + k)) =
      D 0 * diag X (fun k => D (t + 1 + k)) - D 1 * diag X (fun k => D (t + k)) := by
    rw [← diag_mul dvd_rfl, ← diag_mul dvd_rfl, ← diag_sub]
    congr 1; funext k; rw [mul_comm (D 0), Nat.add_right_comm]
  refine sub_eq_zero.mp (eq_zero_of_dvd (d := fun t => D (t + 1) * D 0 - D 1 * D t)
    (fun n ih t => ?_) t)
  have h : D (t + 1) * D 0 - D 1 * D t = X * (∑ i ∈ Finset.range t, (D (i + 1) * D 0 - D 1 * D i) +
      diag X (fun k => D (t + k + 1) * D 0 - D 1 * D (t + k)) -
        diag X (fun k => D (0 + k + 1) * D 0 - D 1 * D (0 + k))) := by
    have h1 := D_eq (t + 1)
    have h2 := D_eq 1
    have h3 := D_eq 0
    have h4 := D_eq t
    rw [Finset.sum_range_succ'] at h1
    rw [hd, hd, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty] at h2 h3
    linear_combination D 0 * h1 - D 1 * h4 - D 0 * h2 + D 1 * h3
  rw [h, pow_succ']
  exact mul_dvd_mul_left X (dvd_sub (dvd_add (Finset.dvd_sum fun i _ => ih i)
    (dvd_diag dvd_rfl fun k => ih _)) (dvd_diag dvd_rfl fun k => ih _))

private theorem fall_quadratic : X ^ 3 * (gf fun n => zerosFall F₀ n 1) ^ 2 -
    (1 - 2 * X - X ^ 2) * (gf fun n => zerosFall F₀ n 1) + 1 = 0 := by
  have h1 (j : ℕ) : (gf fun n => zerosFall F₀ n (j + 1)) = (1 + X * ∑ k ∈ Finset.range (j + 1),
      T (1 + k) (j + 1 - k)) + X * gf fun n => zerosFall F₀ n (j + 1 + 1) := by
    rw [gf_eq (b := fun n => zerosFall F₀ n (j + 1 + 1) +
      ∑ k ∈ Finset.range (j + 1), fall F₀ n (1 + k) (j + 1 - k)) rfl fun n => rfl, gf_add, gf_sum]
    simp only [T]
    ring
  have he := eq_diag h1
  rw [diag_add X fun _ => 1, diag_mul dvd_rfl, diag_shift dvd_rfl fun k => T (1 + k)] at he
  change (gf fun n => zerosFall F₀ n 1) = diag X 1 + X * diag X fun k => D (1 + k) at he
  have hU := diag_one
  have h0 := D_eq 0
  have h1 := D_eq 1
  have hm : D 0 * diag X (fun k => D (1 + k)) = D 1 * diag X fun k => D (0 + k) := by
    rw [← diag_mul dvd_rfl, ← diag_mul dvd_rfl]
    congr 1; funext k; rw [mul_comm (D 0), Nat.add_comm, D_mul, Nat.zero_add]
  have hH := diag_succ (dvd_refl X) fun k => D (0 + k)
  simp only [Nat.zero_add, Nat.add_comm _ 1, Finset.range_one, Finset.sum_singleton,
    Finset.range_zero, Finset.sum_empty] at h0 h1 hm hH he ⊢
  generalize (gf fun n => zerosFall F₀ n 1) = e at *
  generalize diag X (fun k => D (1 + k)) = H₁ at *
  generalize (diag X fun k => D k) = H at *
  generalize D 0 = a at *
  generalize D 1 = b at *
  generalize diag X 1 = U at *
  have ha : (1 - X) * a = 1 + X * e := by linear_combination h0 + X * hH - X * he + hU
  have ha : a = U * (1 + X * e) := by linear_combination U * ha - a * hU
  have hm : a * (e - U) = X * (e + X * a) * (a + e - U) := by
    linear_combination a * he + X * hm + X * H * (h1 - he) + X * (e + X * a) * (hH - he)
  rw [ha] at hm
  linear_combination (-(1 - X) ^ 2) * hm + ((1 - X) * ((1 + X * e) * e - X ^ 2 * e ^ 2 -
    X ^ 2 * e * (1 + X * e)) - (1 + X * e) * (1 + X ^ 3 * e) * ((1 - X) * U + 1)) * hU

end

/-! ### The patterns `011`, `021`, `101`, `110`, `201` and `210` -/

section

local notation "F₀" => forbid [11, 21, 101, 110, 201, 210]

private theorem open021_used (d : Bool) : ∀ n j : ℕ,
    open021 F₀ n true d false true j = zeros021 F₀ n j ∧
      open021 F₀ n true d false false j = open021 F₀ n true false false false j
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, j => by simp [open021, zeros021, open021_used]

private theorem zeros_quadratic : X ^ 3 * (gf fun n => zeros021 F₀ n 1) ^ 2 -
    (1 - 2 * X - X ^ 2) * (gf fun n => zeros021 F₀ n 1) + 1 = 0 := by
  let e (j : ℕ) : ℚ⟦X⟧ := gf fun n => zeros021 F₀ n j
  let p (j : ℕ) : ℚ⟦X⟧ := gf fun n => open021 F₀ n true false false false j
  have he (j : ℕ) : e j = 1 + X * (e (j + 1) + ∑ i ∈ Finset.range j, p (i + 1)) := by
    rw [← gf_sum, ← gf_add]
    exact gf_eq rfl fun n => by simp [zeros021]
  have hp (j : ℕ) : p j = 1 + X * (e j + ∑ i ∈ Finset.range j, p (i + 1)) := by
    rw [← gf_sum, ← gf_add]
    exact gf_eq rfl fun n => by simp [open021, open021_used]
  have hm : e 2 * e 0 = e 1 ^ 2 := by
    have key := eq_zero_of_dvd (d := fun j => e (j + 1) * e 0 - e 1 * e j) (fun n ih j => by
      have hG (j : ℕ) : X ^ n ∣ p (j + 1) * e 0 - e 1 * p j := by
        have h : p (j + 1) * e 0 - e 1 * p j = (e (j + 1) * e 0 - e 1 * e j) +
            X * ((e (j + 1) * e 0 - e 1 * e j) - (e (j + 1 + 1) * e 0 - e 1 * e (j + 1))) := by
          linear_combination e 0 * (hp (j + 1) - he (j + 1)) - e 1 * (hp j - he j)
        rw [h]
        exact dvd_add (ih j) ((dvd_sub (ih j) (ih (j + 1))).mul_left X)
      have h : e (j + 1) * e 0 - e 1 * e j = X * ((e (j + 1 + 1) * e 0 - e 1 * e (j + 1)) -
          (e (1 + 1) * e 0 - e 1 * e 1) +
            ∑ i ∈ Finset.range j, (p (i + 1 + 1) * e 0 - e 1 * p (i + 1))) := by
        have h1 := he (j + 1)
        have h2 := he 1
        have h3 := he 0
        rw [Finset.sum_range_succ'] at h1
        rw [Finset.sum_range_one] at h2
        rw [Finset.sum_range_zero] at h3
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        linear_combination e 0 * h1 - e 1 * he j - e 0 * h2 + e 1 * h3
      rw [h, pow_succ']
      exact mul_dvd_mul_left X (dvd_add (dvd_sub (ih _) (ih _))
        (Finset.dvd_sum fun i _ => hG _))) 1
    linear_combination key
  have h0 := he 0
  have h1 := he 1
  have h2 := hp 1
  simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd] at h0 h1 h2
  change X ^ 3 * e 1 ^ 2 - (1 - 2 * X - X ^ 2) * e 1 + 1 = 0
  rw [h0] at hm
  linear_combination (-(1 - X) * (1 + X * e 1)) * h1 - X * (1 - X) * hm - X * (1 + X * e 1) * h2

end

public theorem paths_011_100_eq_021 (n : ℕ) : paths (forbid [11, 100, 101, 110, 201]) n start =
    paths (forbid [11, 21, 101, 110, 201, 210]) n start := by
  rw [paths_start_fall (by decide), paths_start_zeros021 rfl rfl rfl rfl]
  refine congrFun (gf_injective (a₁ := fun n => zerosFall (forbid [11, 100, 101, 110, 201]) n 1)
    (a₂ := fun n => zeros021 (forbid [11, 21, 101, 110, 201, 210]) n 1) (sub_eq_zero.mp ?_)) n
  have h : ((gf fun n => zerosFall (forbid [11, 100, 101, 110, 201]) n 1) -
      gf fun n => zeros021 (forbid [11, 21, 101, 110, 201, 210]) n 1) *
        (X ^ 3 * ((gf fun n => zerosFall (forbid [11, 100, 101, 110, 201]) n 1) +
          gf fun n => zeros021 (forbid [11, 21, 101, 110, 201, 210]) n 1) -
            (1 - 2 * X - X ^ 2)) = 0 := by
    linear_combination fall_quadratic - zeros_quadratic
  refine (mul_eq_zero.mp h).resolve_right fun h => ?_
  have := congrArg constantCoeff h
  simp at this

end MetaMathlibExt.WeakAscentProfile
