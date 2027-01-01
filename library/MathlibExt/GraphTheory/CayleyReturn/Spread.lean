/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Energy
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spreading a finite mass

Let `p` be a probability mass supported on a finite set `F` with `p ≤ M` pointwise. For a finite
step set `T` with `Steps (insert 1 T)` and a function `f` satisfying `energy T B f ≤ E` for
every finite `B`, averaging `p` over the radius-`r` ball decreases its pairing with `f` by at
most `r * √(M * E)`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {F A T : Finset G}
  {p f : G → ℝ} {M E : ℝ}

omit [Group G] [DecidableEq G] in
private theorem Mass.sum_le (hp : Mass F p) (B : Finset G) : ∑ x ∈ B, p x ≤ 1 := by
  classical
  have he : ∑ x ∈ F ∪ B, p x = 1 :=
    (sum_subset subset_union_left (fun x _ hx ↦ hp.outside x hx)).symm.trans hp.total
  exact (sum_le_sum_of_subset_of_nonneg subset_union_right (fun x _ _ ↦ hp.nonneg x)).trans_eq he

omit [DecidableEq G] in
/-- If `p` is a probability mass supported on a finite set `F`, then for any finite set `A` and
any `x`, the right average `avg A p x` is at most `1 / |A|`. For empty `A` both sides are
zero. -/
theorem Mass.avg_bound (hp : Mass F p) (A : Finset G) (x : G) :
    CayleyReturn.avg A p x ≤ 1 / (A.card : ℝ) := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_image (f := p) (g := (x * ·)) (mul_right_injective x).injOn]
  exact hp.sum_le _

private lemma letter (hp : Mass F p) (hM : ∀ x, p x ≤ M)
    (hf : ∀ B, energy T B f ≤ E) (g : G) {s : G} (hs : s ∈ insert 1 T) :
    ∑ x ∈ F, p x * (f (x * g) - f (x * (g * s))) ≤ √(M * E) := by
  rcases mem_insert.mp hs with rfl | hs
  · simp
  apply Real.le_sqrt_of_sq_le
  refine (sum_mul_sq_le_sq_mul_sq F p (fun x ↦ f (x*g) - f (x*(g*s)))).trans ?_
  have hm : ∑ x ∈ F, p x ^ 2 ≤ M := by
    calc
      _ ≤ ∑ x ∈ F, M * p x := sum_le_sum fun x _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hM x) (hp.nonneg x)
      _ = M := by rw [← mul_sum, hp.total, mul_one]
  refine mul_le_mul hm ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _) ((hp.nonneg 1).trans (hM 1))
  refine le_trans ?_ (hf (F.image (· * g)))
  rw [energy, sum_image (mul_left_injective g).injOn]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact single_le_sum (f := fun a ↦ (f (x*g) - f (x*g*a))^2) (fun _ _ ↦ sq_nonneg _) hs

private lemma walk (hp : Mass F p) (hM : ∀ x, p x ≤ M)
    (hf : ∀ B, energy T B f ≤ E) (r : ℕ) {g : G} (hg : g ∈ (insert 1 T) ^ r) :
    (∑ x ∈ F, p x * f x) - (∑ x ∈ F, p x * f (x * g)) ≤ (r:ℝ) * √(M * E) := by
  induction r generalizing g with
  | zero => simp only [pow_zero, mem_one] at hg; simp [hg]
  | succ r ih =>
    rw [pow_succ, mem_mul] at hg
    obtain ⟨y,hy,s,hs,rfl⟩ := hg
    have hv := letter hp hM hf y hs
    simp only [mul_sub, sum_sub_distrib] at hv
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only [ih hy, hv]

private lemma shift_pair (hp : Mass F p) (A : Finset G) {s : G} (hs : s ∈ A) (f : G → ℝ) :
    (∑ x ∈ F * A, p (x * s⁻¹) * f x) = ∑ x ∈ F, p x * f (x * s) := by
  have h := sum_shift_support (f := fun x ↦ p x * f (x*s)) (A := F)
    (fun x hx ↦ by simp [hp.outside x hx]) s⁻¹ (B := F * A)
    (fun x hx ↦ by rw [inv_inv]; exact mul_mem_mul hx hs)
  simpa using h

/-- Suppose `p` is a probability mass supported on a finite set `F`, `p x ≤ M` everywhere, and
`energy T B f ≤ E` for every finite set `B`. Suppose `T` is finite and `insert 1 T` is
inverse-closed, so `Steps (insert 1 T)` holds. For `A = (insert 1 T) ^ r`, the sum of
`p x * f x` over `F` minus the sum of `avg A p x * f x` over `F * A` is at most
`r * √(M * E)`. -/
theorem spread_cost (hp : Mass F p) (hM : ∀ x, p x ≤ M) (hf : ∀ B, energy T B f ≤ E)
    (hs : Steps (insert 1 T)) (r : ℕ) :
    let A := (insert 1 T) ^ r
    (∑ x ∈ F, p x * f x) - (∑ x ∈ F * A, avg A p x * f x) ≤ (r:ℝ) * √(M * E) := by
  let C := (insert 1 T) ^ r
  have hc : Steps C := hs.pow _
  have he : (∑ x ∈ F * C, avg C p x * f x) =
      (∑ s ∈ C, ∑ x ∈ F, p x * f (x*s⁻¹)) / C.card := by
    have h1 (x : G) : avg C p x * f x = (∑ s ∈ C, p (x*s) * f x) / C.card := by
      rw [avg, div_mul_eq_mul_div, sum_mul]
    simp_rw [h1, div_eq_mul_inv]
    rw [← sum_mul, sum_comm]
    congr 1
    apply sum_congr rfl
    intro s hs'
    simpa only [inv_inv] using shift_pair hp C (hc.inv hs') f
  dsimp only
  have hpos : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨1,hc.one⟩
  have hle (s) (hs' : s ∈ C) := walk hp hM hf r (hc.inv hs')
  have ht := sum_le_sum (s := C) hle
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at ht
  rw [he, sub_le_comm, le_div_iff₀ hpos]
  linarith

end MathlibExt.GraphTheory.CayleyReturn
