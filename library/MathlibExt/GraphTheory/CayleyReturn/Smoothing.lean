/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Minors
public import Mathlib.Geometry.Group.Growth.LinearLowerBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Averaging on successively doubled word balls

Successive right averages use the sets `A`, `A²`, `A⁴`, and so on. The determinant estimate
assumes that `A` is finite, contains the identity, and is inverse-closed. It uses `d` functions
supported on `A` with a common absolute bound `L ≥ 0`, a positive number `n` of rounds, and
`b > 0` with `b² ≤ d!`.
-/

@[expose] public section

open Matrix Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {A : Finset G} {d n : ℕ}

/-- Right average over a finite set of steps, with the empty average set to zero. -/
def avg (A : Finset G) (f : G → ℝ) (x : G) : ℝ := (∑ a ∈ A, f (x * a)) / A.card

/-- Repeated right averaging starting with `A` and squaring the averaging set at each step. -/
def smooth (A : Finset G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n + 1 => avg (A ^ (2 ^ n)) (smooth A f n)

/-- A finite set of steps contains the identity and is closed under inverses. -/
structure Steps (A : Finset G) : Prop where
  one : 1 ∈ A
  inv : ∀ {a}, a ∈ A → a⁻¹ ∈ A

/-- **Powers of a step set.** If `A` contains the identity and is closed under inverses, then so
is every natural power `A ^ m`. -/
theorem Steps.pow (h : Steps A) (m : ℕ) : Steps (A ^ m) := by
  refine ⟨one_mem_pow h.one, ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    intro a ha
    rw [pow_succ, mem_mul] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    rw [_root_.mul_inv_rev, pow_succ']
    exact mul_mem_mul (h.inv hc) (ih hb)

private theorem smooth_support (h : Steps A) {f : G → ℝ} (hf : ∀ x ∉ A, f x = 0) (n : ℕ) :
    ∀ x ∉ A ^ (2 ^ n), smooth A f n x = 0 := by
  induction n with
  | zero => simpa [smooth] using hf
  | succ n ih =>
    intro x hx
    rw [pow_succ, pow_mul, sq] at hx
    rw [smooth, avg, sum_eq_zero, zero_div]
    intro a ha
    apply ih
    intro he
    exact hx (by simpa using mul_mem_mul he ((h.pow _).inv ha))

private def weight (A : Finset G) (x z : G) : ℝ :=
  if x⁻¹ * z ∈ A then 1 / (A.card : ℝ) else 0

private lemma avg_eq {f : G → ℝ} (hf : ∀ x ∉ A, f x = 0) (x : G) :
    avg A f x = ∑ z ∈ A, weight A x z * f z := by
  have he : (∑ a ∈ A, f (x * a)) = ∑ z ∈ A, if x⁻¹ * z ∈ A then f z else 0 := by
    let B := A.image (x * ·)
    have hB (z) : z ∈ B ↔ x⁻¹ * z ∈ A := by
      simp only [B, mem_image]
      exact ⟨by rintro ⟨a, ha, rfl⟩; simpa, fun hz ↦ ⟨_, hz, by simp⟩⟩
    rw [← sum_image (f := f) (g := (x * ·)) (mul_right_injective x).injOn]
    simp_rw [← hB]
    rw [sum_ite_mem]
    exact (sum_subset inter_subset_right fun z hz h ↦
      hf z fun ha ↦ h (mem_inter.mpr ⟨ha, hz⟩)).symm
  rw [avg, he, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro z _
  by_cases hz : x⁻¹ * z ∈ A <;> simp [weight, hz, div_eq_mul_inv, mul_comm]

omit [DecidableEq G] in
private lemma avg_det (hA : A.Nonempty) (f : Fin d → G → ℝ)
    (hf : ∀ j, ∀ x ∉ A, f j x = 0) {K b : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x : Fin d → G, |(Matrix.of fun i j ↦ f j (x i)).det| ≤ K)
    (hb : b ^ 2 ≤ d.factorial) (x : Fin d → G) (z : Option (Fin d → G)) :
    |(Matrix.of fun i j ↦ avg A (f j) (x i) -
      z.elim 0 (fun y ↦ avg A (f j) (y i))).det| * b ≤ K := by
  classical
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let F : Matrix (Fin A.card) (Fin d) ℝ := of fun i j ↦ f j (e i)
  let U : Matrix (Fin d) (Fin A.card) ℝ := of fun i k ↦
    weight A (x i) (e k) - z.elim 0 (fun y ↦ weight A (y i) (e k))
  have hU (i k) : |U i k| ≤ 1 / (A.card : ℝ) := by
    cases z <;> simp only [U, Matrix.of_apply, Option.elim, weight] <;>
      split_ifs <;> simp
  have he : (Matrix.of fun i j ↦ avg A (f j) (x i) -
      z.elim 0 (fun y ↦ avg A (f j) (y i))) = U * F := by
    ext i j
    rw [Matrix.mul_apply]
    have hs (a : G) : avg A (f j) a = ∑ k, weight A a (e k) * f j (e k) := by
      rw [avg_eq (hf j), ← sum_coe_sort, ← e.sum_comp]
    cases z <;> simp only [U, F, Matrix.of_apply, Option.elim, sub_mul, sum_sub_distrib, hs,
      sub_zero]
  rw [he]
  exact det_average_le U F (card_pos.mpr hA) hU hK (fun u ↦ hF (fun i ↦ e (u i))) hb

private lemma det_entries (M : Matrix (Fin d) (Fin d) ℝ) {L : ℝ}
    (h : ∀ i j, |M i j| ≤ L) : |M.det| ≤ (d.factorial : ℝ) * L ^ d := by
  rw [det_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ _ : Equiv.Perm (Fin d), L ^ d) (sum_le_sum ?_) ?_
  · intro σ _
    have term : |∏ i, M (σ i) i| ≤ L ^ d := by
      rw [abs_prod]
      refine (prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ h (σ i) i)).trans ?_
      simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using term
  · simp [Fintype.card_perm]

private lemma smooth_det_aux (hA : Steps A) (f : Fin d → G → ℝ)
    (hf : ∀ j, ∀ x ∉ A, f j x = 0) {L b : ℝ} (hl : 0 ≤ L)
    (hL : ∀ j x, |f j x| ≤ L) (hb : 0 < b) (hbd : b ^ 2 ≤ d.factorial) (n : ℕ)
    (x : Fin d → G) : |(Matrix.of fun i j ↦ smooth A (f j) n (x i)).det| ≤
      d.factorial * L ^ d / b ^ n := by
  induction n generalizing x with
  | zero =>
    simpa [smooth] using det_entries (Matrix.of fun i j ↦ f j (x i)) (fun i j ↦ hL j (x i))
  | succ n ih =>
    rw [pow_succ b, div_mul_eq_div_div, le_div_iff₀ hb]
    simpa [smooth] using avg_det ⟨_, (hA.pow _).one⟩ (fun j ↦ smooth A (f j) n)
      (fun j ↦ smooth_support hA (hf j) n) (by positivity) ih hbd x none

/-- Suppose the finite set `A` contains the identity and is inverse-closed. Let `d` real
functions vanish outside `A` and have absolute value at most `L ≥ 0` everywhere. Let `n > 0`,
`b > 0`, and `b² ≤ d!`. After `n` smoothing rounds, the determinant of the matrix evaluating
these functions at any `d` points has absolute value at most `d! * L^d / b^n`. The same bound
holds for the determinant of the difference of two such matrices for the same functions at two
choices of points. -/
theorem smooth_det_le (hA : Steps A) (f : Fin d → G → ℝ)
    (hf : ∀ j, ∀ x ∉ A, f j x = 0) {L b : ℝ} (hl : 0 ≤ L)
    (hL : ∀ j x, |f j x| ≤ L) (hb : 0 < b) (hbd : b ^ 2 ≤ d.factorial)
    (hn : 0 < n) (x : Fin d → G) (z : Option (Fin d → G)) :
    |(Matrix.of fun i j ↦ smooth A (f j) n (x i) -
      z.elim 0 (fun y ↦ smooth A (f j) n (y i))).det| ≤ d.factorial * L ^ d / b ^ n := by
  obtain _ | n := n
  · exact absurd hn (lt_irrefl _)
  rw [pow_succ b, div_mul_eq_div_div, le_div_iff₀ hb]
  exact avg_det ⟨_, (hA.pow _).one⟩ (fun j ↦ smooth A (f j) n)
    (fun j ↦ smooth_support hA (hf j) n) (by positivity)
    (smooth_det_aux hA f hf hl hL hb hbd n) hbd x z

end

end MathlibExt.GraphTheory.CayleyReturn
