/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Counting orthonormal frames adapted to a real flag

Fixing the successive spans of an independent list determines each vector of an adapted
orthonormal list up to sign. Every choice of signs preserves the flag.

## Main results

* `InnerProductSpace.card_orthonormal_frames_same_flag`: a real flag given by an independent list
  of length $m$ admits exactly $2^m$ ordered orthonormal frames.
-/

public section

open Submodule

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

private theorem eq_or_neg_of_same_flag {e w : Fin m → E} (he : Orthonormal ℝ e)
    (hw : Orthonormal ℝ w) (hflag : ∀ j, span ℝ (w '' Set.Iic j) = span ℝ (e '' Set.Iic j))
    (i : Fin m) : w i = e i ∨ w i = -e i := by
  have orth (f : Fin m → E) (hf : Orthonormal ℝ f) :
      span ℝ (f '' Set.Iio i) ≤ ((innerₗ E) (f i)).ker := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hf.2 (ne_of_gt hj)
  have hprev : span ℝ (e '' Set.Iio i) ≤ span ℝ (w '' Set.Iio i) := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    apply span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr hj) : w '' Set.Iic j ⊆ _)
    rw [hflag j]
    exact subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hi : w i ∈ span ℝ (e '' Set.Iic i) := by
    rw [← hflag i]
    exact subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩
  rw [← Set.insert_Iio, Set.image_insert_eq, mem_span_insert] at hi
  obtain ⟨r, z, hz, hdecomp⟩ := hi
  have h₁ : inner ℝ (e i) z = 0 := orth e he hz
  have h₂ : inner ℝ (w i) z = 0 := orth w hw (hprev hz)
  have hz₀ : z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa [hdecomp, inner_add_left, real_inner_smul_left, h₁] using h₂
  rw [hz₀, add_zero] at hdecomp
  have hr : |r| = 1 := by
    simpa only [hdecomp, norm_smul, Real.norm_eq_abs, he.norm_eq_one, mul_one] using
      hw.norm_eq_one i
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hr with rfl | rfl <;> simp [hdecomp]

/-- **Counting orthonormal frames with prescribed successive spans.** Let $v_1,\ldots,v_m$ be
linearly independent vectors in a real inner product space. There are exactly $2^m$ ordered
orthonormal lists $e_1,\ldots,e_m$ for which, at every $j$, the first $j$ vectors of the two
lists span the same subspace.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 14, p. 209](https://linear.axler.net/LADR4e.pdf#page=223). -/
theorem card_orthonormal_frames_same_flag (v : Fin m → E) (hv : LinearIndependent ℝ v) :
    Nat.card {w : Fin m → E // Orthonormal ℝ w ∧ ∀ j,
      span ℝ (w '' Set.Iic j) = span ℝ (v '' Set.Iic j)} = 2 ^ m := by
  classical
  let e := gramSchmidtNormed ℝ v
  have he : Orthonormal ℝ e := gramSchmidtNormed_orthonormal hv
  have hflag (j : Fin m) : span ℝ (e '' Set.Iic j) = span ℝ (v '' Set.Iic j) :=
    (span_gramSchmidtNormed v _).trans (span_gramSchmidt_Iic ℝ v j)
  let flip (s : Fin m → Bool) (i : Fin m) := if s i then -e i else e i
  let F := {w : Fin m → E // Orthonormal ℝ w ∧ ∀ j,
    span ℝ (w '' Set.Iic j) = span ℝ (v '' Set.Iic j)}
  let frame (s : Fin m → Bool) : F := ⟨flip s, by
    constructor
    · refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · cases hs : s i <;> simp [flip, hs, he.norm_eq_one]
      · cases hi : s i <;> cases hj : s j <;> simp [flip, hi, hj, he.2 hij]
    · intro j
      refine Eq.trans (span_eq_span ?_ ?_) (hflag j)
      · rintro _ ⟨i, hi, rfl⟩
        have h : e i ∈ span ℝ (e '' Set.Iic j) := subset_span ⟨i, hi, rfl⟩
        cases hs : s i <;> simp [flip, hs, h]
      · rintro _ ⟨i, hi, rfl⟩
        have h : flip s i ∈ span ℝ (flip s '' Set.Iic j) := subset_span ⟨i, hi, rfl⟩
        change e i ∈ span ℝ (flip s '' Set.Iic j)
        cases hs : s i <;> simpa only [flip, hs, Bool.false_eq_true, ite_false, ite_true,
          neg_mem_iff] using h⟩
  have hne (i : Fin m) : e i ≠ -e i := by
    intro h
    have h' := congrArg (inner ℝ (e i)) h
    norm_num [inner_neg_right, he.norm_eq_one] at h'
  have hinj : Function.Injective frame := by
    intro s t h
    funext i
    have hi : flip s i = flip t i := congrFun (congrArg Subtype.val h) i
    cases hs : s i <;> cases ht : t i <;> simp_all [flip, (hne i).symm]
  have hsurj : Function.Surjective frame := by
    intro w
    let s (i : Fin m) := decide (w.val i = -e i)
    refine ⟨s, Subtype.ext (funext fun i ↦ ?_)⟩
    change flip s i = w.val i
    have hor := eq_or_neg_of_same_flag he w.property.1
      (fun j ↦ (w.property.2 j).trans (hflag j).symm) i
    by_cases hi : w.val i = -e i
    · simp [flip, s, hi]
    · simpa [flip, s, hi] using (hor.resolve_right hi).symm
  change Nat.card F = _
  rw [← Nat.card_eq_of_bijective frame ⟨hinj, hsurj⟩, Nat.card_fun]
  simp

end InnerProductSpace
