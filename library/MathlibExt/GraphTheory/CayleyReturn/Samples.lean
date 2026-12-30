/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling a bounded family of functions

Let `X` be nonempty and `A : X → Y → ℝ` uniformly bounded in absolute value. If `δ > 0` and all
order-`d` evaluation determinants have absolute value less than `δ^d`, there is a list of `d`
test points in `X`, with repetitions allowed. For each `y` and `b ≥ δ`, a bound of `b` on
`|A x y|` at those points gives a bound of `5^d * b` on all of `X`.
-/

public section

open Matrix

namespace MathlibExt.GraphTheory.CayleyReturn

variable {X Y : Type*} {d : ℕ} {δ : ℝ}

private lemma pivot (A : X → Y → ℝ) (x : X) (y : Y) (hp : A x y ≠ 0)
    (h : ∀ u : Fin (d + 1) → X, ∀ v : Fin (d + 1) → Y,
      |(Matrix.of fun i j ↦ A (u i) (v j)).det| < δ ^ (d + 1))
    (u : Fin d → X) (v : Fin d → Y) :
    |A x y| * |(Matrix.of fun i j ↦
      A (u i) (v j) - A (u i) y * (A x (v j) / A x y)).det| < δ ^ (d + 1) := by
  let P : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ A x y
  let B : Matrix (Fin 1) (Fin d) ℝ := of fun _ j ↦ A x (v j)
  let C : Matrix (Fin d) (Fin 1) ℝ := of fun i _ ↦ A (u i) y
  let F : Matrix (Fin d) (Fin d) ℝ := of fun i j ↦ A (u i) (v j)
  let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := (Equiv.sumComm ..).trans finSumFinEquiv
  let a : Fin 1 ⊕ Fin d → X := Sum.elim (fun _ ↦ x) u
  let b : Fin 1 ⊕ Fin d → Y := Sum.elim (fun _ ↦ y) v
  have hm : (Matrix.of fun i j ↦ A ((a ∘ e.symm) i) ((b ∘ e.symm) j)).submatrix e e =
      fromBlocks P B C F := by
    ext (i | i) (j | j) <;> simp [P, B, C, F, a, b]
  have ht := h (a ∘ e.symm) (b ∘ e.symm)
  let _ := P.invertibleOfIsUnitDet (by rw [det_fin_one]; exact isUnit_iff_ne_zero.mpr hp)
  rw [← det_submatrix_equiv_self e, hm, det_fromBlocks₁₁, det_fin_one, abs_mul,
    invOf_eq_nonsing_inv] at ht
  have he : F - C * P⁻¹ * B = Matrix.of fun i j ↦
      A (u i) (v j) - A (u i) y * (A x (v j) / A x y) := by
    ext i j
    simp [Matrix.mul_apply, F, C, B, P, inv_subsingleton, Ring.inverse_eq_inv, div_eq_mul_inv]
    ring
  rw [he] at ht
  exact ht

/-- Let `X` be nonempty, `δ > 0`, and `A : X → Y → ℝ`. Assume there is a common absolute bound
for all values of `A`. For any `d` points of `X` and `d` indices in `Y`, suppose the evaluation
matrix has determinant of absolute value less than `δ^d`. There is a list of `d` test points in
`X`, with repetitions allowed, such that for all `y : Y` and `b ≥ δ`, if `|A x y| ≤ b` at the
test points then `|A x y| ≤ 5^d * b` everywhere on `X`. -/
theorem exists_samples [Nonempty X] (A : X → Y → ℝ) (hδ : 0 < δ)
    (hA : ∃ L : ℝ, ∀ x y, |A x y| ≤ L)
    (h : ∀ u : Fin d → X, ∀ v : Fin d → Y,
      |(Matrix.of fun i j ↦ A (u i) (v j)).det| < δ ^ d) :
    ∃ s : Fin d → X, ∀ (y : Y) (b : ℝ), δ ≤ b → (∀ i, |A (s i) y| ≤ b) →
      ∀ x, |A x y| ≤ 5 ^ d * b := by
  classical
  induction d generalizing A with
  | zero => simpa using h Fin.elim0 Fin.elim0
  | succ d ih =>
    by_cases small : ∀ x y, |A x y| ≤ δ
    · refine ⟨fun _ ↦ Classical.arbitrary X, fun y b hb _ x ↦ (small x y).trans ?_⟩
      exact hb.trans (le_mul_of_one_le_left (hδ.le.trans hb) (one_le_pow₀ (by norm_num)))
    push Not at small
    obtain ⟨a, b, hab⟩ := small
    obtain ⟨L, hL⟩ := hA
    let V := Set.range fun z : X × Y ↦ |A z.1 z.2|
    have hV : BddAbove V := ⟨L, by rintro _ ⟨z, rfl⟩; exact hL _ _⟩
    have hsup (x : X) (y : Y) : |A x y| ≤ sSup V := le_csSup hV ⟨(x,y), rfl⟩
    have hs := hab.trans_le (hsup a b)
    obtain ⟨_, ⟨⟨x, y⟩, rfl⟩, hp⟩ := exists_lt_of_lt_csSup
      (show V.Nonempty from ⟨_, ⟨(a,b), rfl⟩⟩) (show max δ (sSup V / 2) < sSup V by
        exact max_lt hs (by linarith))
    change max δ (sSup V / 2) < |A x y| at hp
    obtain ⟨hp, hmax⟩ := max_lt_iff.mp hp
    have hpos := hδ.trans hp
    let R := fun i j ↦ A i j - A i y * (A x j / A x y)
    have hterm (i j) : |A i y * (A x j / A x y)| ≤ 2 * |A x j| := by
      rw [show A i y * (A x j / A x y) = A i y / A x y * A x j by ring, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_div, div_le_iff₀ hpos]; linarith [hsup i y]
    have hr' (i j) : |R i j| ≤ |A i j| + 2 * |A x j| :=
      (abs_sub ..).trans (add_le_add_right (hterm i j) _)
    have hrb : ∃ B : ℝ, ∀ i j, |R i j| ≤ B :=
      ⟨3 * L, fun i j ↦ by linarith [hr' i j, hL i j, hL x j]⟩
    have hrd : ∀ u : Fin d → X, ∀ v : Fin d → Y,
        |(Matrix.of fun i j ↦ R (u i) (v j)).det| < δ ^ d := by
      intro u v
      have hdet := pivot A x y (abs_pos.mp hpos) h u v
      rw [pow_succ' δ] at hdet
      exact lt_of_mul_lt_mul_left (hdet.trans_le
        (mul_le_mul_of_nonneg_right hp.le (by positivity))) hpos.le
    obtain ⟨s, hsamp⟩ := ih R hrb hrd
    refine ⟨Fin.cons x s, ?_⟩
    intro j B hB htest i
    have hx : |A x j| ≤ B := by simpa using htest 0
    have hb := hδ.le.trans hB
    have hres := hsamp j (3 * B) (by linarith) (fun k ↦ by
      have hk : |A (s k) j| ≤ B := by simpa using htest k.succ
      linarith [hr' (s k) j]) i
    have ht := hterm i j
    have he := abs_add_le (R i j) (A i y * (A x j / A x y))
    rw [show R i j + A i y * (A x j / A x y) = A i j from sub_add_cancel ..] at he
    rw [pow_succ]
    linarith [le_mul_of_one_le_left hb (one_le_pow₀ (n := d) (show (1:ℝ) ≤ 5 by norm_num))]

end MathlibExt.GraphTheory.CayleyReturn
