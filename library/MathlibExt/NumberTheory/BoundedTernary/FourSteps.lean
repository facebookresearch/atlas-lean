/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.OddSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Form values in the middle of a run

Suppose `t > 0` and `t² = n`. Assume both starting errors at `p.root (-t)`
are nonnegative and `p.root t` lies in the cylinder after eight ones.
After four ones, each column's form value is `p.a` times the product of its
errors at the two roots. The error determinant has absolute value equal
to the root gap. The two form values have nonpositive product and their
squares are at most `n`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

namespace Cylinder

variable (M : Cylinder)

/-- Append `m` successive partial quotients equal to one. -/
@[expose] public def ones : ℕ → Cylinder
  | 0 => M
  | m + 1 => (ones m).child 0

/-- Membership after `m` successive ones implies membership before them. -/
public theorem contains_of_ones {m : ℕ} {x : ℝ} (h : (M.ones m).Contains x) : M.Contains x := by
  induction m with
  | zero => exact h
  | succ i ih => exact ih ((M.ones i).contains_of_child (k := 0) h)

/-- Both columns lie weakly above slope `y` in the sense that both signed
numerator errors are nonnegative. -/
@[expose] public def Above (y : ℝ) : Prop :=
  0 ≤ (M.A : ℝ) - M.C * y ∧ 0 ≤ (M.B : ℝ) - M.D * y

/-- Appending a one preserves nonnegativity of the two column errors at `y`. -/
public theorem Above.next {M : Cylinder} {y : ℝ} (h : M.Above y) : (M.child 0).Above y := by
  simp only [Above, child, Nat.cast_zero, zero_add, one_mul, Int.cast_add]
  exact ⟨by linarith [h.1, h.2], h.1⟩

private noncomputable def u (x : ℝ) := (M.A : ℝ) - M.C * x
private noncomputable def v (x : ℝ) := (M.B : ℝ) - M.D * x

private theorem four (x : ℝ) :
    (M.ones 4).u x = 5 * M.u x + 3 * M.v x ∧
    (M.ones 4).v x = 3 * M.u x + 2 * M.v x := by
  norm_num [ones, u, v, child]
  constructor <;> ring

private lemma estimates {a b w z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : 3 * a ≤ 2 * b) (h₂ : 3 * b ≤ 5 * a)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (h₃ : 3 * z ≤ 2 * w) (h₄ : 3 * w ≤ 5 * z) :
    2 * (a * w) ≤ a * z + b * w ∧ 2 * (b * z) ≤ a * z + b * w := by
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ hw, mul_le_mul_of_nonneg_left h₄ ha,
      mul_nonneg ha hw]
  · linarith [mul_le_mul_of_nonneg_right h₂ hz, mul_le_mul_of_nonneg_left h₃ hb,
      mul_nonneg hb hz]

private lemma balanced {a b w z : ℝ} (h : (5 * a + 3 * b) * (3 * a + 2 * b) ≤ 0)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (h₃ : 3 * z ≤ 2 * w) (h₄ : 3 * w ≤ 5 * z) :
    a * w * (b * z) ≤ 0 ∧ 2 * |a * w| ≤ |a * z - b * w| ∧
      2 * |b * z| ≤ |a * z - b * w| := by
  rcases mul_nonpos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have ha : 0 ≤ a := by linarith
    have hb : b ≤ 0 := by linarith
    have h' := estimates ha (neg_nonneg.mpr hb) (by linarith) (by linarith) hw hz h₃ h₄
    rw [abs_of_nonneg (mul_nonneg ha hw), abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hb hz),
      abs_of_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hb hw).trans
        (mul_nonneg ha hz)))]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hw)
      (mul_nonpos_of_nonpos_of_nonneg hb hz), by linarith [h'.1], by linarith [h'.2]⟩
  · have ha : a ≤ 0 := by linarith
    have hb : 0 ≤ b := by linarith
    have h' := estimates (neg_nonneg.mpr ha) hb (by linarith) (by linarith) hw hz h₃ h₄
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hw), abs_of_nonneg (mul_nonneg hb hz),
      abs_of_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg ha hz).trans
        (mul_nonneg hb hw)))]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha hw)
      (mul_nonneg hb hz), by linarith [h'.1], by linarith [h'.2]⟩

private lemma bounds {x y : ℝ} (hy : M.Above y) (hx : ((M.ones 4).ones 4).Contains x) :
    let N := M.ones 4
    N.u x * N.u y * (N.v x * N.v y) ≤ 0 ∧
      2 * |N.u x * N.u y| ≤ |x - y| ∧ 2 * |N.v x * N.v y| ≤ |x - y| := by
  let N := M.ones 4
  have he : |N.u x * N.v y - N.v x * N.u y| = |x - y| := by
    conv_rhs => rw [← one_mul |x - y|, ← N.real_det, ← abs_mul]
    unfold u v
    congr 1
    ring
  dsimp only
  rw [← he]
  apply balanced
  · rw [← (N.four x).1, ← (N.four x).2]
    obtain ⟨r, hr, _, hx⟩ := hx
    change (N.ones 4).u x = -r * (N.ones 4).v x at hx
    rw [hx, mul_assoc, ← sq]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  all_goals
    have hu : 0 ≤ M.u y := hy.1
    have hv : 0 ≤ M.v y := hy.2
    linarith [(M.four y).1, (M.four y).2]

variable {n : ℕ} (p : RootDatum n) {t : ℝ}

private lemma factor (ht : t ^ 2 = n) (s r : ℤ) :
    (p.form s r : ℝ) = p.a * ((s - r * p.root t) * (s - r * p.root (-t))) := by
  have := p.a_pos
  unfold RootDatum.form RootDatum.root
  push_cast
  field_simp
  linear_combination (r : ℝ) ^ 2 * (ht - p.real_disc)

private lemma square_le (ht : t ^ 2 = n) (hp : 0 < t) {z : ℤ} {w : ℝ}
    (he : (z : ℝ) = p.a * w) (hw : 2 * |w| ≤ |p.root t - p.root (-t)|) :
    z ^ 2 ≤ n := by
  have ha := p.a_pos
  rw [p.root_gap, abs_of_pos (by positivity : 0 < 2 * t / p.a), le_div_iff₀ ha] at hw
  have hz : |(z : ℝ)| ≤ t := by rw [he, abs_mul, abs_of_pos ha]; linarith
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs, ht] at h
  exact_mod_cast h

/-- Suppose `t` is the positive square root of `n`. If both column errors at the
root for `-t` are nonnegative and the root for `t` lies in the cylinder after eight
ones, the column form values after four ones have nonpositive product and
squares at most `n`. -/
public theorem small_middle (ht : t ^ 2 = n) (hp : 0 < t) (hy : M.Above (p.root (-t)))
    (hx : ((M.ones 4).ones 4).Contains (p.root t)) : p.Small (M.ones 4) := by
  obtain ⟨h, h₁, h₂⟩ := M.bounds hy hx
  refine ⟨?_, square_le p ht hp (factor p ht _ _) h₁, square_le p ht hp (factor p ht _ _) h₂⟩
  rw [← Int.cast_nonpos (R := ℝ), Int.cast_mul, factor p ht, factor p ht, mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h

end Cylinder
end MathlibExt.NumberTheory.BoundedTernary
