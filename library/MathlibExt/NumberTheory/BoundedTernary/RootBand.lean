/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.PairOrbits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Root distances for moduli comparable to a square root

Let `t` be the positive irrational square root of `n` and `R ≥ 1`. For distinct
moduli in `[t/R, tR]`, the distance between roots at `t` controls the absolute
trace offset. If the distance is at most `1/R`, the two roots and the conjugate
of the first satisfy `Separated` at scale `2R`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary.RootDatum

variable {n : ℕ} {p q : RootDatum n} {t R : ℝ}

/-- The modulus lies between `t / R` and `t * R` when `R > 0`. -/
def InBand (p : RootDatum n) (t R : ℝ) : Prop :=
  t ≤ p.a * R ∧ (p.a : ℝ) ≤ t * R

/-- In the band, the absolute values of the two slopes at `±t` are at most `2R`
when `t ≥ 0` and `R ≥ 1`. -/
theorem InBand.root_bounds (hp : p.InBand t R) (ht : 0 ≤ t) (hr : 1 ≤ R) :
    |p.root t| ≤ 2 * R ∧ |p.root (-t)| ≤ 2 * R := by
  have h (u : ℝ) (hu : |u| = t) : |p.root u| ≤ 2 * R := by
    rw [root, abs_div, abs_of_pos p.a_pos, div_le_iff₀ p.a_pos]
    have hba : (p.b : ℝ) ≤ p.a := by exact_mod_cast p.lt.le
    have hbr := hba.trans (le_mul_of_one_le_right p.a_pos.le hr)
    refine (abs_sub _ _).trans ?_
    rw [hu, Nat.abs_cast]
    linarith [hp.1]
  exact ⟨h _ (abs_of_nonneg ht), h _ (by rw [abs_neg, abs_of_nonneg ht])⟩

/-- Two distinct moduli in the band at a positive irrational `t` satisfy
`Separated` at scale `2R` if `R ≥ 1` and the distance times `R` is at most one. -/
theorem InBand.separated (hp : p.InBand t R) (hq : q.InBand t R) (ht : 0 < t)
    (hi : Irrational t) (hr : 1 ≤ R) (ha : p.a ≠ q.a)
    (hd : R * |p.root t - q.root t| ≤ 1) : p.Separated q t (2 * R) := by
  have hr₀ : 0 < R := by linarith
  have hg : 2 ≤ R * |p.root t - p.root (-t)| := by
    rw [root_gap, abs_of_pos (by have := p.a_pos; positivity), ← mul_div_assoc,
      le_div_iff₀ p.a_pos]
    linarith [hp.2]
  have h := mul_le_mul_of_nonneg_left
    (abs_sub_le (p.root t) (q.root t) (p.root (-t))) hr₀.le
  obtain ⟨hu, hw⟩ := hp.root_bounds ht.le hr
  exact ⟨hu, (hq.root_bounds ht.le hr).1, hw, by linarith, by linarith,
    abs_pos.mpr (sub_ne_zero.mpr (p.root_ne q hi ha))⟩

/-- For distinct moduli in the band about a positive irrational square root `t` of
`n`, the absolute trace offset is positive and bounded by `4nR³` times the distance
of the two roots at `t`, provided `R ≥ 1`. -/
theorem InBand.offset (hp : p.InBand t R) (hq : q.InBand t R)
    (ht : 0 < t) (ht₂ : t ^ 2 = n) (hi : Irrational t) (hr : 1 ≤ R) (ha : p.a ≠ q.a) :
    0 < (p.pairing q - 2 * (n : ℤ)).natAbs ∧
    ((p.pairing q - 2 * (n : ℤ)).natAbs : ℝ) ≤
      4 * n * R ^ 3 * |p.root t - q.root t| := by
  have hp₀ := p.a_pos
  have hq₀ := q.a_pos
  have he : ((p.pairing q - 2 * (n : ℤ)).natAbs : ℝ) =
      (p.a : ℝ) * q.a * |p.root t - q.root t| * |p.root (-t) - q.root (-t)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [abs_sub_comm, ← p.root_product q ht₂, abs_mul, abs_mul, abs_of_pos (by positivity)]
  constructor
  · have h₁ := abs_pos.mpr (sub_ne_zero.mpr (p.root_ne q hi ha))
    have h₂ := abs_pos.mpr (sub_ne_zero.mpr (p.root_ne q hi.neg ha))
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [he]
    positivity
  · have h : |p.root (-t) - q.root (-t)| ≤ 4 * R :=
      (abs_sub _ _).trans (by linarith [(hp.root_bounds ht.le hr).2,
        (hq.root_bounds ht.le hr).2])
    rw [he]
    calc
      _ ≤ t * R * (t * R) * |p.root t - q.root t| * (4 * R) := by
        have := hp.2
        have := hq.2
        gcongr
      _ = _ := by rw [← ht₂]; ring

end MathlibExt.NumberTheory.BoundedTernary.RootDatum
