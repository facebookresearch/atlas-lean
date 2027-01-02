/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.PairLabels
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Pairs of square roots modulo positive integers

The form with coefficients `a, 2b, c` and `b² - ac = n` gives a traceless integral
matrix squaring to `nI`. Its two real eigenlines for positive `n` encode the roots of
the form. The trace of a product controls the product of the two root differences.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

open Matrix

/-- A positive modulus `a`, a residue `0 ≤ b < a`, and an integer `c` with
`b² - ac = n` and `a` coprime to `2b`. -/
structure RootDatum (n : ℕ) where
  /-- The modulus. -/
  a : ℕ
  /-- The residue. -/
  b : ℕ
  /-- The quotient of `b² - n` by `a`. -/
  c : ℤ
  /-- The residue is the least nonnegative representative. -/
  lt : b < a
  /-- The integral relation determining the quotient. -/
  disc : (b : ℤ) ^ 2 - a * c = n
  /-- The modulus and twice the residue are coprime. -/
  cop : IsCoprime (a : ℤ) (2 * b)

namespace RootDatum

variable {n : ℕ} (p q : RootDatum n)

/-- The linear expression `(t - b) / a`, a slope of a zero of the form when `t² = n`. -/
noncomputable def root (t : ℝ) := (t - p.b) / p.a

/-- The matrix with rows `(-b,-c)` and `(a,b)`. -/
def mat : Matrix (Fin 2) (Fin 2) ℤ := !![-(p.b : ℤ), -p.c; p.a, p.b]

/-- The trace of the product of the two matrices, in coefficient coordinates. -/
def pairing : ℤ := 2 * (p.b : ℤ) * q.b - p.a * q.c - q.a * p.c

/-- The positive modulus as a real number is strictly positive. -/
theorem a_pos : 0 < (p.a : ℝ) := Nat.cast_pos.mpr (Nat.zero_le p.b |>.trans_lt p.lt)

/-- The real coefficient identity `b² - ac = n`. -/
theorem real_disc : (p.b : ℝ) ^ 2 - (p.a : ℝ) * p.c = n := by exact_mod_cast p.disc

/-- For irrational `t`, the value `(t - b) / a` is irrational. -/
theorem irrational_root {t : ℝ} (ht : Irrational t) : Irrational (p.root t) :=
  (ht.sub_natCast p.b).div_natCast (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt p.lt))

/-- Distinct moduli give different values at any common irrational parameter. -/
theorem root_ne {t : ℝ} (ht : Irrational t) (ha : p.a ≠ q.a) : p.root t ≠ q.root t := by
  intro he
  have hn : (p.a : ℤ) - q.a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha)
  apply (ht.intCast_mul hn).ne_int ((p.a : ℤ) * q.b - (q.a : ℤ) * p.b)
  push_cast
  have h := (div_eq_div_iff p.a_pos.ne' q.a_pos.ne').mp he
  linear_combination -h

/-- The signed gap between the values at `t` and `-t` is `2t / a`. -/
theorem root_gap (t : ℝ) : p.root t - p.root (-t) = 2 * t / p.a := by
  unfold root
  rw [← sub_div]
  ring

/-- For `t² = n`, the product of the corresponding root differences, multiplied by
the two moduli, equals `2n` minus the pairing. -/
theorem root_product {t : ℝ} (ht : t ^ 2 = n) :
    (p.a : ℝ) * q.a * (p.root t - q.root t) * (p.root (-t) - q.root (-t)) =
      2 * (n : ℝ) - p.pairing q := by
  have hp := p.a_pos
  have hq := q.a_pos
  unfold root pairing
  push_cast
  field_simp
  linear_combination (q.a : ℝ) ^ 2 * p.real_disc + (p.a : ℝ) ^ 2 * q.real_disc -
    ((p.a : ℝ) - q.a) ^ 2 * ht

private theorem mat_square : p.mat * p.mat = (n : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hd := p.disc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] <;>
    norm_num <;> first | ring1 | linear_combination hd

private theorem anticommutator : p.mat * q.mat + q.mat * p.mat =
    p.pairing q • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, mat, pairing, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] <;> norm_num <;> ring

private theorem commutator_det : (p.mat * q.mat - q.mat * p.mat).det =
    4 * (n : ℤ) ^ 2 - p.pairing q ^ 2 := by
  calc
    _ = 4 * ((p.b : ℤ) ^ 2 - p.a * p.c) * ((q.b : ℤ) ^ 2 - q.a * q.c) -
        p.pairing q ^ 2 := by
      simp only [mat, pairing, Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, cons_val_zero, cons_val_one]
      ring
    _ = _ := by rw [p.disc, q.disc]; ring

/-- For a nonempty family of pairs at positive `n` with common pairing `k` and
`k² ≠ 4n²`, at most `2 τ(|4n² - k²|)² gcd(2n,k - 2n)` labels suffice so that pairs
with the same label are simultaneously conjugate by an integral determinant-one matrix.
Here `τ` counts positive divisors. -/
theorem labels {ι : Type*} (x y : ι → RootDatum n) (a : ι) {k : ℤ}
    (hn : 0 < n) (hk : k ^ 2 ≠ 4 * (n : ℤ) ^ 2) (he : ∀ i, (x i).pairing (y i) = k) :
    ∃ (L : Type) (f : ι → L), Finite L ∧
      Nat.card L ≤ 2 * (4 * (n : ℤ) ^ 2 - k ^ 2).natAbs.divisors.card ^ 2 *
        Int.gcd (2 * (n : ℤ)) (k - 2 * n) ∧
      ∀ i j, f i = f j → ∃ G : Matrix (Fin 2) (Fin 2) ℤ, G.det = 1 ∧
        (x j).mat * G = G * (x i).mat ∧ (y j).mat * G = G * (y i).mat := by
  apply exists_pair_labels (fun i => (x i).mat) (fun i => (y i).mat) a
    (by exact_mod_cast hn.ne') hk (fun i => (x i).mat_square) (fun i => (y i).mat_square)
  · intro i
    rw [anticommutator, he]
  · rw [commutator_det, he]
  · change IsCoprime ((x a).a : ℤ) (-((x a).b : ℤ) - (x a).b)
    rw [show -((x a).b : ℤ) - (x a).b = -(2 * ((x a).b : ℤ)) by ring]
    exact (x a).cop.neg_right
  · intro i h
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) h
    change ((x i).a : ℤ) + (x a).a = 0 at h'
    have := (x i).lt
    omega

/-- If the matrix of `q` times `G` equals `G` times the matrix of `p`, then the
two entries of `G (p.root t,1)` satisfy the slope equation for `q.root t`
whenever `t² = n`. -/
theorem map_root {G : Matrix (Fin 2) (Fin 2) ℤ} (hg : q.mat * G = G * p.mat)
    {t : ℝ} (ht : t ^ 2 = n) :
    (G 0 0 : ℝ) * p.root t + G 0 1 = q.root t * ((G 1 0 : ℝ) * p.root t + G 1 1) := by
  have h (j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M 1 j : ℝ)) hg
  have h₀ := h 0
  have h₁ := h 1
  simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, cons_val_zero,
    cons_val_one, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_neg] at h₀ h₁
  have hp := p.a_pos
  have hq := q.a_pos
  unfold root
  field_simp
  linear_combination (t - p.b) * h₀ + (p.a : ℝ) * h₁ + (G 1 0 : ℝ) * (p.real_disc - ht)

/-- Equality of the integral matrices determines the residue data. -/
theorem mat_injective : Function.Injective (mat (n := n)) := by
  rintro ⟨a, b, c, h, hd, hc⟩ ⟨d, e, f, h', hd', hc'⟩ he
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) he
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) he
  have he' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) he
  simp only [mat, Matrix.of_apply, cons_val_zero, cons_val_one, Int.natCast_inj,
    neg_inj] at ha hb he'
  subst d e f
  rfl

end RootDatum
end MathlibExt.NumberTheory.BoundedTernary
