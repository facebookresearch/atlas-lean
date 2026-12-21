/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.SquareModEight

/-!
# Fundamental units and the period of a square root

The unimodular basis of consecutive convergents identifies period returns with Pell norms of
absolute value one. Passing from the integer-coefficient order to half-integer coefficients can
replace its least positive unit greater than one by a cube root.
-/

namespace MetaMathlibExt
namespace FundamentalUnitCF

open GenContFract

private def period (s : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, (GenContFract.of s).partDens.get? (k + n) = (GenContFract.of s).partDens.get? k

private noncomputable def tail (s : ℝ) (n : ℕ) := (fun z : ℝ => (Int.fract z)⁻¹)^[n] s

private theorem tail_step (s : ℝ) (n : ℕ) : tail s (n + 1) = (Int.fract (tail s n))⁻¹ :=
  Function.iterate_succ_apply' _ _ _

private theorem tail_shift (s : ℝ) (i j : ℕ) : tail (tail s i) j = tail s (j + i) :=
  (Function.iterate_add_apply _ _ _ _).symm

private theorem tail_irr {s : ℝ} (hs : Irrational s) (n : ℕ) : Irrational (tail s n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [tail_step]
    apply Irrational.inv
    change Irrational (tail s n - (⌊tail s n⌋ : ℝ))
    exact ih.sub_intCast _

private theorem tail_gt {s : ℝ} (hs : Irrational s) (n : ℕ) : 1 < tail s (n + 1) := by
  rw [tail_step]
  apply (one_lt_inv₀ _).mpr (Int.fract_lt_one _)
  apply (Int.fract_nonneg _).lt_of_ne'
  intro hz
  apply tail_irr hs n
  refine ⟨(⌊tail s n⌋ : ℚ), ?_⟩
  simpa [hz] using Int.floor_add_fract (tail s n)

private theorem digit_pair {s : ℝ} (hs : Irrational s) (i : ℕ) :
    (GenContFract.of s).s.get? i = some ⟨1, (⌊tail s (i + 1)⌋ : ℝ)⟩ := by
  have stream (k : ℕ) : IntFractPair.stream s k = some (IntFractPair.of (tail s k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hn : Int.fract (tail s k) ≠ 0 := by
        intro he
        have h := tail_gt hs k
        rw [tail_step, he, inv_zero] at h
        linarith
      rw [tail_step]
      exact IntFractPair.stream_succ_of_some ih hn
  exact get?_of_eq_some_of_succ_get?_intFractPair_stream (stream (i + 1))

private theorem digit_eq {s : ℝ} (hs : Irrational s) (i : ℕ) :
    (GenContFract.of s).partDens.get? i = some (⌊tail s (i + 1)⌋ : ℝ) :=
  partDen_eq_s_b (digit_pair hs i)

private theorem eq_of_digits {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (h : ∀ n, ⌊tail x n⌋ = ⌊tail y n⌋) : x = y := by
  have he : GenContFract.of x = GenContFract.of y := by
    apply GenContFract.ext
    · simp only [of_h_eq_floor]
      exact_mod_cast h 0
    · apply Stream'.Seq.ext
      intro n
      rw [digit_pair hx, digit_pair hy, h]
  have ht := of_convergence x
  rw [he] at ht
  exact tendsto_nhds_unique ht (of_convergence y)

private theorem period_iff_translate {s : ℝ} (hs : Irrational s) (n : ℕ) :
    period s n ↔ ∃ z : ℤ, tail s n = s + z := by
  have hret : period s n ↔ tail s (n + 1) = tail s 1 := by
    constructor
    · intro h
      apply eq_of_digits (tail_irr hs _) (tail_irr hs _)
      intro i
      have hi := h i
      rw [digit_eq hs, digit_eq hs] at hi
      simp only [tail_shift, ← Nat.add_assoc]
      exact_mod_cast Option.some.inj hi
    · intro he i
      have hi := congrArg (fun t => ⌊tail t i⌋) he
      simp only [tail_shift, ← Nat.add_assoc] at hi
      rw [digit_eq hs, digit_eq hs, hi]
  rw [hret, tail_step, show tail s 1 = (Int.fract s)⁻¹ from rfl, inv_inj]
  constructor
  · intro h
    refine ⟨⌊tail s n⌋ - ⌊s⌋, ?_⟩
    unfold Int.fract at h
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    simp [hz]

-- A continuant column includes the initial column (1,0) before the first digit.
private noncomputable def col (s : ℝ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (⌊s⌋, 1)
  | n + 2 => let a := ⌊tail s (n + 1)⌋
             (a * (col s (n + 1)).1 + (col s n).1, a * (col s (n + 1)).2 + (col s n).2)

private theorem col_cast {s : ℝ} (hs : Irrational s) (n : ℕ) :
    ((col s n).1 : ℝ) = ((GenContFract.of s).contsAux n).a ∧
    ((col s n).2 : ℝ) = ((GenContFract.of s).contsAux n).b := by
  induction n using Nat.twoStepInduction with
  | zero => simp [col]
  | one => simp [col, of_h_eq_floor]
  | more n ih jh =>
    rw [contsAux_recurrence (digit_pair hs n) rfl rfl]
    simp [col, ← ih.1, ← ih.2, ← jh.1, ← jh.2]

private def det (A B : ℤ × ℤ) := A.1 * B.2 - A.2 * B.1

private def norm (d : ℕ) (A : ℤ × ℤ) := A.1 ^ 2 - (d : ℤ) * A.2 ^ 2

private def val (s : ℝ) (A : ℤ × ℤ) : ℝ := A.1 + A.2 * s

private theorem det_sign (s : ℝ) (n : ℕ) :
    det (col s (n + 1)) (col s n) = 1 ∨ det (col s (n + 1)) (col s n) = -1 := by
  induction n with
  | zero => simp [det, col]
  | succ n ih =>
    have h : det (col s (n + 2)) (col s (n + 1)) = -det (col s (n + 1)) (col s n) := by
      change (_ * _ + _) * _ - (_ * _ + _) * _ = -(_ * _ - _ * _)
      ring
    rcases ih with h' | h' <;> simp [h, h']

private theorem col_bounds {s : ℝ} (hs : Irrational s) (hs1 : 1 < s) (n : ℕ) :
    1 ≤ (col s n).1 ∧ 0 ≤ (col s n).2 ∧
    (col s n).1 ≤ (col s (n + 1)).1 ∧ (col s n).2 ≤ (col s (n + 1)).2 ∧
    1 ≤ (col s (n + 1)).2 := by
  induction n with
  | zero =>
    have hf : 1 ≤ ⌊s⌋ := Int.le_floor.mpr (by simpa using hs1.le)
    simpa [col] using hf
  | succ n ih =>
    obtain ⟨hp, hq, hr, ht, hq1⟩ := ih
    have ha : 1 ≤ ⌊tail s (n + 1)⌋ := Int.le_floor.mpr (by simpa using (tail_gt hs n).le)
    have hp1 := hp.trans hr
    have h1 := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hp1)
    have h2 := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hq1)
    change _ ∧ _ ∧ _ ≤ _ * _ + _ ∧ _ ≤ _ * _ + _ ∧ 1 ≤ _ * _ + _
    omega

private theorem mobius {s : ℝ} (hs : Irrational s) (n : ℕ) :
    val (-s) (col s (n + 1)) * tail s (n + 1) + val (-s) (col s n) = 0 := by
  induction n with
  | zero =>
    have h := tail_gt hs 0
    rw [tail_step] at h ⊢
    have hn : Int.fract s ≠ 0 := by
      intro hz
      change 1 < (Int.fract s)⁻¹ at h
      rw [hz, inv_zero] at h
      linarith
    simpa [col, val, tail, Int.fract, sub_eq_add_neg, neg_mul, add_comm, add_left_comm] using
      (show ((⌊s⌋ : ℝ) - s) * (Int.fract s)⁻¹ + 1 = 0 by
        rw [show (⌊s⌋ : ℝ) - s = -Int.fract s by unfold Int.fract; ring, neg_mul,
          mul_inv_cancel₀ hn]; ring)
  | succ n ih =>
    let t := tail s (n + 1)
    have hf : Int.fract t ≠ 0 := by
      intro h
      have ht := tail_gt hs (n + 1)
      simp only [tail_step s (n + 1), show tail s (n + 1) = t from rfl, h, inv_zero] at ht
      linarith
    have hv : val (-s) (col s (n + 2)) = (⌊t⌋ : ℝ) * val (-s) (col s (n + 1)) +
        val (-s) (col s n) := by
      change ((⌊t⌋ * _ + _ : ℤ) : ℝ) + ((⌊t⌋ * _ + _ : ℤ) : ℝ) * -s = _
      push_cast
      unfold val
      ring
    rw [hv, tail_step s (n + 1)]
    change (_ * _ + _) * (Int.fract t)⁻¹ + _ = 0
    field_simp [hf]
    change val (-s) (col s (n + 1)) * t + val (-s) (col s n) = 0 at ih
    unfold Int.fract
    linear_combination ih

private theorem coeff_zero {s : ℝ} (hs : Irrational s) {a b : ℤ}
    (h : (a : ℝ) * s = b) : a = 0 := by
  by_contra ha
  apply hs
  refine ⟨(b : ℚ) / a, ?_⟩
  push_cast
  exact (div_eq_iff (by exact_mod_cast ha : (a : ℝ) ≠ 0)).mpr (by linarith)

-- Rationalizing the complete quotient gives coefficient det/norm on the square root.
private theorem return_norm {d : ℕ} {s : ℝ} (hs : Irrational s) (hs1 : 1 < s)
    (hsq : s ^ 2 = d) (n : ℕ) :
    period s (n + 1) ↔ norm d (col s (n + 1)) = 1 ∨ norm d (col s (n + 1)) = -1 := by
  let A := col s (n + 1)
  let B := col s n
  let w := tail s (n + 1)
  let N := norm d A
  let D := det A B
  let M := (d : ℤ) * A.2 * B.2 - A.1 * B.1
  have h := mobius hs n
  change ((A.1 : ℝ) + A.2 * -s) * w + (B.1 + B.2 * -s) = 0 at h
  have hlin : (N : ℝ) * w = M + D * s := by
    dsimp only [N, M, D, norm, det]
    push_cast
    linear_combination (A.1 + (A.2 : ℝ) * s) * h +
      ((A.2 : ℝ) ^ 2 * w + A.2 * B.2) * hsq
  have hsign : (N : ℝ) * ((A.2 : ℝ) * w + B.2) = D * (A.1 + A.2 * s) := by
    dsimp only [N, D, norm, det]
    push_cast
    linear_combination (A.2 : ℝ) * (A.1 + (A.2 : ℝ) * s) * h +
      ((A.2 : ℝ) ^ 3 * w + (A.2 : ℝ) ^ 2 * B.2) * hsq
  have hD : D = 1 ∨ D = -1 := det_sign s n
  rw [period_iff_translate hs]
  change (∃ z : ℤ, w = s + z) ↔ N = 1 ∨ N = -1
  constructor
  · rintro ⟨z, hz⟩
    rw [hz] at hlin
    have e : N - D = 0 := coeff_zero hs (b := M - N * z) (by push_cast; linarith)
    rwa [show N = D by omega]
  · intro hN
    have ⟨hp, hq, hr, _, ht⟩ := col_bounds hs hs1 n
    have hp' : (0 : ℝ) < A.1 := by exact_mod_cast (show 0 < A.1 by dsimp [A]; omega)
    have hq' : (0 : ℝ) < A.2 := by exact_mod_cast (zero_lt_one.trans_le ht)
    have ht' : (0 : ℝ) ≤ B.2 := by exact_mod_cast hq
    have hw : 0 < w := zero_lt_one.trans (tail_gt hs n)
    have hs' : 0 < s := zero_lt_one.trans hs1
    have hpw : 0 < (A.2 : ℝ) * w + B.2 := by positivity
    have hpv : 0 < (A.1 : ℝ) + A.2 * s := by positivity
    rcases hN with hn | hn <;> rcases hD with hd | hd <;>
      simp only [hn, hd, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hsign hlin
    · exact ⟨M, by linarith⟩
    · linarith
    · linarith
    · exact ⟨-M, by push_cast; linarith⟩

private theorem pell_conv {s : ℝ} {d : ℕ} {a b : ℤ} (hs : 1 < s) (hsq : s ^ 2 = d)
    (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 - (d : ℤ) * b ^ 2 = 1 ∨ a ^ 2 - (d : ℤ) * b ^ 2 = -1) :
    ∃ n, (GenContFract.of s).convs n = (a : ℝ) / b := by
  let r := Rat.divInt a b
  have hr : (r : ℝ) = (a : ℝ) / b := by simp [r, Rat.divInt_eq_div]
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hab : b ≤ a := by
    by_contra! hlt
    have hba := mul_self_lt_mul_self (by omega : 0 ≤ a) hlt
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    have hb2 := mul_le_mul_of_nonneg_right hd' (sq_nonneg b)
    rcases h with h | h <;> nlinarith [sq_nonneg (b - 1)]
  have hsum : 2 < (r : ℝ) + s := by
    have hr1 : (1 : ℝ) ≤ r := by
      rw [hr, le_div_iff₀ hb', one_mul]
      exact_mod_cast hab
    linarith
  have hprod : |s - (r : ℝ)| * ((r : ℝ) + s) * (b : ℝ) ^ 2 = 1 := by
    have h' : (s - (r : ℝ)) * (r + s) * (b : ℝ) ^ 2 = -((a : ℝ) ^ 2 - d * (b : ℝ) ^ 2) := by
      rw [hr]
      field_simp
      linear_combination (b : ℝ) ^ 2 * hsq
    have he := congrArg abs h'
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < (r : ℝ) + s),
      abs_of_nonneg (sq_nonneg (b : ℝ)), abs_neg] at he
    have hR : (a : ℝ) ^ 2 - d * (b : ℝ) ^ 2 = 1 ∨
        (a : ℝ) ^ 2 - d * (b : ℝ) ^ 2 = -1 := by exact_mod_cast h
    rcases hR with hR | hR <;> simpa [hR] using he
  have hden : (r.den : ℝ) ≤ b := by exact_mod_cast Int.le_of_dvd hb (Rat.den_dvd a b)
  rw [← hr]
  apply Real.exists_convs_eq_rat
  calc
    |s - (r : ℝ)| = 1 / (((r : ℝ) + s) * (b : ℝ) ^ 2) :=
      (eq_div_iff (mul_ne_zero (by linarith) (pow_ne_zero _ hb'.ne'))).mpr
        (by simpa only [← mul_assoc] using hprod)
    _ < 1 / (2 * (b : ℝ) ^ 2) := one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_right hsum (sq_pos_of_pos hb'))
    _ ≤ 1 / (2 * (r.den : ℝ) ^ 2) := by gcongr

private theorem coordinates {d : ℕ} {A B : ℤ × ℤ} {a b : ℤ}
    (hD : det A B = 1 ∨ det A B = -1) (hq : 0 < A.2) (hb : 0 < b)
    (he : a * A.2 = b * A.1)
    (hN : a ^ 2 - (d : ℤ) * b ^ 2 = 1 ∨ a ^ 2 - (d : ℤ) * b ^ 2 = -1) :
    a = A.1 ∧ b = A.2 := by
  let m := det A B * (a * B.2 - b * B.1)
  have hsq : det A B ^ 2 = 1 := by rcases hD with h | h <;> simp [h]
  have h1 : a = m * A.1 := by
    dsimp [m, det] at *
    linear_combination -a * hsq - (A.1 * B.2 - A.2 * B.1) * B.1 * he
  have h2 : b = m * A.2 := by
    dsimp [m, det] at *
    linear_combination -b * hsq - (A.1 * B.2 - A.2 * B.1) * B.2 * he
  have hm : 0 < m := by by_contra! h; linarith [mul_nonpos_of_nonpos_of_nonneg h hq.le]
  have hmdiv : m ∣ a ^ 2 - (d : ℤ) * b ^ 2 :=
    ⟨m * (A.1 ^ 2 - (d : ℤ) * A.2 ^ 2), by rw [h1, h2]; ring⟩
  have hu : IsUnit m := by
    apply isUnit_of_dvd_one
    rcases hN with h | h <;> simpa [h] using hmdiv
  have hm1 : m = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> omega
  simpa [hm1] using And.intro h1 h2

private theorem positive_coords {s : ℝ} {a b : ℤ} (hs : 0 < s) (hu : 1 < (a : ℝ) + b * s)
    (hn : ((a : ℝ) + b * s) * (a - b * s) = 1 ∨ ((a : ℝ) + b * s) * (a - b * s) = -1) :
    0 < a ∧ 0 < b := by
  have hlow : -1 < (a : ℝ) - b * s := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h (zero_lt_one.trans hu).le
    rcases hn with hn | hn <;> linarith
  have hhigh : (a : ℝ) - b * s < 1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h (zero_lt_one.trans hu).le
    rcases hn with hn | hn <;> linarith
  constructor
  · exact_mod_cast (show 0 < (a : ℝ) by linarith)
  · exact_mod_cast ((mul_pos_iff_of_pos_right hs).mp (show 0 < (b : ℝ) * s by linarith))

private def whole (d : ℕ) (s u : ℝ) : Prop :=
  ∃ a b : ℤ, (norm d (a, b) = 1 ∨ norm d (a, b) = -1) ∧ u = val s (a, b)

private theorem least_whole {d : ℕ} {s : ℝ} (hs : Irrational s) (hs1 : 1 < s)
    (hsq : s ^ 2 = d) (hd : 2 ≤ d) {i : ℕ}
    (hl : IsLeast {n : ℕ | 0 < n ∧ period s n} (i + 1)) :
    IsLeast {u : ℝ | 1 < u ∧ whole d s u} (val s (col s (i + 1))) := by
  have hnorm := (return_norm hs hs1 hsq i).mp hl.1.2
  obtain ⟨hp, _, hpp, _, hq⟩ := col_bounds hs hs1 i
  have hp' : (1 : ℝ) ≤ (col s (i + 1)).1 := by exact_mod_cast hp.trans hpp
  have hq' : (0 : ℝ) < (col s (i + 1)).2 := by exact_mod_cast (zero_lt_one.trans_le hq)
  refine ⟨⟨by unfold val; linarith [mul_pos hq' (zero_lt_one.trans hs1)],
    (col s (i + 1)).1, (col s (i + 1)).2, hnorm, rfl⟩, ?_⟩
  rintro u ⟨hu, a, b, hn, rfl⟩
  change 1 < (a : ℝ) + b * s at hu
  change a ^ 2 - (d : ℤ) * b ^ 2 = 1 ∨ a ^ 2 - (d : ℤ) * b ^ 2 = -1 at hn
  have hf : ((a : ℝ) + b * s) * (a - b * s) = a ^ 2 - (d : ℝ) * b ^ 2 := by
    linear_combination -(b : ℝ) ^ 2 * hsq
  obtain ⟨ha, hb⟩ := positive_coords (zero_lt_one.trans hs1) hu (by rw [hf]; exact_mod_cast hn)
  obtain ⟨j, hj⟩ := pell_conv hs1 hsq hd ha hb hn
  obtain ⟨hP, hQ⟩ := col_cast hs (j + 1)
  have hqj := (col_bounds hs hs1 j).2.2.2.2
  rw [conv_eq_num_div_den] at hj
  change ((GenContFract.of s).contsAux (j + 1)).a /
    ((GenContFract.of s).contsAux (j + 1)).b = _ at hj
  rw [← hP, ← hQ] at hj
  obtain ⟨he₁, he₂⟩ := coordinates (det_sign s j) (zero_lt_one.trans_le hqj) hb (by
    have hc := (div_eq_div_iff (by exact_mod_cast hb.ne')
      (by exact_mod_cast (zero_lt_one.trans_le hqj).ne')).mp hj.symm
    rw [mul_comm b]
    exact_mod_cast hc) hn
  have hper := (return_norm hs hs1 hsq j).mpr (by simpa [norm, ← he₁, ← he₂] using hn)
  have hij := hl.2 (show j + 1 ∈ {n : ℕ | 0 < n ∧ period s n} from ⟨by omega, hper⟩)
  have hmono : Monotone (fun n => val s (col s n)) := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨_, _, h1, h2, _⟩ := col_bounds hs hs1 n
    apply add_le_add (by exact_mod_cast h1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by linarith)
  simpa [val, he₁, he₂] using hmono hij

-- Both real embeddings are retained, so multiplication and inversion preserve the norm.
private def rep (s : ℝ) (k : ℤ) (u : ℝ) : Prop :=
  ∃ (x y : ℤ) (v : ℝ), k * u = x + y * s ∧ k * v = x - y * s ∧ (u * v) ^ 2 = 1

private theorem rep_iff {s : ℝ} {d : ℕ} (hs : s ^ 2 = d) {k : ℤ} (hk : k ≠ 0) (u : ℝ) :
    rep s k u ↔ ∃ x y : ℤ, (norm d (x, y) = k ^ 2 ∨ norm d (x, y) = -(k ^ 2)) ∧
      (k : ℝ) * u = x + y * s := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have identity (x y : ℤ) (v : ℝ) (hu : (k : ℝ) * u = x + y * s)
      (hv : (k : ℝ) * v = x - y * s) : (k : ℝ) ^ 2 * (u * v) = (norm d (x, y) : ℝ) := by
    change _ = ((x ^ 2 - (d : ℤ) * y ^ 2 : ℤ) : ℝ)
    push_cast
    linear_combination (k : ℝ) * v * hu + ((x : ℝ) + y * s) * hv - (y : ℝ) ^ 2 * hs
  constructor
  · rintro ⟨x, y, v, hu, hv, hn⟩
    refine ⟨x, y, ?_, hu⟩
    have he := identity x y v hu hv
    rcases sq_eq_one_iff.mp hn with h | h
    · left; rw [h, mul_one] at he; exact_mod_cast he.symm
    · right; rw [h, mul_neg_one] at he; exact_mod_cast he.symm
  · rintro ⟨x, y, hn, hu⟩
    let v : ℝ := (x - y * s) / k
    have hv : (k : ℝ) * v = x - y * s := by dsimp [v]; field_simp
    refine ⟨x, y, v, hu, hv, sq_eq_one_iff.mpr ?_⟩
    have he := identity x y v hu hv
    rcases hn with h | h
    · left; apply mul_left_cancel₀ (pow_ne_zero 2 hk' : (k : ℝ)^2 ≠ 0)
      simpa [h] using he
    · right; apply mul_left_cancel₀ (pow_ne_zero 2 hk' : (k : ℝ)^2 ≠ 0)
      simpa [h] using he

private theorem rep_one {s : ℝ} {d : ℕ} (hs : s ^ 2 = d) (u : ℝ) :
    rep s 1 u ↔ whole d s u := by
  simp [rep_iff hs (one_ne_zero : (1 : ℤ) ≠ 0), whole, val]

private theorem rep_two {s : ℝ} {d : ℕ} (hs : s ^ 2 = d) (u : ℝ) :
    rep s 2 u ↔ ∃ x y : ℤ, (x ^ 2 - d * y ^ 2 = 4 ∨ x ^ 2 - d * y ^ 2 = -4) ∧
      u = (x + y * s) / 2 := by
  rw [rep_iff hs (by decide : (2 : ℤ) ≠ 0)]
  norm_num [norm, eq_div_iff, mul_comm (2 : ℝ)]

private theorem double_rep {s u : ℝ} (h : rep s 1 u) : rep s 2 u := by
  obtain ⟨x, y, v, hu, hv, hn⟩ := h
  norm_num at hu hv
  refine ⟨2 * x, 2 * y, v, ?_, ?_, hn⟩ <;> push_cast <;> linarith

private theorem quotient_rep {d : ℕ} {s u w : ℝ} (hs : s ^ 2 = d)
    (hu : rep s 2 u) (hw : rep s 1 w) : rep s 2 (u / w) := by
  obtain ⟨x, y, v, h₁, h₂, hn⟩ := hu
  obtain ⟨a, b, t, h₃, h₄, hm⟩ := hw
  norm_num at h₁ h₂ h₃ h₄
  obtain ⟨e, he, ht⟩ : ∃ e : ℤ, e ^ 2 = 1 ∧ w * t = e := by
    rcases sq_eq_one_iff.mp hm with h | h
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨-1, by decide, by simpa using h⟩
  have hwt : w * t ≠ 0 := by intro h; simp [h] at hm
  have he' : (e : ℝ) ^ 2 = 1 := by exact_mod_cast he
  have hu' : u / w = (e : ℝ) * (u * t) := by
    apply (div_eq_iff (left_ne_zero_of_mul hwt)).mpr
    linear_combination -u * (e : ℝ) * ht - u * he'
  have hv' : v / t = (e : ℝ) * (v * w) := by
    apply (div_eq_iff (right_ne_zero_of_mul hwt)).mpr
    linear_combination -v * (e : ℝ) * ht - v * he'
  refine ⟨e * (x * a - (d : ℤ) * y * b), e * (a * y - x * b), v / t, ?_, ?_, ?_⟩
  · rw [hu']
    push_cast
    linear_combination (e : ℝ) * t * h₁ + e * (x + (y : ℝ) * s) * h₄ -
      e * (y : ℝ) * b * hs
  · rw [hv']
    push_cast
    linear_combination (e : ℝ) * w * h₂ + e * (x - (y : ℝ) * s) * h₃ -
      e * (y : ℝ) * b * hs
  · rw [div_mul_div_comm, div_pow, hn, hm, div_one]

private theorem parity {d : ℕ} (hd : Squarefree d) {x y : ℤ}
    (hn : x ^ 2 - (d : ℤ) * y ^ 2 = 4 ∨ x ^ 2 - (d : ℤ) * y ^ 2 = -4) :
    (x % 2 = 0 ∧ y % 2 = 0) ∨ (x % 2 = 1 ∧ y % 2 = 1 ∧ d % 8 = 5) := by
  have hd4 : ¬ 4 ∣ d := by
    exact (Nat.squarefree_iff_prime_squarefree.mp hd 2 Nat.prime_two)
  have h4 : (x ^ 2 - (d : ℤ) * y ^ 2) % 4 = 0 := by rcases hn with h | h <;> simp [h]
  rw [Int.sub_emod, Int.mul_emod, Int.sq_emod_four, Int.sq_emod_four] at h4
  by_cases hy : y % 2 = 0
  · left; simp [hy] at h4; omega
  have hy' : y % 2 = 1 := by omega
  have hx' : x % 2 = 1 := by
    rw [hy', mul_one] at h4
    omega
  right; refine ⟨hx', hy', ?_⟩
  have hx8 := Int.sq_emod_eight x
  have hy8 := Int.sq_emod_eight y
  have hx4 := Int.sq_emod_four x
  have hy4 := Int.sq_emod_four y
  have hn8 : (x ^ 2 - (d : ℤ) * y ^ 2) % 8 = 4 := by rcases hn with h | h <;> simp [h]
  rw [Int.sub_emod, Int.mul_emod, show x ^ 2 % 8 = 1 by omega,
    show y ^ 2 % 8 = 1 by omega, mul_one] at hn8
  omega

-- A half-integral unit between consecutive powers below the cube is ruled out by minimality:
-- divide the *upper* power by the candidate, whose coefficients are integral.
private theorem compare_orders {s ε U : ℝ} {d : ℕ} (hs : Irrational s) (hsq : s ^ 2 = d)
    (hd : Squarefree d) (hε : IsLeast {u : ℝ | 1 < u ∧ rep s 2 u} ε)
    (hU : IsLeast {u : ℝ | 1 < u ∧ whole d s u} U) : U = ε ∨ (U = ε ^ 3 ∧ d % 8 = 5) := by
  obtain ⟨e1, he⟩ := hε.1
  obtain ⟨u1, hu⟩ := hU.1
  have hu' := (rep_one hsq _).mpr hu
  have hle : ε ≤ U := hε.2 ⟨u1, double_rep hu'⟩
  obtain ⟨x, y, hn, hv⟩ := (rep_two hsq ε).mp he
  obtain ⟨σ, hσ, hx⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ x ^ 2 - (d : ℤ) * y ^ 2 = 4 * σ := by
    rcases hn with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  let η := (x : ℝ) - ε
  have tr : ε + η = x := by dsimp [η]; ring
  have h₁ : 2 * ε = (x : ℝ) + y * s := by linarith
  have h₂ : 2 * η = (x : ℝ) - y * s := by linarith
  have hσ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  have hN : ε * η = σ := by
    have hxr : (x : ℝ) ^ 2 - d * (y : ℝ) ^ 2 = 4 * σ := by exact_mod_cast hx
    linear_combination η / 2 * h₁ + ((x : ℝ) + y * s) / 4 * h₂ + hxr / 4 -
      ((y : ℝ) ^ 2 / 4) * hsq
  have rec2 (z t : ℝ) (ht : z + t = x) (hn' : z * t = σ) : z ^ 2 = x * z - σ := by
    linear_combination z * ht - hn'
  have rec3 (z : ℝ) (hz : z ^ 2 = x * z - σ) : z ^ 3 = ((x : ℝ) ^ 2 - σ) * z - x * σ := by
    linear_combination (z + x) * hz
  have he2 := rec2 ε η tr hN
  have ht2 := rec2 η ε (by linarith) (by rwa [mul_comm])
  have powN (n : ℕ) : (ε ^ n * η ^ n) ^ 2 = 1 := by rw [← mul_pow, hN, pow_right_comm, hσ2, one_pow]
  rcases parity hd hn with ⟨hx0, hy0⟩ | ⟨hx1, hy1, hd8⟩
  · left; apply le_antisymm (hU.2 ⟨e1, (rep_one hsq _).mp ?_⟩) hle
    refine ⟨x / 2, y / 2, η, ?_, ?_, by rw [hN, hσ2]⟩ <;> norm_num
    all_goals
      have hxx : (x : ℝ) = 2 * ((x / 2 : ℤ) : ℝ) := by
        exact_mod_cast (show x = 2 * (x / 2) by omega)
      have hyy : (y : ℝ) = 2 * ((y / 2 : ℤ) : ℝ) := by
        exact_mod_cast (show y = 2 * (y / 2) by omega)
      rw [hxx, hyy] at h₁ h₂
      linarith
  · have hhalf2 : rep s 2 (ε ^ 2) := by
      refine ⟨x ^ 2 - 2 * σ, x * y, η ^ 2, ?_, ?_, powN 2⟩ <;> push_cast
      · linear_combination 2 * he2 + (x : ℝ) * h₁
      · linear_combination 2 * ht2 + (x : ℝ) * h₂
    let k := (x ^ 2 - σ) / 2
    have hk : x ^ 2 - σ = 2 * k := by
      have hh := Int.sq_emod_two x
      dsimp only [k]; rcases hσ with h | h <;> omega
    have hk' : (x : ℝ) ^ 2 - σ = 2 * k := by exact_mod_cast hk
    have hwhole3 : rep s 1 (ε ^ 3) := by
      refine ⟨k * x - x * σ, k * y, η ^ 3, ?_, ?_, powN 3⟩ <;> push_cast
      · linear_combination rec3 ε he2 + ε * hk' + (k : ℝ) * h₁
      · linear_combination rec3 η ht2 + η * hk' + (k : ℝ) * h₂
    have hle3 : U ≤ ε ^ 3 := hU.2 ⟨one_lt_pow₀ e1 (by decide), (rep_one hsq _).mp hwhole3⟩
    have hgap {n : ℕ} (hm : rep s 2 (ε ^ (n + 1))) (hlo : ε ^ n < U) : ε ^ (n + 1) ≤ U := by
      by_contra! hi
      have hu0 := zero_lt_one.trans u1
      have hmin := hε.2 ⟨(one_lt_div hu0).mpr hi, quotient_rep hsq hm hu'⟩
      have hh : U * ε ≤ ε ^ n * ε := by
        simpa [pow_succ, mul_comm U ε] using (le_div_iff₀ hu0).mp hmin
      exact (not_le_of_gt hlo) ((mul_le_mul_iff_left₀ (zero_lt_one.trans e1)).mp hh)
    rcases hle.eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    have h2le : ε ^ 2 ≤ U := hgap (n := 1) hhalf2 (by simpa using hlt)
    have hne : ε ^ 2 ≠ U := by
      obtain ⟨a, b, _, huval⟩ := hu
      change U = (a : ℝ) + b * s at huval
      intro h
      have hh : (2 * b - x * y : ℤ) = 0 := coeff_zero hs (b := x ^ 2 - 2 * σ - 2 * a) (by
        push_cast
        linear_combination -2 * h - 2 * huval + 2 * he2 + (x : ℝ) * h₁)
      have hodd : (x * y) % 2 = 1 := by rw [Int.mul_emod, hx1, hy1]; decide
      omega
    exact Or.inr ⟨le_antisymm hle3 (hgap (n := 2) (double_rep hwhole3) (h2le.lt_of_ne hne)), hd8⟩

end FundamentalUnitCF

open FundamentalUnitCF



/-- **Fundamental unit from the period of $\sqrt{d}$.** Let $d \ge 2$ be a squarefree integer, let
$\varepsilon$ be the least real number $u > 1$ of the form $u = (x + y\sqrt{d})/2$ with
$x, y \in \mathbb{Z}$ and $x^2 - d y^2 = \pm 4$ (the fundamental unit of $\mathbb{Q}(\sqrt{d})$),
let $\sqrt{d} = [a_0; a_1, a_2, \dots]$ be the regular continued fraction of $\sqrt{d}$, with
convergents $p_k / q_k$ (so $p_0 = a_0$ and $q_0 = 1$), and let $l$ be the least positive integer
such that $a_{k+l} = a_k$ for all $k \ge 1$. Then $p_{l-1} + q_{l-1}\sqrt{d} = \varepsilon$, or
$p_{l-1} + q_{l-1}\sqrt{d} = \varepsilon^3$ and $d \equiv 5 \pmod 8$.

For squarefree $d$ the numbers $(x + y\sqrt{d})/2$ above are exactly the units of the ring of
integers of $\mathbb{Q}(\sqrt{d})$. The paper's positive squarefree $d$ is restricted to $d \ge 2$,
since $\mathbb{Q}(\sqrt{1})$ is not a quadratic field.

Source: Jun Ho Lee, *Classification for Existence of the Continued Fraction Expansions of √D and
(1 + √D)/2*, INTEGERS 24 (2024), Article A50, Theorem 1 (`integers-2024-A50-thm-1`). -/
public theorem fundamentalUnit_eq_convergent_or_cube (d : ℕ) (hd : Squarefree d)
    (hd2 : 2 ≤ d) (ε : ℝ)
    (hε : IsLeast {u : ℝ | 1 < u ∧ ∃ x y : ℤ,
      (x ^ 2 - d * y ^ 2 = 4 ∨ x ^ 2 - d * y ^ 2 = -4) ∧ u = (x + y * √(d : ℝ)) / 2} ε)
    (l : ℕ) (hl : IsLeast {l : ℕ | 0 < l ∧ ∀ k : ℕ,
      (GenContFract.of √(d : ℝ)).partDens.get? (k + l) =
        (GenContFract.of √(d : ℝ)).partDens.get? k} l) :
    (GenContFract.of √(d : ℝ)).nums (l - 1) + (GenContFract.of √(d : ℝ)).dens (l - 1) * √(d : ℝ) =
        ε ∨
      ((GenContFract.of √(d : ℝ)).nums (l - 1) +
          (GenContFract.of √(d : ℝ)).dens (l - 1) * √(d : ℝ) = ε ^ 3 ∧ d % 8 = 5) := by
  let s := √(d : ℝ)
  have hsq : s ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hs1 : 1 < s := by
    have h0 : 0 ≤ s := Real.sqrt_nonneg _
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    by_contra! h
    nlinarith [mul_self_le_mul_self h0 h]
  have hns : ¬ IsSquare d := by
    rintro ⟨w, rfl⟩
    have hw := Nat.isUnit_iff.mp (hd w (dvd_refl _))
    simp [hw] at hd2
  have hs : Irrational s := by
    change Irrational √(d : ℝ)
    exact irrational_sqrt_natCast_iff.mpr hns
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.1.1.ne'
  have he : IsLeast {u : ℝ | 1 < u ∧ rep s 2 u} ε := by
    simpa only [rep_two hsq, s] using hε
  have h := compare_orders hs hsq hd he (least_whole hs hs1 hsq hd2 hl)
  obtain ⟨hp, hq⟩ := col_cast hs (i + 1)
  change ((col s (i + 1)).1 : ℝ) = (GenContFract.of s).nums i at hp
  change ((col s (i + 1)).2 : ℝ) = (GenContFract.of s).dens i at hq
  rw [show i.succ - 1 = i by omega]
  simpa only [val, hp, hq, s] using h

end MetaMathlibExt
