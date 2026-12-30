/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Projecting away from a nearly null column

For the form `2xz - y²` and a first column `(1, 0, q/2)` with `q ≠ 0`, use
the transverse coordinates `y` and `t = z - qx/2`. Consider the isometries of
`y² + t²/q` with parameters `a = √(1 - qb²)` for all `b` with `qb² ≤ 1`.
Two independent lattice vectors cannot both be shorter than the square
root of the covolume. If every position has a nonzero vector below a
fixed smaller cutoff, connectedness forces a single lattice direction
to stay short along this entire path.

For negative `q` this is impossible. For positive `q` the direction gives a
negative value, with an explicit bound in terms of the length cutoff and `q`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- Express a pair of integers as a common factor times the first column of a
determinant-one integral matrix, using `Int.gcd_eq_gcd_ab`. -/
theorem factor_pair (m n : ℤ) :
    ∃ d i j k l : ℤ, m = d * i ∧ n = d * j ∧ i * l - j * k = 1 := by
  obtain ⟨i, hi⟩ := Int.gcd_dvd_left m n
  obtain ⟨j, hj⟩ := Int.gcd_dvd_right m n
  by_cases h : (m.gcd n : ℤ) = 0
  · rw [h, zero_mul] at hi hj
    exact ⟨0, 1, 0, 0, 1, by simpa, by simpa, by norm_num⟩
  refine ⟨m.gcd n, i, j, -m.gcdB n, m.gcdA n, hi, hj, mul_left_cancel₀ h ?_⟩
  linear_combination (m.gcdA n) * -hi + (m.gcdB n) * -hj - Int.gcd_eq_gcd_ab m n

/-- One coordinate of the combination with integer coefficients `m` and `n`. -/
def coord (u v : ℝ) (m n : ℤ) : ℝ := u * m + v * n

/-- Squared Euclidean length in a plane lattice given by rows `(y,Y)`, `(t,T)`. -/
def lengthSq (y Y t T : ℝ) (m n : ℤ) : ℝ :=
  coord y Y m n ^ 2 + coord t T m n ^ 2

/-- Every nontrivial combination of the two columns has squared length at least `δ²`. -/
def Thick (δ y Y t T : ℝ) : Prop :=
  ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 → δ ^ 2 ≤ lengthSq y Y t T m n

private theorem no_two_short {δ y Y t T : ℝ} {i j m n : ℤ}
    (hd : δ ^ 2 < |y * T - Y * t|)
    (hi : lengthSq y Y t T i j < δ ^ 2) (hm : lengthSq y Y t T m n < δ ^ 2) :
    i * n - j * m = 0 := by
  by_contra hn
  have hn' : (1 : ℝ) ≤ |(i : ℝ) * n - j * m| := by exact_mod_cast Int.one_le_abs hn
  have h := lt_of_lt_of_le hd (le_mul_of_one_le_right (abs_nonneg _) hn')
  rw [← abs_mul] at h
  have hsq := pow_lt_pow_left₀ h (sq_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hsq
  have hprod := mul_lt_mul_of_nonneg_of_pos hi hm.le
    (show 0 ≤ lengthSq y Y t T i j by unfold lengthSq; positivity)
    (show 0 < δ ^ 2 by exact lt_of_le_of_lt (by unfold lengthSq; positivity) hi)
  unfold lengthSq at hprod
  have hdot := sq_nonneg (coord y Y i j * coord y Y m n + coord t T i j * coord t T m n)
  unfold coord at hprod hdot
  have hh : (δ ^ 2) ^ 2 < (δ ^ 2) ^ 2 := by
    linear_combination hsq + hprod + hdot
  exact lt_irrefl _ hh

private theorem short_of_multiple {δ y Y t T : ℝ} {i j d : ℤ}
    (hmn : d * i ≠ 0 ∨ d * j ≠ 0)
    (hlen : lengthSq y Y t T (d * i) (d * j) < δ ^ 2) :
    lengthSq y Y t T i j < δ ^ 2 := by
  have hd' : d ≠ 0 := by rintro rfl; simp at hmn
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd'
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_abs (d : ℝ)]
  refine lt_of_le_of_lt ?_ hlen
  calc
    _ ≤ (d : ℝ) ^ 2 * lengthSq y Y t T i j :=
      le_mul_of_one_le_left (by unfold lengthSq; positivity) h2
    _ = _ := by simp only [lengthSq, coord, Int.cast_mul]; ring

private theorem short_primitive {δ y Y t T : ℝ} (h : ¬ Thick δ y Y t T) :
    ∃ i j k l : ℤ, i * l - j * k = 1 ∧ lengthSq y Y t T i j < δ ^ 2 := by
  unfold Thick at h
  push Not at h
  obtain ⟨m, n, hmn, hlen⟩ := h
  obtain ⟨d, i, j, k, l, rfl, rfl, hd⟩ := factor_pair m n
  exact ⟨i, j, k, l, hd, short_of_multiple hmn hlen⟩

private theorem short_of_parallel {δ y Y t T : ℝ} {i j k l m n : ℤ}
    (hij : i * l - j * k = 1) (hmn : m ≠ 0 ∨ n ≠ 0) (heq : i * n - j * m = 0)
    (h : lengthSq y Y t T m n < δ ^ 2) : lengthSq y Y t T i j < δ ^ 2 := by
  let d := m * l - n * k
  have hm : m = d * i := by dsimp [d]; linear_combination -m * hij + k * heq
  have hn : n = d * j := by dsimp [d]; linear_combination -n * hij + l * heq
  rw [hm, hn] at hmn h
  exact short_of_multiple hmn h

private theorem persistent_direction {δ : ℝ} {S : Set ℝ}
    (hc : IsPreconnected S) (h0 : 0 ∈ S)
    {y Y t T : ℝ → ℝ} (hy : Continuous y) (hY : Continuous Y)
    (ht : Continuous t) (hT : Continuous T)
    (hd : ∀ b ∈ S, δ ^ 2 < |y b * T b - Y b * t b|)
    (h : ∀ b ∈ S, ¬ Thick δ (y b) (Y b) (t b) (T b)) :
    ∃ i j k l : ℤ, i * l - j * k = 1 ∧
      ∀ b ∈ S, lengthSq (y b) (Y b) (t b) (T b) i j < δ ^ 2 := by
  obtain ⟨i, j, k, l, hij, hs⟩ := short_primitive (h 0 h0)
  let U (m n : ℤ) := {b | lengthSq (y b) (Y b) (t b) (T b) m n < δ ^ 2}
  have hop (m n : ℤ) : IsOpen (U m n) := by
    apply isOpen_lt _ continuous_const
    unfold lengthSq coord
    fun_prop
  let V := ⋃ (m : ℤ) (n : ℤ) (_ : i * n - j * m ≠ 0), U m n
  have hv : IsOpen V := isOpen_iUnion fun m => isOpen_iUnion fun n =>
    isOpen_iUnion fun _ => hop m n
  have hall : S ⊆ U i j ∪ V := by
    intro b hb
    have hh := h b hb
    unfold Thick at hh
    push Not at hh
    obtain ⟨m, n, hmn, hs'⟩ := hh
    by_cases he : i * n - j * m = 0
    · exact Or.inl (short_of_parallel hij hmn he hs')
    · exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
        ⟨n, Set.mem_iUnion.mpr ⟨he, hs'⟩⟩⟩)
  refine ⟨i, j, k, l, hij, fun b hb => ?_⟩
  rcases hall hb with hU | hV
  · exact hU
  obtain ⟨c, hcs, hcu, hcv⟩ := hc _ _ (hop i j) hv hall ⟨0, h0, hs⟩ ⟨b, hb, hV⟩
  simp only [V, Set.mem_iUnion] at hcv
  obtain ⟨m, n, hne, hcm⟩ := hcv
  exact (hne (no_two_short (hd c hcs) hcu hcm)).elim

private theorem parameter_connected (q : ℝ) :
    IsPreconnected {b : ℝ | q * b ^ 2 ≤ 1} := by
  apply Set.OrdConnected.isPreconnected
  constructor
  intro x hx y hy b hb
  change q * x ^ 2 ≤ 1 at hx
  change q * y ^ 2 ≤ 1 at hy
  change q * b ^ 2 ≤ 1
  rcases le_total q 0 with hq | hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg b)).trans zero_le_one
  rcases le_total b 0 with h | h
  · exact (mul_le_mul_of_nonneg_left (by nlinarith [hb.1] : b ^ 2 ≤ x ^ 2) hq).trans hx
  · exact (mul_le_mul_of_nonneg_left (by nlinarith [hb.2] : b ^ 2 ≤ y ^ 2) hq).trans hy

private theorem orbit_bound {q δ u v : ℝ}
    (hs : ∀ b : ℝ, q * b ^ 2 ≤ 1 →
      (Real.sqrt (1 - q * b ^ 2) * u + b * v) ^ 2 < δ ^ 2) :
    ∀ b : ℝ, q * b ^ 2 ≤ 1 → u ^ 2 + b ^ 2 * (v ^ 2 - q * u ^ 2) < δ ^ 2 := by
  intro b hb
  have h1 := hs b hb
  have h2 := hs (-b) (by simpa)
  rw [neg_sq] at h2
  have h3 := Real.sq_sqrt (sub_nonneg.mpr hb)
  linear_combination h1 / 2 + h2 / 2 - u ^ 2 * h3

private theorem bounded_direction {q δ u v : ℝ} (hq : q ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (hs : ∀ b : ℝ, q * b ^ 2 ≤ 1 →
      (Real.sqrt (1 - q * b ^ 2) * u + b * v) ^ 2 < δ ^ 2) :
    0 < q ∧ 0 < u ^ 2 + v ^ 2 / q ∧ u ^ 2 + v ^ 2 / q < 2 * δ ^ 2 := by
  have h := orbit_bound hs
  rcases lt_or_gt_of_ne hq with hn | hp
  · have hc : 0 < v ^ 2 - q * u ^ 2 := by
      rcases huv with hu | hv
      · nlinarith [mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hu), sq_nonneg v]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg u), sq_pos_of_ne_zero hv]
    let b := Real.sqrt (δ ^ 2 / (v ^ 2 - q * u ^ 2))
    have hb := h b ((mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg b)).trans zero_le_one)
    dsimp [b] at hb
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hc.ne'] at hb
    linarith [sq_nonneg u]
  have h0 := h 0 (by simp)
  have hq' : q * Real.sqrt (1 / q) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), mul_one_div, div_self hq]
  have h1 := h _ hq'.le
  rw [Real.sq_sqrt (by positivity)] at h1
  refine ⟨hp, ?_, ?_⟩
  · rcases huv with hu | hv <;> positivity
  · have hv : v ^ 2 / q < δ ^ 2 := by
      convert h1 using 1
      field_simp
      ring
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at h0
    linarith

private theorem negative_value {q δ c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hc' : c < 2 * δ ^ 2) (x : ℝ) :
    ∃ d r : ℤ, -(2 * q + 4 * δ ^ 2) ≤ q * ((r : ℝ) + d * x) ^ 2 - d ^ 2 * c ∧
      q * ((r : ℝ) + d * x) ^ 2 - d ^ 2 * c < 0 := by
  let d := ⌈Real.sqrt q / Real.sqrt c⌉
  have h0 : 0 < Real.sqrt c := by positivity
  have h1 : Real.sqrt q ≤ (d : ℝ) * Real.sqrt c := (div_le_iff₀ h0).mp (Int.le_ceil _)
  have h2 : (d : ℝ) * Real.sqrt c < Real.sqrt q + Real.sqrt c := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.sqrt q / Real.sqrt c)) h0
    rwa [add_mul, div_mul_cancel₀ _ h0.ne', one_mul] at h
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans h1) h2.le 2
  rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hq.le] at h3
  rw [mul_pow, Real.sq_sqrt hc.le] at h4
  have h5 : (d : ℝ) ^ 2 * c ≤ 2 * q + 4 * δ ^ 2 := by
    nlinarith [Real.sq_sqrt hc.le, Real.sq_sqrt hq.le,
      sq_nonneg (Real.sqrt q - Real.sqrt c)]
  refine ⟨d, -round (d * x), ?_⟩
  rw [Int.cast_neg, neg_add_eq_sub]
  have h6 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round ((d : ℝ) * x)) 2
  rw [sq_abs] at h6
  constructor
  · linarith [mul_nonneg hq.le (sq_nonneg ((d : ℝ) * x - round ((d : ℝ) * x)))]
  · nlinarith [mul_le_mul_of_nonneg_left h6 hq.le]

/-- In coordinates transverse to `(1, 0, q/2)`, complete the square for `q ≠ 0`. -/
theorem projected (x y z q : ℝ) (hq : q ≠ 0) :
    2 * x * z - y ^ 2 = q * (x + (z - q * x / 2) / q) ^ 2 -
      (y ^ 2 + (z - q * x / 2) ^ 2 / q) := by
  field_simp
  ring

/-- The stabilizer action on the transverse coordinates preserves their quadratic
form for any nonzero `q` and parameters `a² + qb² = 1`. -/
theorem transverse_isometry {q a b : ℝ} (hq : q ≠ 0) (h : a ^ 2 + q * b ^ 2 = 1)
    (y t : ℝ) :
    (a * y + b * t) ^ 2 + (a * t - q * b * y) ^ 2 / q = y ^ 2 + t ^ 2 / q := by
  field_simp
  linear_combination (q * y ^ 2 + t ^ 2) * h

private theorem transverse_det {q a b : ℝ} (h : a ^ 2 + q * b ^ 2 = 1)
    (y Y t T : ℝ) :
    (a * y + b * t) * (a * T - q * b * Y) - (a * Y + b * T) * (a * t - q * b * y) =
      y * T - Y * t := by
  linear_combination (y * T - Y * t) * h

private theorem coord_ne_zero {y Y t T : ℝ} {i j k l : ℤ}
    (hd : y * T - Y * t ≠ 0) (h : i * l - j * k = 1) :
    coord y Y i j ≠ 0 ∨ coord t T i j ≠ 0 := by
  by_contra! he
  obtain ⟨h1, h2⟩ := he
  unfold coord at h1 h2
  have h3 : (i : ℝ) * l - j * k = 1 := by exact_mod_cast h
  apply hd
  linear_combination (l * T + k * t) * h1 - (l * Y + k * y) * h2 - (y * T - Y * t) * h3

/-- The ternary polynomial after completing the square in its first variable.
The last two columns have longitudinal coordinates `u,v` and transverse rows
`(y,Y)` and `(t,T)`. -/
def adapted (q u v y Y t T : ℝ) (r m n : ℤ) : ℝ :=
  q * ((r : ℝ) + coord u v m n) ^ 2 -
    (coord y Y m n ^ 2 + coord t T m n ^ 2 / q)

/-- For nonzero `q` and a plane lattice of covolume greater than `δ²`, either
some determinant-one transverse isometry gives a squared length lower bound
`δ²`, or `q` is positive and the adapted polynomial takes an integral-argument
value in `[-(2q + 4δ²), 0)`. The longitudinal coordinates are arbitrary. -/
theorem transverse_projection {q δ y Y t T : ℝ} (hq : q ≠ 0)
    (hd : δ ^ 2 < |y * T - Y * t|) (u v : ℝ) :
    (∃ a b : ℝ, a ^ 2 + q * b ^ 2 = 1 ∧
      Thick δ (a * y + b * t) (a * Y + b * T) (a * t - q * b * y) (a * T - q * b * Y)) ∨
      (0 < q ∧ ∃ r m n : ℤ, -(2 * q + 4 * δ ^ 2) ≤ adapted q u v y Y t T r m n ∧
        adapted q u v y Y t T r m n < 0) := by
  by_cases h : ∃ a b : ℝ, a ^ 2 + q * b ^ 2 = 1 ∧
      Thick δ (a * y + b * t) (a * Y + b * T) (a * t - q * b * y) (a * T - q * b * Y)
  · exact Or.inl h
  right
  push Not at h
  let a (b : ℝ) := Real.sqrt (1 - q * b ^ 2)
  have ha (b : ℝ) (hb : q * b ^ 2 ≤ 1) : a b ^ 2 + q * b ^ 2 = 1 :=
    (congrArg (· + q * b ^ 2) (Real.sq_sqrt (sub_nonneg.mpr hb))).trans (sub_add_cancel _ _)
  have hac : Continuous a := by unfold a; fun_prop
  obtain ⟨i, j, k, l, hij, hshort⟩ := persistent_direction
    (y := fun b => a b * y + b * t) (Y := fun b => a b * Y + b * T)
    (t := fun b => a b * t - q * b * y) (T := fun b => a b * T - q * b * Y)
    (parameter_connected q) (by simp) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun b hb => by rw [transverse_det (ha b hb)]; exact hd) (fun b hb => h _ b (ha b hb))
  have hne := coord_ne_zero (abs_pos.mp ((sq_nonneg _).trans_lt hd)) hij
  have hs (b : ℝ) (hb : q * b ^ 2 ≤ 1) :
      (a b * coord y Y i j + b * coord t T i j) ^ 2 < δ ^ 2 := by
    have h' := hshort b hb
    unfold lengthSq at h'
    rw [show a b * coord y Y i j + b * coord t T i j =
      coord (a b * y + b * t) (a b * Y + b * T) i j by unfold coord; ring]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h'
  obtain ⟨hp, hc, hc'⟩ := bounded_direction hq hne hs
  obtain ⟨d, r, hr⟩ := negative_value hp hc hc' (coord u v i j)
  refine ⟨hp, r, d * i, d * j, ?_⟩
  rw [show adapted q u v y Y t T r (d * i) (d * j) =
    q * ((r : ℝ) + d * coord u v i j) ^ 2 -
      d ^ 2 * (coord y Y i j ^ 2 + coord t T i j ^ 2 / q) by
        simp only [adapted, coord, Int.cast_mul]
        ring]
  exact hr

end MathlibExt.Dynamics.IndefiniteValues
