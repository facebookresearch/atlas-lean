/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Combinatorics.InfiniteWord.GutkovskiyFloor
public import MathlibExt.Combinatorics.InfiniteWord.GutkovskiyModTwo
public import MathlibExt.Combinatorics.InfiniteWord.IrvineConjecture
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
import Mathlib.Tactic.LinearCombination

/-! # Critical exponent of Kimberling's word

* `MetaMathlibExt.sSup_exponent_kimberlingWord` computes the supremum of its factor exponents.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

local notation "w" => kimberlingWord

-- These are the lengths of the iterated images of the two letters.
private def weight : ℕ → Bool → ℕ
  | 0, _ => 1
  | n + 1, b => 2 * weight n true + if b then weight n false else 0

private theorem weight_bounds (n : ℕ) :
    0 < weight n false ∧ weight n false ≤ weight n true ∧
      2 * weight n true ≤ 3 * weight n false := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [weight, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega

private def mass (n i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, weight n (w k)

private theorem mass_succ (n i : ℕ) :
    mass n (i + 1) = mass n i + weight n (w i) :=
  Finset.sum_range_succ _ _

private theorem mass_mono (n : ℕ) : Monotone (mass n) :=
  monotone_nat_of_le_succ fun i ↦ by rw [mass_succ]; omega

private theorem mass_zero_weight (i : ℕ) : mass 0 i = i := by
  simp [mass, weight]

private def start : ℕ → ℕ := mass 1

private theorem start_succ (i : ℕ) :
    start (i + 1) = start i + (if w i then 3 else 2) := by
  change mass 1 (i + 1) = mass 1 i + _
  rw [mass_succ]
  cases w i <;> rfl

private theorem start_growth {i j : ℕ} (h : i ≤ j) : start i + 2 * (j - i) ≤ start j := by
  induction h with
  | refl => simp
  | step _ ih =>
    rw [start_succ]
    split <;> omega

private theorem start_strictMono : StrictMono start := fun _ _ h ↦ by
  have := start_growth h.le
  omega

private def wordPrefix (i : ℕ) : List Bool := (List.range i).map w

private theorem wordPrefix_succ (i : ℕ) : wordPrefix (i + 1) = wordPrefix i ++ [w i] := by
  simp [wordPrefix, List.range_succ]

private theorem wordPrefix_prefix {i n : ℕ} (hi : i ≤ (kimberlingBlock n).length) :
    wordPrefix i <+: kimberlingBlock n := by
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simpa [wordPrefix] using hi, ?_⟩
  intro j hj
  have hj' : j < (kimberlingBlock n).length :=
    (show j < i by simpa [wordPrefix] using hj).trans_le hi
  have h := kimberlingWord_eq_getD hj'
  simpa [wordPrefix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using h

private theorem length_image_prefix (i : ℕ) :
    (morphExtend kimberlingMorphism (wordPrefix i)).length = start i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [wordPrefix_succ, morphExtend_append, morphExtend_singleton, List.length_append,
      ih, start_succ]
    cases w i <;> rfl

private theorem word_at_offset {i d : ℕ} (hd : d < (kimberlingMorphism (w i)).length) :
    w (start i + d) = (kimberlingMorphism (w i))[d] := by
  have hi : i + 1 ≤ (kimberlingBlock i).length :=
    (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (two_pow_le_length_kimberlingBlock i)
  obtain ⟨rest, hr⟩ := wordPrefix_prefix hi
  have he : (morphExtend kimberlingMorphism (wordPrefix i) ++ kimberlingMorphism (w i)) ++
      morphExtend kimberlingMorphism rest = kimberlingBlock (i + 1) := by
    change _ = morphExtend kimberlingMorphism (kimberlingBlock i)
    rw [← morphExtend_singleton kimberlingMorphism (w i), ← morphExtend_append,
      ← wordPrefix_succ, ← morphExtend_append, hr]
  have hlen := length_image_prefix i
  have ht : start i + d < (kimberlingBlock (i + 1)).length := by
    rw [← he, List.length_append, List.length_append, hlen]
    omega
  rw [kimberlingWord_eq_getD ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  have hleft : start i + d <
      (morphExtend kimberlingMorphism (wordPrefix i) ++ kimberlingMorphism (w i)).length := by
    rw [List.length_append, hlen]
    omega
  simp only [← he, List.getElem_append_left hleft,
    List.getElem_append_right (by omega : (morphExtend kimberlingMorphism (wordPrefix i)).length
      ≤ start i + d)]
  congr 1
  omega

private theorem start_first (i : ℕ) : w (start i) = true := by
  have h := word_at_offset (i := i) (d := 0) (by cases w i <;> decide)
  cases hi : w i <;> simpa [hi, kimberlingMorphism] using h

private theorem start_second (i : ℕ) : w (start i + 1) = true := by
  have h := word_at_offset (i := i) (d := 1) (by cases w i <;> decide)
  cases hi : w i <;> simpa [hi, kimberlingMorphism] using h

private theorem start_third (i : ℕ) : w (start i + 2) = !w i := by
  cases hi : w i
  · rw [← show start (i + 1) = start i + 2 by simp [start_succ, hi]]
    exact start_first _
  · have h := word_at_offset (i := i) (d := 2) (by rw [hi]; decide)
    simpa [hi, kimberlingMorphism] using h

private theorem start_last (i : ℕ) : w (start (i + 1) - 1) = !w i := by
  cases hi : w i
  · simpa [start_succ, hi, show start i + 2 - 1 = start i + 1 by omega] using start_second i
  · simpa [start_succ, hi, show start i + 3 - 1 = start i + 2 by omega] using start_third i

private theorem exists_block (t : ℕ) : ∃ a, start a ≤ t ∧ t < start (a + 1) := by
  induction t with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ t ih =>
    obtain ⟨a, ha, ht⟩ := ih
    by_cases h : t + 1 < start (a + 1)
    · exact ⟨a, by omega, h⟩
    · exact ⟨a + 1, by omega, by have := start_strictMono (show a + 1 < a + 1 + 1 by omega); omega⟩

private theorem zero_in_block {t a : ℕ} (ha : start a ≤ t) (ht : t < start (a + 1))
    (hz : w t = false) : w a = true ∧ t = start a + 2 := by
  have hstep := start_succ a
  have h₀ := start_first a
  have h₁ := start_second a
  cases hw : w a <;> rw [hw] at hstep <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  · obtain rfl | rfl : t = start a ∨ t = start a + 1 := by omega
    · simp [h₀] at hz
    · simp [h₁] at hz
  · refine ⟨rfl, ?_⟩
    by_contra! hne
    obtain rfl | rfl : t = start a ∨ t = start a + 1 := by omega
    · simp [h₀] at hz
    · simp [h₁] at hz

private theorem no_adjacent_zeros {t : ℕ} (ht : w t = false) : w (t + 1) = true := by
  obtain ⟨a, ha, hlt⟩ := exists_block t
  obtain ⟨hw, rfl⟩ := zero_in_block ha hlt ht
  rw [show start a + 2 + 1 = start (a + 1) by simp [start_succ, hw]]
  exact start_first _

private theorem nearby_zero (i : ℕ) : ∃ z, i ≤ z ∧ z ≤ i + 4 ∧ w z = false := by
  obtain ⟨a, ha, hlt⟩ := exists_block i
  have hs := start_succ a
  cases hw : w a
  · have ht := no_adjacent_zeros hw
    rw [hw] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact ⟨start (a + 1) + 2, by omega, by omega, by simp [start_third, ht]⟩
  · rw [hw] at hs
    exact ⟨start a + 2, by simp at hs; omega, by omega, by simp [start_third, hw]⟩

private def Agrees (p i e : ℕ) : Prop :=
  ∀ t, i ≤ t → t < e → w t = w (t + p)

private def span (n i e : ℕ) : ℕ := mass n e - mass n i

private theorem span_succ {n i e : ℕ} (h : i ≤ e) :
    span n i (e + 1) = span n i e + weight n (w e) := by
  have hm := mass_mono n h
  unfold span
  rw [mass_succ]
  omega

private theorem span_le_of_le {n i j e f : ℕ} (h₁ : i ≤ j) (h₂ : e ≤ f) :
    span n j e ≤ span n i f := by
  have hm₁ := mass_mono n h₁
  have hm₂ := mass_mono n h₂
  unfold span
  omega

private theorem span_bounds (n i d : ℕ) :
    d * weight n false ≤ span n i (i + d) ∧ span n i (i + d) ≤ d * weight n true := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
    have hw := weight_bounds n
    rw [show i + (d + 1) = (i + d) + 1 by omega, span_succ (by omega)]
    simp only [Nat.add_mul, Nat.one_mul]
    cases w (i + d) <;> omega

private theorem span_const {n i d : ℕ} (h : ∀ t, i ≤ t → t < i + d → w t = true) :
    span n i (i + d) = d * weight n true := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
    rw [Nat.add_succ, span_succ (by omega), h (i + d) (by omega) (by omega),
      ih (fun t ht he ↦ h t ht (by omega)), Nat.succ_mul]

private theorem mass_start (n i : ℕ) : mass n (start i) = mass (n + 1) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [start_succ, mass_succ (n + 1), ← ih]
    cases hw : w i
    · simp only [Bool.false_eq_true, ↓reduceIte, weight, Nat.add_zero]
      rw [show start i + 2 = (start i + 1) + 1 by omega, mass_succ, mass_succ,
        start_first, start_second]
      omega
    · simp only [↓reduceIte, weight]
      rw [show start i + 3 = ((start i + 1) + 1) + 1 by omega, mass_succ, mass_succ,
        mass_succ, start_first, start_second, show (start i + 1) + 1 = start i + 2 by omega,
        start_third, hw]
      change mass n (start i) + weight n true + weight n true + weight n false = _
      omega

private theorem mass_start_add_two (n i : ℕ) :
    mass n (start i + 2) = mass (n + 1) i + 2 * weight n true := by
  rw [show start i + 2 = (start i + 1) + 1 by omega, mass_succ, mass_succ, start_first,
    start_second, mass_start]
  omega

private theorem mass_shift {p i e : ℕ} (h : Agrees p i e) (n d : ℕ) (hd : i + d ≤ e) :
    mass n (i + d + p) + mass n i = mass n (i + d) + mass n (i + p) := by
  induction d with
  | zero => simp [Nat.add_comm]
  | succ d ih =>
    rw [show i + (d + 1) + p = (i + d + p) + 1 by omega,
      show i + (d + 1) = (i + d) + 1 by omega, mass_succ, mass_succ,
      h (i + d) (by omega) (by omega)]
    have hprev := ih (by omega)
    omega

private theorem agrees_in_block {a q p t : ℕ} (hs : start (a + q) = start a + p)
    (hw : w a = w (a + q)) (ht : start a ≤ t) (he : t < start (a + 1)) :
    w t = w (t + p) := by
  let d := t - start a
  have hd : d < (kimberlingMorphism (w a)).length := by
    have hstep := start_succ a
    cases h : w a <;> simp [h, kimberlingMorphism] at hstep ⊢ <;> dsimp [d] <;> omega
  have hd' : d < (kimberlingMorphism (w (a + q))).length := by rwa [← hw]
  have h₁ := word_at_offset hd
  have h₂ := word_at_offset hd'
  rw [show start a + d = t by dsimp [d]; omega] at h₁
  rw [show start (a + q) + d = t + p by dsimp [d]; omega] at h₂
  have hget : (kimberlingMorphism (w a))[d]? = (kimberlingMorphism (w (a + q)))[d]? := by
    rw [hw]
  rw [List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hd'] at hget
  exact h₁.trans ((Option.some.inj hget).trans h₂.symm)

-- A matched zero aligns two blocks. Equality of the final letters then allows the
-- aligned block boundary to move left until it covers the start of the comparison.
private theorem align_left {q p i e : ℕ} (a : ℕ) (hs : start (a + q) = start a + p)
    (hw : w a = w (a + q)) (hi : i < start (a + 1)) (he : start a < e)
    (h : Agrees p i e) :
    ∃ j, j ≤ a ∧ start j ≤ i ∧ start (j + q) = start j + p ∧ Agrees p (start j) e := by
  induction a with
  | zero =>
    have hz : start 0 = 0 := rfl
    refine ⟨0, le_rfl, by omega, hs, fun t ht hte ↦ ?_⟩
    by_cases hti : i ≤ t
    · exact h t hti hte
    · exact agrees_in_block hs hw ht (by omega)
  | succ a ih =>
    by_cases hal : start (a + 1) ≤ i
    · refine ⟨a + 1, le_rfl, hal, hs, fun t ht hte ↦ ?_⟩
      by_cases hti : i ≤ t
      · exact h t hti hte
      · exact agrees_in_block hs hw ht (by omega)
    · have hprev := h (start (a + 1) - 1) (by omega) (by omega)
      have hp : 0 < start (a + 1) := by
        have := start_growth (Nat.le_succ a)
        omega
      have hlast : start (a + 1) - 1 + p = start ((a + q) + 1) - 1 := by
        rw [show a + q + 1 = a + 1 + q by omega, hs]
        omega
      rw [hlast, start_last, start_last] at hprev
      have hw' : w a = w (a + q) := by
        simpa only [Bool.not_not] using congrArg Bool.not hprev
      have hs' : start (a + q) = start a + p := by
        rw [show a + 1 + q = a + q + 1 by omega, start_succ, start_succ, ← hw'] at hs
        omega
      obtain ⟨j, hja, hji, hj, hag⟩ :=
        ih hs' hw' (by omega) (lt_trans (start_strictMono (Nat.lt_succ_self a)) he)
      exact ⟨j, by omega, hji, hj, hag⟩

-- The first two letters of every image agree. If the comparison reaches the
-- third position, the letters before substitution must agree as well.
private theorem align_right {q p e : ℕ} (fuel j : ℕ) (hf : e ≤ start j + fuel)
    (hs : start (j + q) = start j + p) (h : Agrees p (start j) e) :
    ∃ k, j ≤ k ∧ e ≤ start k + 2 ∧ Agrees q j k := by
  induction fuel generalizing j with
  | zero => exact ⟨j, le_rfl, by omega, fun _ ht he ↦ by omega⟩
  | succ fuel ih =>
    by_cases he : e ≤ start j + 2
    · exact ⟨j, le_rfl, he, fun _ ht he' ↦ by omega⟩
    · have hthird := h (start j + 2) (by omega) (by omega)
      rw [show start j + 2 + p = start (j + q) + 2 by omega, start_third,
        start_third] at hthird
      have hw : w j = w (j + q) := by
        simpa only [Bool.not_not] using congrArg Bool.not hthird
      have hs' : start (j + 1 + q) = start (j + 1) + p := by
        rw [show j + 1 + q = j + q + 1 by omega, start_succ, start_succ, ← hw, hs]
        omega
      have hj : start j + 2 ≤ start (j + 1) := by
        have := start_growth (show j ≤ j + 1 by omega)
        omega
      obtain ⟨k, hk, hke, hag⟩ :=
        ih (j + 1) (by omega) hs' (fun t ht he' ↦ h t (by omega) he')
      refine ⟨k, by omega, hke, fun t ht he' ↦ ?_⟩
      by_cases htj : t = j
      · simpa only [htj] using hw
      · exact hag t (by omega) he'

private theorem desubstitute {p i e z : ℕ} (hp : 0 < p) (hz₁ : i ≤ z) (hz₂ : z < e)
    (hz : w z = false) (h : Agrees p i e) :
    ∃ j q k, 0 < q ∧ q < p ∧ j < k ∧ Agrees q j k ∧
      ∀ n, span n i (i + p) = span (n + 1) j (j + q) ∧
        span n i e ≤ span (n + 1) j k + 2 * weight n true := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_block z
  obtain ⟨b, hb₁, hb₂⟩ := exists_block (z + p)
  obtain ⟨hwa, hza⟩ := zero_in_block ha₁ ha₂ hz
  obtain ⟨hwb, hzb⟩ := zero_in_block hb₁ hb₂ ((h z hz₁ hz₂).symm.trans hz)
  have hab : a < b := by
    by_contra! hh
    have := start_strictMono.monotone hh
    omega
  let q := b - a
  have hb : a + q = b := by dsimp [q]; omega
  have hq : 0 < q := by dsimp [q]; omega
  have hqp : q < p := by
    have := start_growth hab.le
    change start a + 2 * q ≤ start b at this
    omega
  obtain ⟨j, hja, hji, hal, hag⟩ :=
    align_left a (by rw [hb]; omega) (by rw [hb, hwa, hwb]) (by omega) (by omega) h
  obtain ⟨k, hjk, hke, hag'⟩ := align_right e j (by omega) hal hag
  have hlt : j < k := by
    have := start_strictMono.monotone hja
    by_contra! hh
    have : k = j := by omega
    rw [this] at hke
    omega
  refine ⟨j, q, k, hq, hqp, hlt, hag', fun n ↦ ⟨?_, ?_⟩⟩
  · have hshift := mass_shift hag n (i - start j) (by omega)
    rw [show start j + (i - start j) = i by omega, ← hal, mass_start,
      mass_start] at hshift
    unfold span
    omega
  · have hspan := span_le_of_le (n := n) hji hke
    have heq := mass_start_add_two n k
    have hdiff := mass_mono (n + 1) hjk
    unfold span at *
    rw [mass_start] at hspan
    omega

-- Substitution preserves an agreement across the image and extends it by
-- two positions into the next block.
private theorem substitute {p i e : ℕ} (hp : 0 < p) (hie : i ≤ e) (h : Agrees p i e) :
    let q := start (i + p) - start i
    0 < q ∧ Agrees q (start i) (start e + 2) ∧
      ∀ n, span n (start i) (start i + q) = span (n + 1) i (i + p) ∧
        span n (start i) (start e + 2) = span (n + 1) i e + 2 * weight n true := by
  dsimp only
  let q := start (i + p) - start i
  have hs := start_strictMono (show i < i + p by omega)
  have hal (a : ℕ) (ha : i ≤ a) (he : a ≤ e) : start (a + p) = start a + q := by
    have hh := mass_shift h 1 (a - i) (by omega)
    rw [show i + (a - i) = a by omega] at hh
    change start (a + p) + start i = start a + start (i + p) at hh
    dsimp [q]
    omega
  change 0 < q ∧ Agrees q (start i) (start e + 2) ∧ _
  refine ⟨by dsimp [q]; omega, ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · intro t ht hte
    obtain ⟨a, ha, ha'⟩ := exists_block t
    have hai : i ≤ a := by
      by_contra! hh
      have := start_strictMono.monotone (show a + 1 ≤ i by omega)
      omega
    by_cases hae : a < e
    · exact agrees_in_block (hal a hai hae.le) (h a hai hae) ha ha'
    · have hse := start_strictMono.monotone (show e ≤ a by omega)
      have haeq := hal e hie le_rfl
      obtain rfl | rfl : t = start e ∨ t = start e + 1 := by omega
      · rw [← haeq, start_first, start_first]
      · rw [show start e + 1 + q = start (e + p) + 1 by omega, start_second, start_second]
  · unfold span
    rw [← hal i le_rfl hie, mass_start, mass_start]
  · have hm := mass_mono (n + 1) hie
    unfold span
    rw [mass_start_add_two, mass_start]
    omega

private def accumulated : ℕ → ℕ
  | 0 => 0
  | n + 1 => accumulated n + weight n true

private theorem accumulated_mono : Monotone accumulated :=
  monotone_nat_of_le_succ fun n ↦ by change _ ≤ accumulated n + _; omega

private theorem weight_ge_succ (n : ℕ) : n + 1 ≤ weight n true := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [weight, ↓reduceIte]
    omega

private theorem accumulated_eq (n : ℕ) :
    3 * accumulated n + 2 = weight n true + weight n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [accumulated, weight, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega

-- The second eigenvalue of the substitution matrix is 1 - √3.
private theorem weight_error (n : ℕ) :
    |(weight n false : ℝ) - (√3 - 1) * weight n true| ≤ 1 := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr := Real.sqrt_nonneg (3 : ℝ)
  have hlo : (1 : ℝ) ≤ √3 := by nlinarith
  have hhi : (√3 : ℝ) ≤ 2 := by nlinarith
  induction n with
  | zero =>
    simp only [weight, Nat.cast_one]
    rw [abs_le]
    constructor <;> linarith
  | succ n ih =>
    have he :
        (weight (n + 1) false : ℝ) - (√3 - 1) * weight (n + 1) true =
          (1 - √3) * ((weight n false : ℝ) - (√3 - 1) * weight n true) := by
      simp only [weight, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      linear_combination -(weight n true : ℝ) * hs
    rw [he, abs_mul]
    have hfactor : |(1 : ℝ) - √3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ 1 * 1 := mul_le_mul hfactor ih (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul _

private theorem accumulated_bounds (n : ℕ) :
    √3 * (weight n true : ℝ) - 3 ≤ 3 * accumulated n ∧
      3 * (accumulated n : ℝ) ≤ √3 * weight n true := by
  have h := abs_le.mp (weight_error n)
  have he : (3 : ℝ) * accumulated n + 2 = weight n true + weight n false := by
    exact_mod_cast accumulated_eq n
  constructor <;> linarith

private theorem terminal_bound {p i e : ℕ} (hp : 0 < p) (hie : i < e)
    (h : Agrees p i e) (ht : ∀ t, i ≤ t → t < e → w t = true) (n : ℕ) :
    span n i e ≤ 3 * span n i (i + p) ∧ weight n true ≤ span n i (i + p) := by
  obtain ⟨z, hzi, hz, hw⟩ := nearby_zero i
  have hze : e ≤ z := by
    by_contra! he
    simp [ht z hzi he] at hw
  have heq : span n i e = (e - i) * weight n true := by
    have he : i + (e - i) = e := by omega
    simpa only [he] using span_const (n := n) (d := e - i) (fun t hi hte ↦ ht t hi (by omega))
  by_cases hp₁ : p = 1
  · subst p
    have hshort : e - i ≤ 3 := by
      by_contra! hh
      have hz' : z = (e - 1) + 1 := by omega
      rw [hz', ← h (e - 1) (by omega) (by omega), ht (e - 1) (by omega) (by omega)] at hw
      contradiction
    rw [span_succ le_rfl, ht i le_rfl hie, heq]
    simp only [span, Nat.sub_self, zero_add]
    exact ⟨Nat.mul_le_mul_right _ hshort, le_rfl⟩
  · have hperiod := (span_bounds n i p).1
    have htwo := Nat.mul_le_mul_right (weight n false) (show 2 ≤ p by omega)
    have hb := weight_bounds n
    have hfour := Nat.mul_le_mul_right (weight n true) (show e - i ≤ 4 by omega)
    rw [heq]
    omega

private theorem weighted_upper {p i e : ℕ} (hp : 0 < p) (hie : i < e)
    (h : Agrees p i e) (n : ℕ) :
    (span n i e : ℝ) + 2 * accumulated n ≤
      (3 + 2 * √3 / 3) * span n i (i + p) := by
  induction p using Nat.strong_induction_on generalizing i e n with
  | ind p ih =>
    by_cases hz : ∃ t, i ≤ t ∧ t < e ∧ w t = false
    · obtain ⟨t, hti, hte, hzero⟩ := hz
      obtain ⟨j, q, k, hq, hqp, hjk, hag, hspan⟩ := desubstitute hp hti hte hzero h
      obtain ⟨hperiod, hcomparison⟩ := hspan n
      have hu := ih q hqp hq hjk hag (n + 1)
      have hcomparison' : (span n i e : ℝ) ≤ span (n + 1) j k + 2 * weight n true := by
        exact_mod_cast hcomparison
      rw [← hperiod, accumulated, Nat.cast_add] at hu
      linarith
    · have ht (t : ℕ) (hi : i ≤ t) (he : t < e) : w t = true := by
        cases hh : w t
        · exact (hz ⟨t, hi, he, hh⟩).elim
        · rfl
      obtain ⟨hl, hp'⟩ := terminal_bound hp hie h ht n
      have hl' : (span n i e : ℝ) ≤ 3 * span n i (i + p) := by exact_mod_cast hl
      have hp'' : (weight n true : ℝ) ≤ span n i (i + p) := by exact_mod_cast hp'
      have hm := mul_le_mul_of_nonneg_left hp'' (Real.sqrt_nonneg (3 : ℝ))
      have ha := (accumulated_bounds n).2
      linarith

private theorem four_ones : ∀ j : Fin 4, w (6 + j) = true := by decide

private theorem long_agreement (k : ℕ) :
    ∃ i p e, 0 < p ∧ i < e ∧ Agrees p i e ∧
      ∀ n, span n i (i + p) = weight (n + k) true ∧
        span n i e = 3 * weight (n + k) true + 2 * (accumulated (n + k) - accumulated n) := by
  induction k with
  | zero =>
    have ht (t : ℕ) (h₁ : 6 ≤ t) (h₂ : t < 10) : w t = true := by
      have h := four_ones ⟨t - 6, by omega⟩
      rwa [show 6 + (⟨t - 6, by omega⟩ : Fin 4).val = t by change 6 + (t - 6) = t; omega]
        at h
    refine ⟨6, 1, 9, by decide, by decide, ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · exact fun t hi he ↦ (ht t hi (by omega)).trans (ht (t + 1) (by omega) (by omega)).symm
    · simpa using span_const (n := n) (i := 6) (d := 1) (fun t hi he ↦ ht t hi (by omega))
    · simpa using span_const (n := n) (i := 6) (d := 3) (fun t hi he ↦ ht t hi (by omega))
  | succ k ih =>
    obtain ⟨i, p, e, hp, hie, h, hspan⟩ := ih
    obtain ⟨hq, hag, hnew⟩ := substitute hp hie.le h
    have hlt := start_strictMono hie
    refine ⟨start i, start (i + p) - start i, start e + 2, hq, by omega, hag, fun n ↦ ?_⟩
    obtain ⟨hper, hcomp⟩ := hnew n
    rw [(hspan (n + 1)).1] at hper
    rw [(hspan (n + 1)).2] at hcomp
    rw [show n + 1 + k = n + (k + 1) by omega] at hper hcomp
    have hm := accumulated_mono (show n + 1 ≤ n + (k + 1) by omega)
    refine ⟨hper, ?_⟩
    rw [hcomp, accumulated] at *
    omega

end Helpers

/-- **Critical exponent of Kimberling's word.** Let $k = k_1 k_2 k_3 \cdots$ be Kimberling's
word. The supremum of the ratios $m/p$, over all integers $m \ge 1$ and $p \ge 1$ for which some
factor $k_{i+1} k_{i+2} \cdots k_{i+m}$ of $k$ ($i \ge 0$) has period $p$, that is,
$k_{i+1+j} = k_{i+1+j+p}$ for every $j \ge 0$ with $j + p < m$, is $(2\sqrt{3} + 12)/3$.

Allowing every period, not only the shortest one, does not change the supremum.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Theorem 7 (`integers-2024-A51-thm-7`). -/
public theorem sSup_exponent_kimberlingWord :
    sSup {e : ℝ | ∃ i m p : ℕ, 0 < m ∧ 0 < p ∧
      (∀ j, j + p < m → kimberlingWord (i + j) = kimberlingWord (i + j + p)) ∧
        e = m / p} = (2 * √3 + 12) / 3 := by
  let E : Set ℝ := {e : ℝ | ∃ i m p : ℕ, 0 < m ∧ 0 < p ∧
    (∀ j, j + p < m → kimberlingWord (i + j) = kimberlingWord (i + j + p)) ∧ e = m / p}
  change sSup E = _
  let c : ℝ := (2 * √3 + 12) / 3
  change sSup E = c
  have hs := Real.sqrt_nonneg (3 : ℝ)
  have hub : ∀ x ∈ E, x ≤ c := by
    rintro x ⟨i, m, p, _, hp, hper, rfl⟩
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    apply (div_le_iff₀ hp').mpr
    by_cases hm : m ≤ p
    · have hm' : (m : ℝ) ≤ p := by exact_mod_cast hm
      have hc : 1 ≤ c := by dsimp [c]; linarith
      have hcp : (p : ℝ) ≤ c * p := by simpa using mul_le_mul_of_nonneg_right hc hp'.le
      exact hm'.trans hcp
    · have hag : Agrees p i (i + (m - p)) := by
        intro t hti hte
        simpa only [Nat.add_sub_of_le hti] using hper (t - i) (by omega)
      have hu := weighted_upper hp (by omega) hag 0
      simp only [span, mass_zero_weight, Nat.add_sub_cancel_left, accumulated, Nat.cast_zero,
        mul_zero, add_zero] at hu
      have hm' : (m : ℝ) = (↑(m - p) : ℝ) + p := by
        exact_mod_cast (show m = m - p + p by omega)
      dsimp [c]
      linarith
  have hbdd : BddAbove E := ⟨c, hub⟩
  have hmem (i p e : ℕ) (hp : 0 < p) (hie : i < e) (hag : Agrees p i e) :
      ((e - i + p : ℕ) : ℝ) / p ∈ E := by
    refine ⟨i, e - i + p, p, by omega, hp, fun j hj ↦ hag (i + j) (by omega) (by omega), rfl⟩
  obtain ⟨i, p, e, hp, hie, hag, _⟩ := long_agreement 0
  refine le_antisymm (csSup_le ⟨_, hmem i p e hp hie hag⟩ hub) ?_
  by_contra! hlt
  have hgap : 0 < c - sSup E := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (c - sSup E))
  obtain ⟨i, p, e, hp, hie, hag, hspan⟩ := long_agreement n
  obtain ⟨hper, hcomp⟩ := hspan 0
  simp only [span, mass_zero_weight, Nat.add_sub_cancel_left, zero_add, accumulated,
    Nat.sub_zero] at hper hcomp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlarge : 2 / (c - sSup E) < p := by
    have hn' : (n : ℝ) ≤ p := by
      exact_mod_cast (show n ≤ p by rw [hper]; have := weight_ge_succ n; omega)
    exact hn.trans_le hn'
  have hlarge' := (div_lt_iff₀ hgap).mp hlarge
  have hle := (div_le_iff₀ hp').mp (le_csSup hbdd (hmem i p e hp hie hag))
  have hcomp' : ((e - i + p : ℕ) : ℝ) = 4 * p + 2 * accumulated n := by
    exact_mod_cast (show e - i + p = 4 * p + 2 * accumulated n by omega)
  rw [hcomp'] at hle
  have ha := (accumulated_bounds n).1
  rw [← hper] at ha
  dsimp [c] at hlarge'
  linarith

end

end MetaMathlibExt
