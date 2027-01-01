/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Faithfulness
public import MathlibExt.GroupTheory.BraidGroupShared
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith

/-!
# Positive words, divisibility and crossing counts of braids

Divisibility of positive braids and the half twist, after F. A. Garside, the permutation of the
strands of a positive word, and the count of crossings in a specified direction for an ordered pair
of strands.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal.Periodic

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup CoxeterMatrix.ArtinGroup.Internal

noncomputable section

local notation "Br" n:arg =>
  PresentedGroup (CoxeterMatrix.artinRelationsSet (CoxeterMatrix.A (n - 1)))
local notation "W" n:arg => List (Fin (n - 1))

/-- Positive words that spell the same braid are equivalent. -/
theorem word_rel {n : ℕ} (v w : W n) (h : wordValue v = wordValue w) :
    PositiveEq v w := by
  have hq : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hq' : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact PositiveEq.refl _
    | cons i w =>
      have hh := equality_endpoint n _ hq.ne' [] (i :: w) (congrArg _ h)
      have hz := endpoint_prefix_zero n (1 / 2) i w
      rw [← hh, endpoint_nil, start_projection n i.val (i.val + 1) (by omega)
        (by have := i.isLt; omega)] at hz
      exact (one_ne_zero hz).elim
  | cons i v ih =>
    have hh := equality_endpoint n _ hq.ne' (i :: v) w (congrArg _ h)
    have hz := endpoint_prefix_zero n (1 / 2) i v
    rw [hh] at hz
    obtain ⟨u, hu⟩ := detectable_prefix n _ hq hq' w i hz
    rw [hu.value, wordValue_cons, wordValue_cons] at h
    exact ((ih u (mul_left_cancel h)).cons i).trans hu.symm

/-- The word `v` repeated `k` times. -/
abbrev reps {n : ℕ} (v : W n) (k : ℕ) := (List.replicate k v).flatten

/-- Repeating a word spells a power of its braid. -/
theorem reps_value {n : ℕ} (v : W n) (k : ℕ) :
    wordValue (reps v k) = wordValue v ^ k := by
  induction k with
  | zero => simp [reps, wordValue_nil]
  | succ k ih =>
    change wordValue (v ++ reps v k) = _
    rw [wordValue_append, ih, pow_succ']

/-- The braid `y` is `x` times a positive braid. -/
def Below {n : ℕ} (x y : Br n) := PositiveBraid (x⁻¹ * y)

local infix:50 " ≪ᵦ " => Below

private theorem bRefl {n : ℕ} (x : Br n) : x ≪ᵦ x := by
  simp only [Below, inv_mul_cancel]
  exact positive_one n

/-- Left divisibility is transitive. -/
theorem bTrans {n : ℕ} {x y z : Br n} (h : x ≪ᵦ y) (e : y ≪ᵦ z) : x ≪ᵦ z := by
  unfold Below at *
  simpa only [mul_assoc, mul_inv_cancel_left] using h.mul e

/-- Left divisibility is unchanged by multiplication on the left. -/
theorem bLeft {n : ℕ} (a : Br n) {x y : Br n} : a * x ≪ᵦ a * y ↔ x ≪ᵦ y := by
  simp only [Below, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private theorem bLower {n : ℕ} (x y : Br n) : ∃ z, z ≪ᵦ x ∧ z ≪ᵦ y := by
  obtain ⟨i, u, hu, hx⟩ := fraction_form n (x⁻¹ * y)
  refine ⟨x * (centralTwist n ^ i)⁻¹, ?_, ?_⟩
  · rw [Below, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact (centralTwist_positive n).pow i
  · rw [Below, mul_inv_rev, inv_inv, mul_assoc, hx, mul_inv_cancel_left]
    exact hu

/-- A braid generator. -/
abbrev atom {n : ℕ} (i : Fin (n - 1)) : Br n := PresentedGroup.of i

/-- Every braid divides its product with a generator. -/
theorem bStep {n : ℕ} (x : Br n) (i : Fin (n - 1)) : x ≪ᵦ x * atom i := by
  rw [Below, inv_mul_cancel_left]
  exact positive_generator i

/-- A right quotient of divisible braids is spelled by a word. -/
theorem bWord {n : ℕ} {x y : Br n} (h : x ≪ᵦ y) :
    ∃ v : W n, y = x * wordValue v := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by rw [hv, mul_inv_cancel_left]⟩

private theorem bCases {n : ℕ} {x y : Br n} (h : x ≪ᵦ y) :
    x = y ∨ ∃ i : Fin (n - 1), x * atom i ≪ᵦ y := by
  obtain ⟨v, rfl⟩ := bWord h
  cases v with
  | nil => left; rw [wordValue_nil, mul_one]
  | cons i v =>
    right
    refine ⟨i, ?_⟩
    rw [wordValue_cons, ← mul_assoc, Below, inv_mul_cancel_left]
    exact ⟨v, rfl⟩

/-- If `i < j` and both generators left-divide `x`, then `x` starts with `i, j` followed by a
positive word, itself left-divisible by `i` when `j = i + 1`. -/
theorem bTwo {n : ℕ} (i j : Fin (n - 1)) (hij : i.val < j.val)
    (x : Br n) (hi : atom i ≪ᵦ x) (hj : atom j ≪ᵦ x) :
    ∃ v : W n, x = atom i * atom j * wordValue v ∧
      (i.val + 1 = j.val → atom i ≪ᵦ wordValue v) := by
  obtain ⟨w, hw⟩ := bWord hi
  obtain ⟨u, hu⟩ := bWord hj
  have hr : PositiveEq (i :: w) (j :: u) := word_rel _ _ (hw.symm.trans hu)
  let q : ℝ := 1 / 2
  have hq : 0 < q := half_pos zero_lt_one
  have hq' : q < 1 := half_lt_self zero_lt_one
  have hz := endpoint_prefix_zero n q j u
  rw [← hr.endpoint q, endpoint_cons] at hz
  have hjn : j.val + 1 < n := by have := j.isLt; omega
  have hz' := (zeroStep_formula n q hq hq' i.val j.val (j.val + 1) (by omega)
    (by omega) hjn (endpoint_nonnegative n q hq hq' w)).mp hz
  have hne : j.val + 1 ≠ i.val := by omega
  simp only [zeroStep, hij.ne', hne, not_lt_of_ge hij.le, and_false, false_and, ite_false] at hz'
  have hzj : coordinateProjection n j.val (j.val + 1) (endpoint n q w) = 0 := by
    by_cases e : i.val + 1 = j.val
    · rw [ite_eq_left e.symm, e] at hz'
      exact hz'.1
    · rw [ite_eq_right (Ne.symm e)] at hz'
      exact hz'
  obtain ⟨v, hv⟩ := detectable_prefix n q hq hq' w j hzj
  refine ⟨v, by rw [hw, hv.value, wordValue_cons, mul_assoc], ?_⟩
  intro hadj
  have hz₀ : coordinateProjection n i.val (j.val + 1) (endpoint n q w) = 0 := by
    rw [ite_eq_left hadj.symm] at hz'
    exact hz'.2
  rw [hv.endpoint q, endpoint_cons] at hz₀
  have hh := (zeroStep_formula n q hq hq' j.val i.val (j.val + 1) hjn
    (by omega) hjn (endpoint_nonnegative n q hq hq' v)).mp hz₀
  have hzi : coordinateProjection n i.val (i.val + 1) (endpoint n q v) = 0 := by
    simpa [zeroStep, hadj, hij.ne, hij] using hh
  obtain ⟨z, hzv⟩ := detectable_prefix n q hq hq' v i hzi
  rw [hzv.value, wordValue_cons, Below, inv_mul_cancel_left]
  exact ⟨z, rfl⟩

private def IsJoin {n : ℕ} (x y z : Br n) :=
  x ≪ᵦ z ∧ y ≪ᵦ z ∧ ∀ t, x ≪ᵦ t → y ≪ᵦ t → z ≪ᵦ t

private theorem joinAtomsLt {n : ℕ} (i j : Fin (n - 1)) (hij : i.val < j.val) :
    ∃ z, IsJoin (atom i) (atom j) z := by
  by_cases h : i.val + 1 = j.val
  · have hr : atom i * atom j * atom i = atom j * atom i * atom j := braid_adjacent i j h
    refine ⟨atom i * atom j * atom i, bTrans (bStep _ j) (bStep _ i), ?_, ?_⟩
    · rw [hr]
      exact bTrans (bStep _ i) (bStep _ j)
    · intro t ht hu
      obtain ⟨v, rfl, hv⟩ := bTwo i j hij t ht hu
      exact (bLeft _).mpr (hv h)
  · have hr : atom i * atom j = atom j * atom i := braid_far i j (by omega)
    refine ⟨atom i * atom j, bStep _ j, hr.symm ▸ bStep (atom j) i, ?_⟩
    intro t ht hu
    obtain ⟨v, rfl, _⟩ := bTwo i j hij t ht hu
    rw [Below, inv_mul_cancel_left]
    exact ⟨v, rfl⟩

private theorem joinSteps {n : ℕ} (x : Br n) (i j : Fin (n - 1)) :
    ∃ z, IsJoin (x * atom i) (x * atom j) z := by
  have hh : ∃ z, IsJoin (atom i) (atom j) z := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact joinAtomsLt i j h
    · exact ⟨_, bRefl _, bRefl _, fun _ h _ => h⟩
    · obtain ⟨z, hi, hj, he⟩ := joinAtomsLt j i h
      exact ⟨z, hj, hi, fun t a b => he t b a⟩
  obtain ⟨z, hi, hj, he⟩ := hh
  refine ⟨x * z, (bLeft x).mpr hi, (bLeft x).mpr hj, ?_⟩
  intro t ht hu
  have aux (a : Br n) : x * a ≪ᵦ t ↔ a ≪ᵦ x⁻¹ * t := by
    rw [← bLeft x (x := a), mul_inv_cancel_left]
  exact (aux z).mpr (he _ ((aux _).mp ht) ((aux _).mp hu))

/-- The braid divides every member of the family. -/
def Minor {n : ℕ} (S : ℕ → Br n) (x : Br n) := ∀ r, x ≪ᵦ S r

private theorem minorDirected {n : ℕ} {S : ℕ → Br n} (x : Br n) (v : W n)
    (hv : S 0 = x * wordValue v) (y z : Br n) (hy : Minor S y) (hz : Minor S z)
    (hxy : x ≪ᵦ y) (hxz : x ≪ᵦ z) : ∃ u, Minor S u ∧ y ≪ᵦ u ∧ z ≪ᵦ u := by
  induction hl : v.length using Nat.strong_induction_on generalizing x v y z with
  | ind l ih =>
    have step (i : Fin (n - 1)) (t u : Br n) (ht : Minor S t) (hu : Minor S u)
        (hat : x * atom i ≪ᵦ t) (hau : x * atom i ≪ᵦ u) :
        ∃ r, Minor S r ∧ t ≪ᵦ r ∧ u ≪ᵦ r := by
      obtain ⟨w, hw⟩ := bWord (bTrans hat (ht 0))
      have hwv : wordValue v = wordValue (i :: w) := by
        apply mul_left_cancel (a := x)
        rw [← hv, hw, wordValue_cons, mul_assoc]
      have hlen := (word_rel _ _ hwv).length
      rw [List.length_cons] at hlen
      exact ih w.length (by omega) _ w hw _ _ ht hu hat hau rfl
    rcases bCases hxy with rfl | ⟨i, hi⟩
    · exact ⟨z, hz, hxz, bRefl _⟩
    rcases bCases hxz with rfl | ⟨j, hj⟩
    · exact ⟨y, hy, bRefl _, hxy⟩
    obtain ⟨d, hdi, hdj, hd⟩ := joinSteps x i j
    have hdm : Minor S d := fun r => hd _ (bTrans hi (hy r)) (bTrans hj (hz r))
    obtain ⟨t, ht, hyt, hdt⟩ := step i y d hy hdm hi hdi
    obtain ⟨u, hu, htu, hzu⟩ := step j t z ht hz (bTrans hdj hdt) hj
    exact ⟨u, hu, bTrans hyt htu, hzu⟩

/-- Left divisibility is antisymmetric. -/
theorem bAnti {n : ℕ} {x y : Br n} (hxy : x ≪ᵦ y) (hyx : y ≪ᵦ x) : x = y := by
  obtain ⟨v, hv⟩ := bWord hxy
  obtain ⟨w, hw⟩ := bWord hyx
  have he : wordValue (v ++ w) = wordValue (n := n) [] := by
    apply mul_left_cancel (a := x)
    rw [wordValue_append, ← mul_assoc, ← hv, ← hw, wordValue_nil, mul_one]
  have hl := (word_rel _ _ he).length
  have hv₀ : v = [] := by
    simp only [List.length_append, List.length_nil] at hl
    exact List.length_eq_zero_iff.mp (by omega)
  rw [hv, hv₀, wordValue_nil, mul_one]

private theorem greatestMinor {n : ℕ} (S : ℕ → Br n) (x : Br n) (hx : Minor S x) :
    ∃ g, Minor S g ∧ ∀ y, Minor S y → y ≪ᵦ g := by
  obtain ⟨v, hv⟩ := bWord (hx 0)
  induction hl : v.length using Nat.strong_induction_on generalizing x v with
  | ind l ih =>
    by_cases h : ∃ i : Fin (n - 1), Minor S (x * atom i)
    · obtain ⟨i, hi⟩ := h
      obtain ⟨w, hw⟩ := bWord (hi 0)
      have hwv : wordValue v = wordValue (i :: w) := by
        apply mul_left_cancel (a := x)
        rw [← hv, hw, wordValue_cons, mul_assoc]
      have hlen := (word_rel _ _ hwv).length
      rw [List.length_cons] at hlen
      exact ih w.length (by omega) _ hi w hw rfl
    refine ⟨x, hx, ?_⟩
    intro y hy
    obtain ⟨z, hzx, hzy⟩ := bLower x y
    obtain ⟨w, hw⟩ := bWord (bTrans hzx (hx 0))
    obtain ⟨u, hu, hxu, hyu⟩ := minorDirected z w hw _ _ hx hy hzx hzy
    rcases bCases hxu with rfl | ⟨i, hi⟩
    · exact hyu
    · exact (h ⟨i, fun r => bTrans hi (hu r)⟩).elim

/-- A family of braids with period `k > 0` has a greatest common left divisor. -/
theorem periodicMinor {n k : ℕ} (S : ℕ → Br n) (hk : 0 < k)
    (h : ∀ i, S (k + i) = S i) : ∃ g, Minor S g ∧ ∀ y, Minor S y → y ≪ᵦ g := by
  have hb (m : ℕ) : ∃ x, ∀ i < m, x ≪ᵦ S i := by
    induction m with
    | zero => exact ⟨1, by intros; omega⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, hym⟩ := bLower x (S m)
      refine ⟨y, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · exact hym
      · exact bTrans hy (hx i hl)
  obtain ⟨x, hx⟩ := hb k
  apply greatestMinor S x
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i k with hl | hl
    · exact hx i hl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [h]
      exact ih j (by omega)

/-- Conjugation by the braid keeps positive braids positive. -/
def NormalizesPositive {n : ℕ} (a : Br n) :=
  ∀ u, PositiveBraid u → PositiveBraid (a * u * a⁻¹)

/-- If `a ^ k = b ^ k` is central for `k > 0` and conjugation by `a` preserves positivity, then `a`
and `b` are conjugate. -/
theorem normalizedRoot {n k : ℕ} (a b : Br n) (hk : 0 < k)
    (h : a ^ k = b ^ k) (ha : NormalizesPositive a)
    (hz : ∀ x, Commute (a ^ k) x) : IsConj a b := by
  let S (i : ℕ) := b ^ i * (a ^ i)⁻¹
  have hper (i : ℕ) : S (k + i) = S i := by
    unfold S
    rw [Nat.add_comm, pow_add, pow_add, h, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  obtain ⟨g, hg, hmax⟩ := periodicMinor S hk hper
  let F (x : Br n) := b * x * a⁻¹
  have mono (x y : Br n) (he : x ≪ᵦ y) : F x ≪ᵦ F y := by
    unfold Below F
    rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc,
      inv_mul_cancel_left]
    simpa only [mul_assoc] using ha _ he
  have step (i : ℕ) : F (S i) = S (i + 1) := by
    unfold F S
    rw [pow_succ', pow_succ' a, mul_inv_rev]
    simp only [mul_assoc]
  have h₁ : F g ≪ᵦ g := by
    apply hmax
    have aux (i : ℕ) : F g ≪ᵦ S (i + 1) := (step i) ▸ mono _ _ (hg i)
    intro i
    cases i with
    | zero =>
      rw [← hper, Nat.add_zero]
      simpa [Nat.sub_add_cancel hk] using aux (k - 1)
    | succ j => exact aux j
  have dec (i : ℕ) : b ^ (i + 1) * g * (a ^ (i + 1))⁻¹ ≪ᵦ F g := by
    induction i with
    | zero => simpa [F] using bRefl (F g)
    | succ i ih =>
      have ht := mono _ _ (bTrans ih h₁)
      rw [pow_succ' b (i + 1), pow_succ' a (i + 1), mul_inv_rev]
      simpa only [F, mul_assoc] using ht
  have h₂ := dec (k - 1)
  rw [Nat.sub_add_cancel hk, ← h, (hz g).eq, mul_inv_cancel_right] at h₂
  have he : b * g * a⁻¹ = g := bAnti h₁ h₂
  exact isConj_iff.mpr ⟨g, by rw [← (mul_inv_eq_iff_eq_mul.mp he), mul_inv_cancel_right]⟩

private theorem torsionFree {n k : ℕ} (a : Br n) (hk : 0 < k) (h : a ^ k = 1) : a = 1 := by
  have h₁ : NormalizesPositive (1 : Br n) := by
    intro u hu
    simpa using hu
  have h₂ : ∀ x : Br n, Commute ((1 : Br n) ^ k) x := by
    intro x
    rw [one_pow]
    exact Commute.one_left _
  obtain ⟨c, hc⟩ := isConj_iff.mp (normalizedRoot 1 a hk (by rw [one_pow, h]) h₁ h₂)
  simpa using hc.symm

/-- Commuting braids with equal `k`-th powers for `k > 0` are equal. -/
theorem commuting_unique {n k : ℕ} (a b : Br n) (hk : 0 < k) (h : a ^ k = b ^ k)
    (hab : Commute a b) : a = b := by
  apply eq_of_mul_inv_eq_one
  apply torsionFree _ hk
  rw [(Commute.inv_right_iff.mpr hab).mul_pow, inv_pow, h, mul_inv_cancel]

/-- The half twist on all strands. -/
abbrev delta (n : ℕ) := halfTwist n (n - 1)

/-- The half twist normalizes the positive braids. -/
theorem delta_normalizes (n : ℕ) : NormalizesPositive (delta n) := by
  rintro u ⟨v, rfl⟩
  induction v with
  | nil =>
    rw [wordValue_nil, mul_one, mul_inv_cancel]
    exact positive_one n
  | cons i v ih =>
    have h := halfTwist_reverse n (n - 1) i.val i.isLt le_rfl
    rw [standardGenerator_of] at h
    unfold delta at *
    rw [wordValue_cons, ← mul_assoc, h, mul_assoc, mul_assoc]
    rw [mul_assoc] at ih
    exact (positive_standardGenerator n _).mul ih

/-- Natural powers of a braid normalizing the positive braids also normalize them. -/
theorem normalPower {n : ℕ} {a : Br n} (h : NormalizesPositive a) (k : ℕ) :
    NormalizesPositive (a ^ k) := by
  induction k with
  | zero =>
    intro u hu
    simpa using hu
  | succ k ih =>
    intro u hu
    rw [pow_succ', mul_inv_rev]
    simpa only [mul_assoc] using h _ (ih _ hu)

/-- If `a ^ k` is positive for `k > 0`, then `a` is conjugate to the value of a positive word. -/
theorem positiveConjugate {n k : ℕ} (a : Br n) (hk : 0 < k)
    (h : PositiveBraid (a ^ k)) : ∃ v : W n, IsConj a (wordValue v) := by
  let S (i : ℕ) := a ^ (i % k)
  have hper (i : ℕ) : S (k + i) = S i := by simp [S]
  obtain ⟨g, hg, hmax⟩ := periodicMinor S hk hper
  have hm : Minor S (a⁻¹ * g) := by
    intro i
    rw [← bLeft a, mul_inv_cancel_left]
    change g ≪ᵦ a * a ^ (i % k)
    rw [← pow_succ']
    rcases Nat.eq_or_lt_of_le (show i % k + 1 ≤ k from Nat.mod_lt i hk) with he | hl
    · rw [he]
      have hg₀ := hg 0
      simp only [S, Nat.zero_mod, pow_zero] at hg₀
      exact bTrans hg₀ (by rw [Below, inv_one, one_mul]; exact h)
    · simpa only [S, Nat.mod_eq_of_lt hl] using hg (i % k + 1)
  have hle := hmax _ hm
  rw [Below, mul_inv_rev, inv_inv] at hle
  obtain ⟨v, hv⟩ := hle
  exact ⟨v, isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv, hv]⟩⟩

/-- Two braids whose squares are the same nonnegative power of the full twist are conjugate. -/
theorem centralRootTwo {n m : ℕ} (a b : Br n) (ha : a ^ 2 = centralTwist n ^ m)
    (hb : b ^ 2 = centralTwist n ^ m) : IsConj a b := by
  have hd : (delta n ^ m) ^ 2 = centralTwist n ^ m := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  have hz (x : Br n) : Commute ((delta n ^ m) ^ 2) x := by
    rw [hd]
    exact (centralTwist_commutes n x).pow_left m
  have hn := normalPower (delta_normalizes n) m
  exact (normalizedRoot _ _ (by decide) (hd.trans ha.symm) hn hz).symm.trans
    (normalizedRoot _ _ (by decide) (hd.trans hb.symm) hn hz)

section Reduction
section
variable {n : ℕ}

/-- Let `p > 1` be coprime to the natural number `m`. If positive `p`-th roots of the full twist
are conjugate, then any two `p`-th roots of its `m`-th power are conjugate. -/
theorem centralCoprime {m p : ℕ} (hp₁ : 1 < p) (hd : p.Coprime m)
    (ht : ∀ v w : W n, wordValue v ^ p = centralTwist n → wordValue w ^ p = centralTwist n →
      IsConj (wordValue v) (wordValue w)) (a b : Br n)
    (ha : a ^ p = centralTwist n ^ m) (hb : b ^ p = centralTwist n ^ m) : IsConj a b := by
  obtain ⟨r, hr, hmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hd.symm hp₁
  let s := m * r / p
  have hrs : m * r = 1 + p * s := by
    have h := Nat.mod_add_div (m * r) p
    rw [hmod] at h
    exact h.symm
  let f (x : Br n) := x ^ r * (centralTwist n ^ s)⁻¹
  have hf (x : Br n) (hx : x ^ p = centralTwist n ^ m) : (f x) ^ p = centralTwist n := by
    have hc := ((centralTwist_commutes n (x ^ r)).pow_left s).symm
    unfold f
    rw [(Commute.inv_right_iff.mpr hc).mul_pow, inv_pow, ← pow_mul, Nat.mul_comm r,
      pow_mul, hx, ← pow_mul, hrs, pow_add, pow_one, Nat.mul_comm p, pow_mul, mul_inv_cancel_right]
  have lift (x : Br n) (hx : x ^ p = centralTwist n ^ m) : (f x) ^ m = x := by
    have hc := ((centralTwist_commutes n (x ^ r)).pow_left s).symm
    unfold f
    rw [(Commute.inv_right_iff.mpr hc).mul_pow, inv_pow, ← pow_mul, Nat.mul_comm r,
      hrs, pow_add, pow_one, pow_mul, hx, ← pow_mul, ← pow_mul (centralTwist n),
      Nat.mul_comm m s, mul_inv_cancel_right]
  obtain ⟨v, hv⟩ := positiveConjugate (f a) (by omega : 0 < p)
    (by rw [hf a ha]; exact centralTwist_positive n)
  obtain ⟨w, hw⟩ := positiveConjugate (f b) (by omega : 0 < p)
    (by rw [hf b hb]; exact centralTwist_positive n)
  have tr (x y : Br n) (he : x ^ p = centralTwist n) (hc : IsConj x y) :
      y ^ p = centralTwist n := by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    rw [conj_pow, he, (centralTwist_commutes n c).symm.eq, mul_inv_cancel_right]
  have h := ht v w (tr _ _ (hf _ ha) hv) (tr _ _ (hf _ hb) hw)
  have hh := ((hv.trans h).trans hw.symm).pow m
  rwa [lift a ha, lift b hb] at hh

end
end Reduction

private def shiftAtom {m n : ℕ} (d : ℕ) (h : d + m ≤ n) (i : Fin (m - 1)) : Br n :=
  atom (n := n) ⟨d + i.val, by have := i.isLt; omega⟩

private theorem shiftRels {m n : ℕ} (d : ℕ) (h : d + m ≤ n) :
    ∀ r ∈ (CoxeterMatrix.A (m - 1)).artinRelationsSet,
      FreeGroup.lift (shiftAtom d h) r = 1 := by
  rintro r ⟨i, j, hij, _, rfl⟩
  simp only [CoxeterMatrix.artinRelation, map_mul, map_inv, CoxeterMatrix.map_alternatingWord,
    FreeGroup.lift_apply_of, mul_inv_eq_one]
  let f (i : Fin (m - 1)) : Fin (n - 1) := ⟨d + i.val, by have := i.isLt; omega⟩
  have hf : f i ≠ f j := fun he => hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  have hh : (CoxeterMatrix.A (m - 1)).M i j = (CoxeterMatrix.A (n - 1)).M (f i) (f j) := by
    change (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) =
      if f i = f j then 1 else if (f j).val + 1 = (f i).val ∨ (f i).val + 1 = (f j).val
      then 3 else 2
    simp only [hij, hf, ite_false, f, Nat.add_assoc, Nat.add_right_inj]
  rw [hh]
  exact CoxeterMatrix.ArtinGroup.braid_relation _ hf (by
    change (if f i = f j then 1 else if (f j).val + 1 = (f i).val ∨ (f i).val + 1 = (f j).val
      then 3 else 2) ≠ 0
    split_ifs <;> decide)

private def shiftHom {m n : ℕ} (d : ℕ) (h : d + m ≤ n) : Br m →* Br n :=
  PresentedGroup.toGroup (shiftRels d h)

private theorem shift_of {m n : ℕ} (d : ℕ) (h : d + m ≤ n) (i : Fin (m - 1)) :
    shiftHom d h (atom i) = shiftAtom d h i := PresentedGroup.toGroup.of _

private theorem commute_range {m n : ℕ} (a : Br n) (f : Br m →* Br n)
    (h : ∀ i : Fin (m - 1), Commute a (f (atom i))) (x : Br m) : Commute a (f x) := by
  induction x using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, map_one]; exact Commute.one_right _
    | of i => exact h i
    | inv_of i ih => rw [map_inv, map_inv]; exact Commute.inv_right_iff.mpr ih
    | mul v w hv hw => rw [map_mul, map_mul]; exact hv.mul_right hw

private abbrev Parts (n : ℕ) (j : Fin (n - 1)) := (Br (j.val + 1)) × (Br (n - (j.val + 1)))
private def paste {n : ℕ} (j : Fin (n - 1)) : Parts n j →* Br n :=
  let f : Br (j.val + 1) →* Br n := shiftHom 0 (by have := j.isLt; omega)
  let g : Br (n - (j.val + 1)) →* Br n := shiftHom (j.val + 1) (by have := j.isLt; omega)
  { toFun := fun x => f x.1 * g x.2
    map_one' := by simp
    map_mul' := by
      intro x y
      have hc : Commute (f y.1) (g x.2) := by
        apply commute_range _ g _ x.2
        intro b
        apply Commute.symm
        apply commute_range _ f _ y.1
        intro a
        apply Commute.symm
        dsimp only [f, g]
        rw [shift_of, shift_of]
        unfold shiftAtom atom
        exact braid_far _ _ (by dsimp; have := a.isLt; omega)
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
      rw [← mul_assoc (f y.1), hc.eq, mul_assoc] }

private abbrev cutAtom {n : ℕ} (j i : Fin (n - 1)) : WithZero (Parts n j) :=
  if h : i.val < j.val then
    ↑((atom (n := j.val + 1) ⟨i.val, by omega⟩, 1) : Parts n j)
  else if h : j.val < i.val then
    ↑((1, atom (n := n - (j.val + 1)) ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩) : Parts n j)
  else 0

private theorem cut_adj {n : ℕ} (j i k : Fin (n - 1)) (h : i.val + 1 = k.val) :
    cutAtom j i * cutAtom j k * cutAtom j i = cutAtom j k * cutAtom j i * cutAtom j k := by
  unfold cutAtom
  split_ifs <;> try first | omega | simp only [zero_mul, mul_zero]
  all_goals
    simp only [← WithZero.coe_mul, WithZero.coe_inj, Prod.mk_mul_mk, one_mul]
    congr 1
    exact braid_adjacent _ _ (by dsimp; omega)

private theorem cut_far {n : ℕ} (j i k : Fin (n - 1)) (h : i.val + 1 < k.val) :
    cutAtom j i * cutAtom j k = cutAtom j k * cutAtom j i := by
  unfold cutAtom
  split_ifs <;> try first | omega | simp only [zero_mul, mul_zero]
  all_goals
    simp only [← WithZero.coe_mul, WithZero.coe_inj, Prod.mk_mul_mk, one_mul, mul_one]
  all_goals
    congr 1
    exact braid_far _ _ (by dsimp; omega)

private def cut {n : ℕ} (j : Fin (n - 1)) (v : W n) := (v.map (cutAtom j)).prod

private theorem cut_paste {n : ℕ} (j : Fin (n - 1)) (v : W n) (h : j ∉ v) :
    ∃ a : Parts n j, cut j v = ↑a ∧ paste j a = wordValue v := by
  induction v with
  | nil => exact ⟨1, rfl, map_one _⟩
  | cons i v ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨x, hx, hv⟩ := ih h.2
    have hi : ∃ y : Parts n j, cutAtom j i = ↑y ∧ paste j y = atom i := by
      unfold cutAtom
      split_ifs with h₁ h₂
      · refine ⟨_, rfl, ?_⟩
        simp only [paste, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one, shift_of]
        unfold shiftAtom
        congr 1
        exact Fin.ext (by simp)
      · refine ⟨_, rfl, ?_⟩
        simp only [paste, MonoidHom.coe_mk, OneHom.coe_mk, map_one, one_mul, shift_of]
        unfold shiftAtom
        congr 1
        exact Fin.ext (by dsimp; omega)
      · exact (h.1 (Fin.ext (by omega))).elim
    obtain ⟨y, hy, he⟩ := hi
    refine ⟨y * x, ?_, ?_⟩
    · change cutAtom j i * cut j v = _
      rw [hy, hx, WithZero.coe_mul]
    · rw [map_mul, he, hv, wordValue_cons]

private theorem cut_zero {n : ℕ} (j : Fin (n - 1)) (v : W n) (h : j ∈ v) : cut j v = 0 := by
  induction v with
  | nil => contradiction
  | cons i v ih =>
    change cutAtom j i * cut j v = _
    rcases List.mem_cons.mp h with rfl | hl
    · simp [cutAtom]
    · rw [ih hl, mul_zero]

private theorem cut_pow {n : ℕ} (j : Fin (n - 1)) (v : W n) (k : ℕ) :
    cut j (reps v k) = cut j v ^ k := by
  induction k with
  | zero => simp [cut, reps]
  | succ k ih =>
    change cut j (v ++ reps v k) = _
    rw [pow_succ', ← ih]
    simp only [cut, List.map_append, List.prod_append]

/-- The word uses every generator. -/
def Full {n : ℕ} (v : W n) := ∀ j : Fin (n - 1), j ∈ v

private theorem far_word {n : ℕ} (v : W n) (j : Fin (n - 1))
    (h : ∀ i ∈ v, i.val + 1 < j.val) : Commute (wordValue v) (atom j) := by
  induction v with
  | nil => exact Commute.one_left _
  | cons i v ih =>
    rw [wordValue_cons]
    exact (show Commute (atom i) (atom j) from braid_far _ _ (h i (by simp))).mul_left
      (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private def Spectrum {n : ℕ} (m : ℕ) (v : W n) :=
  v.Nodup ∧ ∀ i : Fin (n - 1), i ∈ v ↔ i.val < m

private theorem coxeterWord {n m : ℕ} (hm : m ≤ n - 1) (v : W n) (hv : Spectrum m v) :
    ∃ c : Br n, c * wordValue v * c⁻¹ = ascending n m ∧
      ∀ j : Fin (n - 1), m ≤ j.val → Commute c (atom j) := by
  induction m generalizing v with
  | zero =>
    cases v with
    | nil => exact ⟨1, by simp [wordValue_nil, ascending], fun _ _ => Commute.one_left _⟩
    | cons i v => exact ((Nat.not_lt_zero _) ((hv.2 i).mp (by simp))).elim
  | succ m ih =>
    let k : Fin (n - 1) := ⟨m, hm⟩
    have hk : k ∈ v := (hv.2 k).mpr (Nat.lt_succ_self _)
    obtain ⟨u, t, rfl⟩ := List.append_of_mem hk
    have hnd : (k :: (u ++ t)).Nodup := (List.perm_middle).nodup_iff.mp hv.1
    obtain ⟨hk', hd⟩ := List.nodup_cons.mp hnd
    have hs : Spectrum m (u ++ t) := by
      refine ⟨hd, ?_⟩
      intro i
      have h := hv.2 i
      simp only [List.mem_append, List.mem_cons, ← Fin.val_inj] at h
      by_cases hki : i = k
      · subst i
        exact iff_of_false hk' (lt_irrefl m)
      have hne : i.val ≠ m := fun e => hki (Fin.ext e)
      have hkval : k.val = m := rfl
      rw [List.mem_append]
      grind
    obtain ⟨c, hc, hc'⟩ := ih (by omega) (u ++ t) hs
    have hs' (j : Fin (n - 1)) (hj : m + 1 ≤ j.val) : Commute (wordValue (u ++ t)) (atom j) :=
      far_word _ _ (fun i hi => by have := (hs.2 i).mp hi; omega)
    have h₀ : (∀ i ∈ t, i.val + 1 < k.val) ∨ (∀ i ∈ u, i.val + 1 < k.val) := by
      by_cases h : ∀ i ∈ t, i.val + 1 < k.val
      · exact Or.inl h
      push Not at h
      obtain ⟨i, hit, hi⟩ := h
      right
      intro j hju
      have hi' := (hs.2 i).mp (List.mem_append.mpr (.inr hit))
      have hj' := (hs.2 j).mp (List.mem_append.mpr (.inl hju))
      have hne : j ≠ i := fun he => (List.disjoint_of_nodup_append hd) hju (he.symm ▸ hit)
      have hkval : k.val = m := rfl
      omega
    have htarget : c * (wordValue (u ++ t) * atom k) * c⁻¹ = ascending n (m + 1) := by
      rw [ascending, ← hc, standardGenerator_of k]
      have hh := (Commute.inv_left_iff.mpr (hc' k le_rfl)).symm.eq
      simp only [mul_assoc]
      rw [hh]
    rcases h₀ with hright | hleft
    · refine ⟨c, ?_, fun j hj => hc' j (by omega)⟩
      have hcom := (far_word t k hright).symm.eq
      rw [wordValue_append, wordValue_cons]
      change c * (wordValue u * (atom k * wordValue t)) * c⁻¹ = _
      rw [hcom, ← mul_assoc (wordValue u), ← wordValue_append]
      exact htarget
    · refine ⟨c * wordValue (u ++ t), ?_, fun j hj => (hc' j (by omega)).mul_left (hs' j hj)⟩
      have heq : wordValue (u ++ k :: t) = atom k * wordValue (u ++ t) := by
        rw [wordValue_append, wordValue_cons, wordValue_append, ← mul_assoc,
          (far_word u k hleft).eq, mul_assoc]
      rw [heq]
      simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using htarget

private theorem full_short {n : ℕ} (v : W n) (h : Full v) (hl : v.length = n - 1) :
    IsConj (wordValue v) (ascending n (n - 1)) := by
  have hfin : v.toFinset = Finset.univ := by ext i; simp [h i]
  have hlen : v.toFinset.card = v.length := by rw [hfin, hl, Finset.card_univ, Fintype.card_fin]
  have hnd : v.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦v⟧)).mp hlen
  obtain ⟨c, hc, _⟩ := coxeterWord le_rfl v ⟨hnd, fun i => iff_of_true (h i) i.isLt⟩
  exact isConj_iff.mpr ⟨c, hc⟩

private theorem reps_length {n : ℕ} (v : W n) (k : ℕ) : (reps v k).length = v.length * k := by
  induction k with
  | zero => simp [reps]
  | succ k ih =>
    change (v ++ reps v k).length = _
    rw [List.length_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem powers_length {n k : ℕ} (v w : W n) (hk : 0 < k)
    (h : wordValue v ^ k = wordValue w ^ k) : v.length = w.length := by
  have he := (word_rel (reps v k) (reps w k) (by rw [reps_value, reps_value, h])).length
  rw [reps_length, reps_length] at he
  exact Nat.eq_of_mul_eq_mul_right hk he

private theorem descending_word (n m : ℕ) (h : m ≤ n - 1) :
    ∃ v : W n, wordValue v = descending n m ∧ v.length = m := by
  induction m with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨v, hv, hl⟩ := ih (by omega)
    let i : Fin (n - 1) := ⟨m, h⟩
    exact ⟨i::v, by rw [wordValue_cons, hv, descending, standardGenerator_of i],
      by rw [List.length_cons, hl]⟩

private theorem half_word (n m : ℕ) (h : m ≤ n - 1) :
    ∃ v : W n, wordValue v = halfTwist n m ∧ v.length * 2 = m * (m + 1) := by
  induction m with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨v, hv, hl⟩ := ih (by omega)
    obtain ⟨w, hw, hw'⟩ := descending_word n (m + 1) h
    refine ⟨v ++ w, by rw [wordValue_append, hv, hw, halfTwist], ?_⟩
    rw [List.length_append, add_mul, hl, hw']
    ring

/-- For `2 ≤ n`, if the `p`-th power of a positive word is the full twist, its length times `p` is
`(n - 1) * n`. -/
theorem twist_length {n p : ℕ} (hn : 2 ≤ n) (v : W n)
    (ha : wordValue v ^ p = centralTwist n) : v.length * p = (n - 1) * n := by
  obtain ⟨w, hw, hl⟩ := half_word n (n - 1) le_rfl
  have ht := (word_rel (reps v p) (reps w 2) (by rw [reps_value, reps_value, hw, ha]; rfl)).length
  rwa [reps_length, reps_length, hl, Nat.sub_add_cancel (by omega : 1 ≤ n)] at ht

/-- If two words use every generator, the first has length below `n` and their `k`-th powers agree
for `k > 0`, their braids are conjugate. -/
theorem short_pair {n k : ℕ} (v w : W n) (hv : Full v) (hw : Full w) (hk : 0 < k)
    (h : wordValue v ^ k = wordValue w ^ k) (hs : v.length < n) :
    IsConj (wordValue v) (wordValue w) := by
  have ht := List.toFinset_card_le (l := v)
  have hfin : v.toFinset = Finset.univ := by ext i; simp [hv i]
  rw [hfin, Finset.card_univ, Fintype.card_fin] at ht
  have hl : v.length = n - 1 := by omega
  exact (full_short v hv hl).trans (full_short w hw ((powers_length v w hk h).symm.trans hl)).symm

private theorem turnWord {n : ℕ} (u v : W n) :
    IsConj (wordValue (u ++ v)) (wordValue (v ++ u)) := by
  rw [wordValue_append, wordValue_append]
  exact isConj_iff.mpr ⟨wordValue v, by rw [← mul_assoc, mul_inv_cancel_right]⟩

private theorem nodup_full {n : ℕ} (v : W n) (h : Full v) (hl : v.length = n - 1) : v.Nodup := by
  have hfin : v.toFinset = Finset.univ := by ext i; simp [h i]
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦v⟧)).mp
  change v.toFinset.card = v.length
  rw [hfin, hl, Finset.card_univ, Fintype.card_fin]

private def NextTo {n : ℕ} (k i : Fin (n - 1)) := i.val + 1 = k.val ∨ k.val + 1 = i.val

private theorem not_next_comm {n : ℕ} (k : Fin (n - 1)) (v : W n)
    (h : ∀ i ∈ v, ¬NextTo k i) : Commute (wordValue v) (atom k) := by
  induction v with
  | nil => exact Commute.one_left _
  | cons i v ih =>
    rw [wordValue_cons]
    refine Commute.mul_left ?_ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hh := h i (by simp)
    unfold NextTo at hh
    rcases lt_trichotomy i k with h' | rfl | h'
    · exact braid_far i k (by omega)
    · exact Commute.refl _
    · exact (braid_far k i (by omega)).symm

private theorem shift_repeat {n : ℕ} (k : Fin (n - 1)) (u v : W n)
    (hf : Full (u ++ k :: v)) (hl : (u ++ k :: v).length = n - 1)
    (j b : Fin (n - 1)) (hj : j ∈ u) (hb : b ∈ v)
    (hj' : j.val + 1 = k.val) (hb' : k.val + 1 = b.val) :
    ∃ t : W n, Full t ∧ t.length = n - 1 ∧
      IsConj (wordValue (k :: (u ++ k :: v))) (wordValue (j :: t)) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hj
  have hd := nodup_full _ hf hl
  have h₁ : j ∉ l := by
    rw [List.append_assoc] at hd
    exact fun h => List.disjoint_of_nodup_append hd h (List.mem_cons_self ..)
  have h₂ : j ∉ r := by
    rw [List.append_assoc, List.cons_append] at hd
    have hx := (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1
    exact fun h => hx (List.mem_append.mpr (.inl h))
  have h₃ : b ∉ l ++ j :: r := fun h =>
    List.disjoint_of_nodup_append hd h (List.mem_cons_of_mem _ hb)
  have cl : Commute (wordValue l) (atom k) := by
    apply not_next_comm
    intro i hi hh
    have hne : i ≠ j := fun he => h₁ (he ▸ hi)
    have hne' : i ≠ b := fun he => h₃ (List.mem_append.mpr (.inl (he ▸ hi)))
    unfold NextTo at hh
    omega
  have cr : Commute (wordValue r) (atom k) := by
    apply not_next_comm
    intro i hi hh
    have hne : i ≠ j := fun he => h₂ (he ▸ hi)
    have hne' : i ≠ b := fun he => h₃
      (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (he ▸ hi))))
    unfold NextTo at hh
    omega
  let t := k :: j :: (r ++ v ++ l)
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    specialize hf i
    simp only [t, List.mem_cons, List.mem_append] at hf ⊢
    tauto
  · simp only [t, List.length_append, List.length_cons] at hl ⊢
    omega
  · have he : wordValue (k :: ((l ++ j :: r) ++ k :: v)) =
        wordValue (l ++ j :: k :: j :: (r ++ v)) := by
      have hra : atom k * atom j * atom k = atom j * atom k * atom j :=
        (braid_adjacent j k hj').symm
      simp only [wordValue_append, wordValue_cons, mul_assoc]
      unfold atom at cl cr hra
      rw [← mul_assoc (PresentedGroup.of k), cl.symm.eq, mul_assoc, ← mul_assoc (wordValue r),
        cr.eq]
      simp only [← mul_assoc]
      rw [mul_assoc (wordValue l), mul_assoc (wordValue l), hra]
      simp only [mul_assoc]
    rw [he]
    simpa only [t, List.cons_append, List.append_assoc] using
      (turnWord l (j :: k :: j :: (r ++ v)))

private def Doubled {n : ℕ} (x : Br n) := ∃ (k : Fin (n - 1)) (u : W n),
  Full (k :: u) ∧ (k :: u).length = n - 1 ∧ IsConj x (wordValue (k :: k :: u))

private theorem doubled_of_conj {n : ℕ} {x y : Br n} (h : IsConj x y) (hy : Doubled y) :
    Doubled x := by
  obtain ⟨k, u, hf, hl, he⟩ := hy
  exact ⟨k, u, hf, hl, h.trans he⟩

private theorem double_side {n : ℕ} (k : Fin (n - 1)) (u v : W n)
    (hf : Full (u ++ k :: v)) (hl : (u ++ k :: v).length = n - 1)
    (hc : ∀ i ∈ u, ¬NextTo k i) : Doubled (wordValue (k :: (u ++ k :: v))) := by
  refine ⟨k, u ++ v, ?_, ?_, ?_⟩
  · intro i
    specialize hf i
    simp only [List.mem_cons, List.mem_append] at hf ⊢
    tauto
  · simp only [List.length_append, List.length_cons] at hl ⊢
    omega
  · have hh := (not_next_comm k u hc).eq
    unfold atom at hh
    rw [wordValue_cons, wordValue_append, wordValue_cons, ← mul_assoc (wordValue u), hh,
      mul_assoc, wordValue_cons, wordValue_cons, wordValue_append]

private theorem markedDouble {n : ℕ} (k : Fin (n - 1)) (t : W n)
    (hf : Full t) (hl : t.length = n - 1) : Doubled (wordValue (k :: t)) := by
  induction he : k.val using Nat.strong_induction_on generalizing k t with
  | ind m ih =>
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hf k)
    have hf' : Full (v ++ k :: u) := by
      intro i
      specialize hf i
      simp only [List.mem_cons, List.mem_append] at hf ⊢
      tauto
    have hl' : (v ++ k :: u).length = n - 1 := by
      simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    have hrot : IsConj (wordValue (k :: (u ++ k :: v))) (wordValue (k :: (v ++ k :: u))) :=
      turnWord (k :: u) (k :: v)
    by_cases hL : ∀ i ∈ u, ¬NextTo k i
    · exact double_side k u v hf hl hL
    by_cases hR : ∀ i ∈ v, ¬NextTo k i
    · exact doubled_of_conj hrot (double_side k v u hf' hl' hR)
    push Not at hL hR
    obtain ⟨j, hj, hj'⟩ := hL
    obtain ⟨b, hb, hb'⟩ := hR
    have hne : j ≠ b := fun h => List.disjoint_of_nodup_append (nodup_full _ hf hl)
      hj (List.mem_cons_of_mem _ (h.symm ▸ hb))
    unfold NextTo at hj' hb'
    by_cases h : j.val + 1 = k.val
    · obtain ⟨w, hw, hlw, hc⟩ := shift_repeat k u v hf hl j b hj hb h (by omega)
      exact doubled_of_conj hc (ih j.val (by omega) j w hw hlw rfl)
    · obtain ⟨w, hw, hlw, hc⟩ := shift_repeat k v u hf' hl' b j hb hj (by omega) (by omega)
      exact doubled_of_conj (hrot.trans hc) (ih b.val (by omega) b w hw hlw rfl)

private theorem duplicate_split {α : Type} (v : List α) (h : ¬v.Nodup) :
    ∃ (u w : List α) (i : α), v = u ++ i :: w ∧ i ∈ w := by
  induction v with
  | nil => exact (h List.nodup_nil).elim
  | cons i v ih =>
    by_cases hv : i ∈ v
    · exact ⟨[], v, i, rfl, hv⟩
    obtain ⟨u, w, j, he, hj⟩ := ih (fun e => h (List.nodup_cons.mpr ⟨hv, e⟩))
    exact ⟨i :: u, w, j, by rw [he]; rfl, hj⟩

private theorem full_double {n : ℕ} (hn : 4 ≤ n) (v : W n) (hf : Full v) (hl : v.length = n) :
    Doubled (wordValue v) := by
  have hd : ¬v.Nodup := by
    intro hd
    have he := List.toFinset_card_of_nodup hd
    have hle := Finset.card_le_univ v.toFinset
    rw [he, hl, Fintype.card_fin] at hle
    omega
  obtain ⟨u, w, i, rfl, hi⟩ := duplicate_split v hd
  refine doubled_of_conj (turnWord u (i :: w)) (markedDouble i (w ++ u) ?_ ?_)
  · intro j
    specialize hf j
    simp only [List.mem_cons, List.mem_append] at hf ⊢
    rcases hf with hu | rfl | hw
    · exact Or.inr hu
    · exact Or.inl hi
    · exact Or.inl hw
  · simp only [List.length_append, List.length_cons] at hl ⊢
    omega

/-- The generator at the mirror position. -/
abbrev mirror {n : ℕ} (k : Fin (n - 1)) : Fin (n - 1) := k.rev

/-- For each generator, the half twist intertwines it with its reflected generator. -/
theorem delta_atom {n : ℕ} (i : Fin (n - 1)) :
    delta n * atom i = atom (mirror i) * delta n := by
  have hr := halfTwist_reverse n (n - 1) i.val i.isLt le_rfl
  rw [show n - 1 - 1 - i.val = (mirror i).val by rw [mirror, Fin.val_rev]; omega,
    standardGenerator_of i, standardGenerator_of (mirror i)] at hr
  exact hr

private theorem mirror_word {n : ℕ} (v : W n) :
    IsConj (wordValue v) (wordValue (v.map mirror)) := by
  apply isConj_iff.mpr
  refine ⟨delta n, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  induction v with
  | nil => rw [List.map_nil, wordValue_nil, mul_one, one_mul]
  | cons i v ih =>
    have he := delta_atom i
    rw [List.map_cons, wordValue_cons, wordValue_cons, ← mul_assoc, he, mul_assoc, ih,
      mul_assoc]

/-- The braid `σ_{n-2} ^ 2 * (σ_0 ⋯ σ_{n-3})`. -/
def eps (n : ℕ) := standardGenerator n (n - 2) ^ 2 * ascending n (n - 2)

private theorem highSquare {n : ℕ} (k : Fin (n - 1)) (u : W n)
    (hk : k.val = n - 2) (hf : Full (k :: u)) (hl : (k :: u).length = n - 1) :
    IsConj (wordValue (k :: k :: u)) (eps n) := by
  have hd := List.nodup_cons.mp (nodup_full _ hf hl)
  have hs : Spectrum (n - 2) u := by
    refine ⟨hd.2, fun i => ?_⟩
    specialize hf i
    rw [List.mem_cons] at hf
    constructor
    · intro hi
      have hne : i ≠ k := fun e => hd.1 (e ▸ hi)
      omega
    · intro hi
      exact hf.resolve_left (by omega)
  obtain ⟨c, hc, hc'⟩ := coxeterWord (by omega) u hs
  apply isConj_iff.mpr
  refine ⟨c, ?_⟩
  have ht : standardGenerator n (n - 2) = atom k := by rw [← hk, standardGenerator_of k]
  change c * (atom k * (atom k * wordValue u)) * c⁻¹ = _
  rw [eps, ht, ← mul_assoc (atom k), ← pow_two, ← mul_assoc c,
    ((hc' k hk.ge).pow_right 2).eq, ← hc]
  simp only [mul_assoc]

section Crossings

local notation "hop" k:arg i:arg => Equiv.swap k (k + 1) i

/-- One at the given pair of positions, zero elsewhere. -/
def tick (a b i j : ℕ) := if i = a ∧ j = b then 1 else 0
/-- The positions of two strands, with a count of their crossings. -/
abbrev TraceState := ℕ × ℕ × ℕ
/-- One generator moves two strands and counts one if they are at `k` and `k + 1`, in this order. -/
def step (k : ℕ) : Function.End TraceState := fun s =>
  (hop k s.1, hop k s.2.1, s.2.2 + tick k (k + 1) s.1 s.2.1)

private theorem step_adj (k : ℕ) :
    step k * step (k + 1) * step k = step (k + 1) * step k * step (k + 1) := by
  have he (i : ℕ) : hop k (hop (k + 1) (hop k i)) = hop (k + 1) (hop k (hop (k + 1) i)) := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  have h₀ : hop k (k + 1) = k := by simp
  have h₁ : hop (k + 1) k = k := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have h₂ : hop (k + 1) (k + 1) = k + 1 + 1 := by simp
  have h₃ : hop k (k + 1 + 1) = k + 1 + 1 := by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have h₄ : hop k k = k + 1 := by simp
  have h₅ : hop (k + 1) (k + 1 + 1) = k + 1 := by simp
  funext ⟨i, j, c⟩
  change step k (step (k + 1) (step k (i, j, c))) = step (k + 1) (step k (step (k + 1) (i, j, c)))
  simp only [step, he, Prod.mk.injEq, true_and, tick, Equiv.swap_apply_eq_iff,
    h₀, h₁, h₂, h₃, h₄, h₅]
  omega

private theorem step_far (k l : ℕ) (h : k + 1 < l) : step k * step l = step l * step k := by
  have he (i : ℕ) : hop k (hop l i) = hop l (hop k i) := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  have h₀ : hop k l = l := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have h₁ : hop k (l + 1) = l + 1 := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have h₂ : hop l k = k := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have h₃ : hop l (k + 1) = k + 1 := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  funext ⟨i, j, c⟩
  change step k (step l (i, j, c)) = step l (step k (i, j, c))
  simp only [step, he, Prod.mk.injEq, true_and, tick, Equiv.swap_apply_eq_iff, h₀, h₁, h₂, h₃]
  omega

/-- A word moves two strands and counts how often the first passes the second from the left. -/
def track {n : ℕ} (v : W n) : Function.End TraceState :=
  (v.map fun i => step i.val).prod

/-- Crossing counts depend only on the braid. -/
theorem track_congr {n : ℕ} {v w : W n} (he : wordValue v = wordValue w) :
    track v = track w := by
  apply word_rel _ _ he _ (fun i => step i.val)
  · intro i j hij; rw [← hij]; exact step_adj _
  · intro i j hij; exact step_far _ _ hij

/-- Crossing counts of concatenated words are composed. -/
theorem track_mul {n : ℕ} (v w : W n) : track (v ++ w) = track v * track w := by
  simp only [track, List.map_append, List.prod_append]

private theorem track_pow {n : ℕ} (v : W n) (k : ℕ) : track (reps v k) = track v ^ k := by
  induction k with
  | zero => simp [reps, track]
  | succ k ih => change track (v ++ reps v k) = _; rw [track_mul, ih, pow_succ']

private def roll (m i : ℕ) := if i = 0 then m else if i ≤ m then i - 1 else i
/-- The reversal of the first positions. -/
def flipN (m i : ℕ) := if i ≤ m then m - i else i

private theorem track_desc (n m : ℕ) (hm : m ≤ n - 1) :
    ∃ v : W n, wordValue v = descending n m ∧ ∀ i j c : ℕ,
      track v (i, j, c) = (roll m i, roll m j, c + if i = 0 ∧ 0 < j ∧ j ≤ m then 1 else 0) := by
  induction m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    intro i j c
    change (i, j, c) = _
    simp [roll]; split_ifs <;> omega
  | succ m ih =>
    obtain ⟨v, hv, ht⟩ := ih (by omega)
    let a : Fin (n - 1) := ⟨m, hm⟩
    have hh (i : ℕ) : hop m (roll m i) = roll (m + 1) i := by
      simp only [roll, Equiv.swap_apply_def]
      split_ifs <;> omega
    refine ⟨a :: v, by rw [wordValue_cons, hv, descending, standardGenerator_of a], ?_⟩
    intro i j c
    change step m (track v (i, j, c)) = _
    rw [ht]
    simp only [step, hh, Prod.mk.injEq, true_and, tick]
    unfold roll
    split_ifs <;> omega

/-- For `m ≤ n - 1` a word for `halfTwist n m` reverses positions `0` through `m` and increments
the count exactly for pairs `i < j ≤ m`. -/
theorem track_half (n m : ℕ) (hm : m ≤ n - 1) :
    ∃ v : W n, wordValue v = halfTwist n m ∧ ∀ i j c : ℕ,
      track v (i, j, c) = (flipN m i, flipN m j, c + if i < j ∧ j ≤ m then 1 else 0) := by
  induction m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    intro i j c
    change (i, j, c) = _
    simp [flipN]; omega
  | succ m ih =>
    obtain ⟨v, hv, ht⟩ := ih (by omega)
    obtain ⟨w, hw, hs⟩ := track_desc n (m + 1) hm
    have hh (i : ℕ) : flipN m (roll (m + 1) i) = flipN (m + 1) i := by
      unfold flipN roll
      split_ifs <;> omega
    refine ⟨v ++ w, by rw [wordValue_append, hv, hw, halfTwist], ?_⟩
    intro i j c
    rw [track_mul]
    change track v (track w (i, j, c)) = _
    rw [hs, ht, hh, hh]
    simp only [Prod.mk.injEq, true_and]
    unfold roll
    split_ifs <;> omega

private theorem track_twist {n k : ℕ} (v : W n) (hv : wordValue v ^ k = centralTwist n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) (c : ℕ) :
    (track v ^ k) (i, j, c) = (i, j, c + 1) := by
  obtain ⟨w, hw, ht⟩ := track_half n (n - 1) le_rfl
  have he : wordValue (reps v k) = wordValue (w ++ w) := by
    rw [reps_value, hv, wordValue_append, hw, centralTwist, pow_two]
  rw [← track_pow, track_congr he, track_mul]
  change track w (track w (i, j, c)) = _
  rw [ht, ht]
  simp only [Prod.mk.injEq, flipN]
  split_ifs <;> omega

/-- The transposition, as an endomorphism of the natural numbers. -/
def hopE (k : ℕ) : Function.End ℕ := fun i => hop k i

/-- The permutation of positions given by a word. -/
def route {n : ℕ} (v : W n) : Function.End ℕ :=
  (v.map fun i => hopE i.val).prod

private theorem route_info {n : ℕ} (v : W n) (i : ℕ) :
    (i < n → route v i < n) ∧ (∀ k : Fin (n - 1), k ∉ v → (route v i ≤ k.val ↔ i ≤ k.val)) := by
  induction v with
  | nil => exact ⟨fun h => h, fun _ _ => Iff.rfl⟩
  | cons j v ih =>
    have hj := j.isLt
    constructor
    · intro hi
      change hop j.val (route v i) < n
      have hh := ih.1 hi
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    · intro k hk
      simp only [List.mem_cons, not_or] at hk
      change hop j.val (route v i) ≤ k.val ↔ _
      rw [← ih.2 k hk.2]
      have hne : k.val ≠ j.val := fun e => hk.1 (Fin.ext e)
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega

/-- For fixed `v, i, j`, tracking sends the positions to `route v i, route v j` and adds a fixed
natural number `b` to the crossing count, independently of the initial count. -/
theorem track_route {n : ℕ} (v : W n) (i j : ℕ) :
    ∃ b : ℕ, ∀ c : ℕ, track v (i, j, c) = (route v i, route v j, c + b) := by
  induction v with
  | nil => exact ⟨0, fun _ => rfl⟩
  | cons k v ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + tick k.val (k.val + 1) (route v i) (route v j), ?_⟩
    intro c
    change step k.val (track v (i, j, c)) = _
    rw [hb, ← Nat.add_assoc]
    rfl

/-- The permutation of a repeated word is a power. -/
theorem route_pow {n : ℕ} (v : W n) (d : ℕ) : route (reps v d) = route v ^ d := by
  induction d with
  | zero => simp [route, reps]
  | succ d ih =>
    change route (v ++ reps v d) = _
    rw [pow_succ', ← ih]
    simp only [route, List.map_append, List.prod_append]

private theorem track_times (A : Function.End TraceState) (i j r : ℕ)
    (ha : ∀ c : ℕ, A (i, j, c) = (i, j, c + r)) (d : ℕ) : (A ^ d) (i, j, 0) = (i, j, d * r) := by
  induction d with
  | zero => rw [pow_zero, zero_mul]; rfl
  | succ d ih =>
    rw [pow_succ']
    change A ((A ^ d) (i, j, 0)) = _
    rw [ih, ha, Nat.succ_mul]

/-- If the `d`-th power of the permutation of a positive `k`-th root of the full twist fixes two
distinct strands, `k ∣ d`. -/
theorem pair_period {n k : ℕ} (v : W n) (hv : wordValue v ^ k = centralTwist n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) (d : ℕ)
    (hdi : (route v ^ d) i = i) (hdj : (route v ^ d) j = j) : k ∣ d := by
  obtain ⟨b, hb⟩ := track_route (reps v d) i j
  simp only [track_pow, route_pow, hdi, hdj] at hb
  have he := track_times _ i j b hb k
  rw [← pow_mul, Nat.mul_comm, pow_mul, track_times _ i j 1 (track_twist v hv i j hi hj hij),
    mul_one] at he
  exact ⟨b, congrArg (fun t : TraceState => t.2.2) he⟩

private theorem route_limit {n k : ℕ} (v : W n) (hv : wordValue v ^ k = centralTwist n)
    (i : ℕ) (hi : i < n) (hne : route v i ≠ i) (t : ℕ)
    (hbound : ∀ m, (route v ^ m) i < t) : k ≤ t := by
  let f : Fin k → Fin t := fun m => ⟨(route v ^ m.val) i, hbound _⟩
  have hneq (a b : Fin k) (hab : a < b) (he : f a = f b) : False := by
    have h₀ : (route v ^ a.val) i = (route v ^ b.val) i := congrArg Fin.val he
    have hk : (route v ^ k) i = i := by
      obtain ⟨u, hu⟩ := track_route (reps v k) i (route v i)
      have hh := hu 0
      rw [track_pow, route_pow, track_twist v hv _ _ hi ((route_info v i).1 hi) hne.symm] at hh
      exact (congrArg Prod.fst hh).symm
    have hdi : (route v ^ (b.val - a.val)) i = i := by
      have hc := congrArg (route v ^ (k - a.val)) h₀
      change (route v ^ (k - a.val) * route v ^ a.val) i =
        (route v ^ (k - a.val) * route v ^ b.val) i at hc
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel a.isLt.le,
        show k - a.val + b.val = (b.val - a.val) + k by omega, pow_add _ (b.val - a.val), hk] at hc
      change i = (route v ^ (b.val - a.val)) ((route v ^ k) i) at hc
      rwa [hk, eq_comm] at hc
    have hdj : (route v ^ (b.val - a.val)) (route v i) = route v i := by
      change (route v ^ (b.val - a.val) * route v) i = _
      rw [pow_mul_comm']
      change route v ((route v ^ (b.val - a.val)) i) = _
      rw [hdi]
    have hh := Nat.le_of_dvd (by omega : 0 < b.val - a.val)
      (pair_period v hv i _ hi ((route_info v i).1 hi) hne.symm _ hdi hdj)
    omega
  have hf : Function.Injective f := by
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact (hneq a b h he).elim
    · exact h
    · exact (hneq b a h he.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

private theorem no_inside {n d : ℕ} (hn : 4 ≤ n) (hd : d = n - 1) (k : Fin (n - 1)) (u : W n)
    (hk : k ∉ u) (h : wordValue (k :: k :: u) ^ d = centralTwist n) :
    k.val = 0 ∨ k.val = n - 2 := by
  by_contra! hb
  let v := k :: k :: u
  have fixed (i : ℕ) (hi : i ≤ k.val) : route v i = i := by
    by_contra he
    have he' (m : ℕ) : (route v ^ m) i ≤ k.val := by
      induction m with
      | zero => rw [pow_zero]; exact hi
      | succ m ih =>
        rw [pow_succ']
        change hop k.val (hop k.val (route u ((route v ^ m) i))) ≤ k.val
        rw [Equiv.swap_apply_self, (route_info u _).2 k hk]
        exact ih
    have hh := route_limit v h i (by omega) he (k.val + 1) (fun m => Nat.lt_succ_of_le (he' m))
    omega
  have hdv := pair_period v h 0 1 (by omega) (by omega) (by decide) 1
    (by rw [pow_one]; exact fixed _ (by omega)) (by rw [pow_one]; exact fixed _ (by omega))
  have := Nat.le_of_dvd (by decide : 0 < 1) hdv
  omega

/-- For `4 ≤ n`, a full word whose `(n - 1)`-th power is the full twist is conjugate to `eps n`. -/
theorem regular_next {n k : ℕ} (hn : 4 ≤ n) (hk : k = n - 1)
    (v : W n) (hv : Full v) (h : wordValue v ^ k = centralTwist n) :
    IsConj (wordValue v) (eps n) := by
  have hl : v.length = n := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k)
    rw [twist_length (by omega) v h, hk, Nat.mul_comm]
  obtain ⟨i, u, hf, hl', he⟩ := full_double hn v hv hl
  have hz : wordValue (i :: i :: u) ^ k = centralTwist n := by
    obtain ⟨c, hc⟩ := isConj_iff.mp he
    rw [← hc, conj_pow, h, (centralTwist_commutes n c).symm.eq, mul_inv_cancel_right]
  rcases no_inside hn hk i u (List.nodup_cons.mp (nodup_full _ hf hl')).1 hz with hi | hi
  · apply (he.trans (mirror_word _)).trans
    apply highSquare (mirror i) (u.map mirror)
    · rw [mirror, Fin.val_rev, hi]; omega
    · intro a
      change a ∈ (i :: u).map mirror
      exact List.mem_map.mpr ⟨mirror a, hf _, Fin.rev_rev a⟩
    · simpa only [List.length_cons, List.length_map] using hl'
  · exact he.trans (highSquare i u hi hf hl')

private theorem route_return {n k : ℕ} (hn : 2 ≤ n) (v : W n)
    (h : wordValue v ^ k = centralTwist n) (i : ℕ) (hi : i < n) : (route v ^ k) i = i := by
  let j := if i = 0 then 1 else 0
  have hj : j < n := by unfold j; split_ifs <;> omega
  have hij : i ≠ j := by unfold j; split_ifs <;> omega
  obtain ⟨u, hu⟩ := track_route (reps v k) i j
  have hh := hu 0
  rw [track_pow, route_pow, track_twist v h _ _ hi hj hij] at hh
  exact (congrArg Prod.fst hh).symm

private theorem orbit_card_dvd {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (v : W n)
    (h : wordValue v ^ k = centralTwist n) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n)
    (hfix : ∀ i ∈ s, route v i ≠ i) (hstable : ∀ i ∈ s, route v i ∈ s) : k ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h₀ | ⟨i, hi⟩
    · simp [h₀]
    let O := (Finset.range k).image fun m => (route v ^ m) i
    have inside (m : ℕ) : (route v ^ m) i ∈ s := by
      induction m with
      | zero => rw [pow_zero]; exact hi
      | succ m ih' => rw [pow_succ']; exact hstable _ ih'
    have sub : O ⊆ s := by
      intro j hj
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
      exact inside m
    have hloop := route_return hn v h i (hs _ hi)
    have hsize : O.card = k := by
      rw [show O = _ from rfl, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb he
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have aux (a b : ℕ) (ha : a < k) (hb : b < k)
          (he : (route v ^ a) i = (route v ^ b) i) : b ≤ a := by
        by_contra! hlt
        have hc := congrArg (route v ^ (k - a)) he
        change (route v ^ (k - a) * route v ^ a) i = (route v ^ (k - a) * route v ^ b) i at hc
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha.le,
          show k - a + b = (b - a) + k by omega, pow_add _ (b - a), hloop] at hc
        change i = (route v ^ (b - a)) ((route v ^ k) i) at hc
        rw [hloop] at hc
        have h₂ : (route v ^ (b - a)) (route v i) = route v i := by
          change (route v ^ (b - a) * route v) i = _
          rw [pow_mul_comm']
          change route v ((route v ^ (b - a)) i) = _
          rw [← hc]
        have ht := Nat.le_of_dvd (by omega : 0 < b - a) (pair_period v h i _ (hs i hi)
          (hs _ (hstable i hi)) (hfix _ hi).symm (b - a) hc.symm h₂)
        omega
      exact le_antisymm (aux b a hb ha he.symm) (aux a b ha hb he)
    have oi : i ∈ O := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by rw [pow_zero]; rfl⟩
    have strict : s \ O ⊂ s := ⟨Finset.sdiff_subset,
      fun e => (Finset.mem_sdiff.mp (e hi)).2 oi⟩
    have rest : k ∣ (s \ O).card := by
      apply ih _ strict (fun j hj => hs _ (Finset.mem_sdiff.mp hj).1)
        (fun j hj => hfix _ (Finset.mem_sdiff.mp hj).1)
      intro j hj
      obtain ⟨hjs, hjo⟩ := Finset.mem_sdiff.mp hj
      apply Finset.mem_sdiff.mpr
      refine ⟨hstable _ hjs, fun hh => hjo ?_⟩
      obtain ⟨m, hm, hme⟩ := Finset.mem_image.mp hh
      have hret := route_return hn v h j (hs _ hjs)
      rw [Finset.mem_range] at hm
      by_cases h₀ : m = 0
      · subst m
        refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hji : i = route v j := by rw [pow_zero] at hme; exact hme
        rw [hji]
        change (route v ^ (k - 1) * route v) j = _
        rw [← pow_succ, Nat.sub_add_cancel hk, hret]
      · refine Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hh' := congrArg (route v ^ (k - 1)) hme
        change (route v ^ (k - 1) * route v ^ m) i = (route v ^ (k - 1) * route v) j at hh'
        rw [← pow_succ, Nat.sub_add_cancel hk, hret, ← pow_add,
          show k - 1 + m = (m - 1) + k by omega, pow_add _ (m - 1)] at hh'
        change (route v ^ (m - 1)) ((route v ^ k) i) = j at hh'
        rwa [hloop] at hh'
    rw [Finset.card_sdiff_of_subset sub, hsize] at rest
    have hh := Finset.card_le_card sub
    rw [hsize] at hh
    simpa [Nat.sub_add_cancel hh] using Nat.dvd_add rest (dvd_refl k)

/-- For `2 ≤ n`, `1 < k`: a positive `k`-th root of the full twist gives `k ∣ n - 1` or `k ∣ n`. -/
theorem periodic_order {n k : ℕ} (hn : 2 ≤ n) (hk : 1 < k) (v : W n)
    (h : wordValue v ^ k = centralTwist n) : k ∣ n - 1 ∨ k ∣ n := by
  by_cases hf : ∃ i < n, route v i = i
  · obtain ⟨i, hi, hfi⟩ := hf
    have unique (j : ℕ) (hj : j < n) (hne : j ≠ i) : route v j ≠ j := by
      intro hh
      have hd := pair_period v h j i hj hi hne 1 (by rw [pow_one, hh]) (by rw [pow_one, hfi])
      exact hk.not_ge (Nat.le_of_dvd (by decide : 0 < 1) hd)
    have hd : k ∣ ((Finset.range n).erase i).card := by
      apply orbit_card_dvd hn (by omega) v h
      · intro j hj
        exact Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      · intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        exact unique _ (Finset.mem_range.mp hj) hne
      · intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ((route_info v j).1 hj')⟩
        intro hx
        apply hne
        have hh (m : ℕ) : (route v ^ m) i = i := by
          induction m with
          | zero => rw [pow_zero]; rfl
          | succ m ih =>
            rw [pow_succ']
            change route v ((route v ^ m) i) = i
            rw [ih, hfi]
        rw [← route_return hn v h j hj', ← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
        change (route v ^ (k - 1)) (route v j) = _
        rw [hx, hh]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range] at hd
    exact Or.inl hd
  · right
    push Not at hf
    rw [← Finset.card_range n]
    apply orbit_card_dvd hn (by omega) v h
    · exact fun i hi => Finset.mem_range.mp hi
    · exact fun i hi => hf i (Finset.mem_range.mp hi)
    · exact fun i hi => Finset.mem_range.mpr ((route_info v i).1 (Finset.mem_range.mp hi))

/-- A positive root of the full twist uses every generator. -/
theorem periodic_full {n k : ℕ} (v : W n) (h : wordValue v ^ k = centralTwist n) :
    Full v := by
  intro j
  by_contra hj
  obtain ⟨u, hu⟩ := centralTwist_inv_generator_positive n j
  have he : wordValue (reps v k) = wordValue (u ++ [j]) := by
    rw [reps_value, h, wordValue_append, hu, wordValue_cons, wordValue_nil,
      mul_one, inv_mul_cancel_right]
  have hcut : cut j (reps v k) = cut j (u ++ [j]) :=
    word_rel _ _ he _ (cutAtom j) (cut_adj j) (cut_far j)
  obtain ⟨a, ha, _⟩ := cut_paste j v hj
  rw [cut_pow, ha, ← WithZero.coe_pow, cut_zero j _ (by simp)] at hcut
  exact WithZero.coe_ne_zero hcut

end Crossings

end

end MathlibExt.GroupTheory.BraidRoots.Internal.Periodic
