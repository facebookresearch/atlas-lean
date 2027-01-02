/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Compute
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Interface
import Mathlib.Tactic.Positivity

/-!
# The fifteen theorem: tools for the eight hard quaternary escalators

This file states `HardFacts`, the two classical genus theorems that the proof of universality of
the eight hard four-dimensional escalators relies on beyond `TernaryFacts`, and develops the
elementary tools used for those escalators:

* `QuaternaryHard.reps_formF`: the form `x² + 2 y² + 2 y z + 4 z²` represents every positive
  integer that is not of the form `7 ^ (2 a + 1) (7 b + 3, 5, 6)` and is not congruent to `7` or
  `10` modulo `12` (Kaplansky's argument, as in Slattery's exposition, Lemmas 31–33);
* `QuaternaryHard.reps_of_sevenCoset`: if a quaternary lattice contains `x² + 2 y² + 2 y z + 4 z²`
  orthogonally to a vector of norm `7 c` with index `7`, then it represents `n` as soon as the
  ternary form represents `7 (7 n - c s²)` for some integer `s`;
* `QuaternaryHard.reps_of_table`: a `Bool` checker for finite tables of representations.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
* I. Kaplansky, *The first nontrivial genus of positive definite ternary forms*, Math. Comp. 64
  (1995), 341–345.
* T. Slattery, *The representation of integers by quadratic forms and the Conway–Schneeberger
  fifteen theorem*, 2020, §3.4.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- The classical genus theorems used for the eight hard four-dimensional escalators, beyond
the regular ternary forms of `TernaryFacts`. A positive integer is *eligible* when it is not of
the form `7 ^ (2 a + 1) (7 b + 3, 5, 6)`, that is, `¬ InExc 7 2 [21, 35, 42] n`. These theorems
are proved in `OddTernary.TwoClassGenus` (`genus_7`, `genus_14`). -/
structure HardFacts : Prop where
  /-- Every eligible positive integer is represented by `x² + 2 y² + 2 y z + 4 z²` or by
  `x² + y² + 7 z²`, the two classes of their genus. -/
  genus_7 : ∀ n : ℕ, 0 < n → ¬ InExc 7 2 [21, 35, 42] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 1], [0, 1, 4]]) n ∨
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 7]]) n
  /-- Every eligible positive integer is represented by `x² + y² + 14 z²` or by
  `x² + 2 y² + 7 z²`, the two classes of their genus. -/
  genus_14 : ∀ n : ℕ, 0 < n → ¬ InExc 7 2 [21, 35, 42] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 14]]) n ∨
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 7]]) n

namespace QuaternaryHard

/-! ### Evaluating the forms -/

/-- The Gram matrix of `x² + 2 y² + 2 y z + 4 z²`. -/
def formF : List (List ℤ) := [[1, 0, 0], [0, 2, 1], [0, 1, 4]]

lemma evalQ_formF (a b c : ℤ) :
    evalQ (ofList 3 formF) ![a, b, c] = a ^ 2 + 2 * b ^ 2 + 2 * b * c + 4 * c ^ 2 := by
  simp [evalQ, ofList, formF, Fin.sum_univ_three]
  ring

/-! ### Tables of representations -/

/-- `checkTable L start t` checks that the `i`-th vector of `t` has value `start + i` under the
quaternary form with Gram matrix `L`. -/
def checkTable (L : List (List ℤ)) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | n, v :: t => (qfList 4 L v == (n : ℤ)) && checkTable L (n + 1) t

lemma reps_of_checkTable (L : List (List ℤ)) :
    ∀ (start : ℕ) (t : List (List ℤ)), checkTable L start t = true →
      ∀ n : ℕ, start ≤ n → n < start + t.length → Represents (ofList 4 L) n
  | _, [], _, n, h1, h2 => by simp at h2; omega
  | start, v :: t, h, n, h1, h2 => by
    simp only [checkTable, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨_, (evalQ_ofList_getD 4 L v).trans h.1⟩
    · exact reps_of_checkTable L (start + 1) t h.2 n hlt (by simp at h2; omega)

/-- A table check gives every value from `1` up to the length of the table. -/
lemma reps_of_table {L : List (List ℤ)} {t : List (List ℤ)} (h : checkTable L 1 t = true)
    {n : ℕ} (hn : 0 < n) (hlt : n ≤ t.length) : Represents (ofList 4 L) n :=
  reps_of_checkTable L 1 t h n hn (by omega)

/-! ### Exceptional sets -/

/-- Eligibility (no `7 ^ (2 a + 1) (7 b + 3, 5, 6)`) passes from `n` to `2 n`. -/
lemma not_inExc_seven_two_mul {n : ℕ} (h : ¬ InExc 7 2 [21, 35, 42] n) :
    ¬ InExc 7 2 [21, 35, 42] (2 * n) := by
  rintro ⟨a, c, hn, hc, hcb⟩
  have hdvd : 7 ^ (2 * a) ∣ n := by
    have h2 : 7 ^ (2 * a) ∣ 2 * n := ⟨c, hn⟩
    exact (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 7 2)).dvd_of_dvd_mul_left h2
  obtain ⟨c', rfl⟩ := hdvd
  have hpos : 0 < 7 ^ (2 * a) := by positivity
  have hc' : c = 2 * c' := by
    have : 7 ^ (2 * a) * (2 * c') = 7 ^ (2 * a) * c := by rw [← hn]; ring
    exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
  subst hc'
  refine h ⟨a, c', rfl, fun h49 => hc (Dvd.dvd.mul_left h49 2), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb ⊢
  omega

/-- An integer version of eligibility: a positive integer `N` with `49 ∤ N` and
`N % 49 ∉ {21, 35, 42}`. -/
lemma not_inExc_seven_of_int {N : ℤ} (h0 : 0 ≤ N) (h49 : N % 49 ≠ 0) (h21 : N % 49 ≠ 21)
    (h35 : N % 49 ≠ 35) (h42 : N % 49 ≠ 42) : ¬ InExc 7 2 [21, 35, 42] N.toNat := by
  refine not_inExc_of_mod ?_ ?_
  · intro h
    obtain ⟨q, hq⟩ := h
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-! ### Squares modulo small numbers -/

lemma sq_emod_four_of_even {a : ℤ} (h : a % 2 = 0) : a ^ 2 % 4 = 0 :=
  (Int.sq_emod_four a).trans h

lemma sq_emod_four_of_odd {a : ℤ} (h : a % 2 = 1) : a ^ 2 % 4 = 1 :=
  (Int.sq_emod_four a).trans h

lemma sq_emod_eight_of_odd {a : ℤ} (h : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr h)
  omega

lemma sq_emod_three_of_dvd {a : ℤ} (h : a % 3 = 0) : a ^ 2 % 3 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k := ⟨a / 3, by omega⟩
  ring_nf; omega

lemma sq_emod_three_of_not_dvd {a : ℤ} (h : a % 3 ≠ 0) : a ^ 2 % 3 = 1 := by
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
    ring_nf; omega
  · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
    ring_nf; omega

/-! ### The genus of `x² + 2 y² + 2 y z + 4 z²` -/

/-- `x² + y² + 7 z²` transfers to `f = x² + 2 y² + 2 y z + 4 z²` on numbers `≡ 0, 1 (mod 4)`,
using `g (u, w - 2 v, w) = f (u, 2 w - v, v)` (Slattery, Lemma 33). -/
lemma reps_formF_of_g7 {n : ℤ} (hn : n % 4 = 0 ∨ n % 4 = 1) {a b c : ℤ}
    (h : a ^ 2 + b ^ 2 + 7 * c ^ 2 = n) : Represents (ofList 3 formF) n := by
  rw [reps_three_iff]
  have key : ∀ u y : ℤ, (y - c) % 2 = 0 → u ^ 2 + y ^ 2 + 7 * c ^ 2 = n →
      ∃ a b c : ℤ, evalQ (ofList 3 formF) ![a, b, c] = n := by
    intro u y hy he
    obtain ⟨v, hv⟩ : ∃ v, y = c - 2 * v := ⟨(c - y) / 2, by omega⟩
    refine ⟨u, 2 * c - v, v, ?_⟩
    rw [evalQ_formF, ← he, hv]
    ring
  rcases Int.emod_two_eq_zero_or_one (b - c) with hb | hb
  · exact key a b hb h
  rcases Int.emod_two_eq_zero_or_one (a - c) with ha | ha
  · exact key b a ha (by rw [← h]; ring)
  exfalso
  rcases Int.emod_two_eq_zero_or_one c with hc | hc
  · have h1 := sq_emod_four_of_odd (a := a) (by omega)
    have h2 := sq_emod_four_of_odd (a := b) (by omega)
    have h3 := sq_emod_four_of_even hc
    omega
  · have h1 := sq_emod_four_of_even (a := a) (by omega)
    have h2 := sq_emod_four_of_even (a := b) (by omega)
    have h3 := sq_emod_four_of_odd hc
    omega

/-- `f` represents `n` when `x² + 2 y² + 7 z²` represents `2 n` (Slattery, Lemma 31). -/
lemma reps_formF_of_k14 {n a b c : ℤ} (h : a ^ 2 + 2 * b ^ 2 + 7 * c ^ 2 = 2 * n) :
    Represents (ofList 3 formF) n := by
  have hac : (a - c) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · omega
    · have := sq_emod_four_of_even ha; have := sq_emod_four_of_odd hc; omega
    · have := sq_emod_four_of_odd ha; have := sq_emod_four_of_even hc; omega
    · omega
  obtain ⟨t, ht⟩ : ∃ t, a = 2 * t + c := ⟨(a - c) / 2, by omega⟩
  refine reps_three_iff.mpr ⟨b, t, c, ?_⟩
  rw [evalQ_formF]
  have : 2 * (b ^ 2 + 2 * t ^ 2 + 2 * t * c + 4 * c ^ 2) = 2 * n := by
    rw [← h, ht]; ring
  omega

/-- `x² + y² + 14 z²` transfers to `x² + 2 y² + 7 z²` on numbers `≢ 2 (mod 3)`, using
`x² + y² + 14 z² = x² + 2 ((y + 7 z) / 3)² + 7 ((y - 2 z) / 3)²` (Slattery, Lemma 32). -/
lemma exists_k14_of_h14 {N x y z : ℤ} (hN : N % 3 ≠ 2) (h : x ^ 2 + y ^ 2 + 14 * z ^ 2 = N) :
    ∃ a b c : ℤ, a ^ 2 + 2 * b ^ 2 + 7 * c ^ 2 = N := by
  have key : ∀ u v w : ℤ, (v + w) % 3 = 0 → u ^ 2 + v ^ 2 + 14 * w ^ 2 = N →
      ∃ a b c : ℤ, a ^ 2 + 2 * b ^ 2 + 7 * c ^ 2 = N := by
    intro u v w hvw he
    obtain ⟨B, hB⟩ : ∃ B, v + 7 * w = 3 * B := ⟨(v + 7 * w) / 3, by omega⟩
    obtain ⟨C, hC⟩ : ∃ C, v - 2 * w = 3 * C := ⟨(v - 2 * w) / 3, by omega⟩
    refine ⟨u, B, C, ?_⟩
    have : 9 * (2 * B ^ 2 + 7 * C ^ 2) = 9 * (v ^ 2 + 14 * w ^ 2) := by
      rw [show 9 * (2 * B ^ 2 + 7 * C ^ 2) = 2 * (3 * B) ^ 2 + 7 * (3 * C) ^ 2 by ring, ← hB, ← hC]
      ring
    omega
  by_cases h1 : (y + z) % 3 = 0
  · exact key x y z h1 h
  by_cases h2 : (y - z) % 3 = 0
  · exact key x y (-z) (by omega) (by rw [← h]; ring)
  by_cases h3 : (x + z) % 3 = 0
  · exact key y x z h3 (by rw [← h]; ring)
  by_cases h4 : (x - z) % 3 = 0
  · exact key y x (-z) (by omega) (by rw [← h]; ring)
  exfalso
  have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy3 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hz3 : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  by_cases hz : z % 3 = 0
  · have := sq_emod_three_of_not_dvd (a := x) (by omega)
    have := sq_emod_three_of_not_dvd (a := y) (by omega)
    have := sq_emod_three_of_dvd hz
    omega
  · have := sq_emod_three_of_dvd (a := x) (by rcases hx3 with h | h | h <;> omega)
    have := sq_emod_three_of_dvd (a := y) (by rcases hy3 with h | h | h <;> omega)
    have := sq_emod_three_of_not_dvd hz
    omega

/-- **Kaplansky.** Under `HardFacts`, `x² + 2 y² + 2 y z + 4 z²` represents every positive integer
that is not of the form `7 ^ (2 a + 1) (7 b + 3, 5, 6)` and is not congruent to `7` or `10`
modulo `12` (Slattery, Corollary 34). -/
theorem reps_formF (X : HardFacts) {N : ℤ} (h0 : 0 < N)
    (hel : ¬ InExc 7 2 [21, 35, 42] N.toNat) (h7 : N % 12 ≠ 7) (h10 : N % 12 ≠ 10) :
    Represents (ofList 3 formF) N := by
  have hN : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg h0.le
  have hpos : 0 < N.toNat := by omega
  by_cases h4 : N % 4 = 0 ∨ N % 4 = 1
  · rcases X.genus_7 N.toNat hpos hel with hf | hg
    · rw [hN] at hf; exact hf
    · rw [hN] at hg
      obtain ⟨a, b, c, habc⟩ := reps_three_iff.mp hg
      simp only [evalQ_diag3_vec, one_mul] at habc
      exact reps_formF_of_g7 h4 habc
  · have h3 : (2 * N) % 3 ≠ 2 := by
      have h12 : N % 12 < 12 := Int.emod_lt_of_pos N (by norm_num)
      have h12' : 0 ≤ N % 12 := Int.emod_nonneg N (by norm_num)
      obtain ⟨r, hr⟩ : ∃ r, N % 12 = r := ⟨_, rfl⟩
      rw [hr] at h12 h12' h7 h10
      interval_cases r <;> omega
    have hel2 := not_inExc_seven_two_mul hel
    rcases X.genus_14 (2 * N.toNat) (by omega) hel2 with hh | hk
    · obtain ⟨a, b, c, habc⟩ := reps_three_iff.mp hh
      simp only [evalQ_diag3_vec, one_mul] at habc
      push_cast at habc
      rw [hN] at habc
      obtain ⟨a', b', c', h'⟩ := exists_k14_of_h14 h3 habc
      exact reps_formF_of_k14 h'
    · obtain ⟨a, b, c, habc⟩ := reps_three_iff.mp hk
      simp only [evalQ_diag3_vec, one_mul] at habc
      push_cast at habc
      rw [hN] at habc
      exact reps_formF_of_k14 habc

/-- An integer form of `reps_formF` for multiples `7 N'` with `N' ≢ 0, 3, 5, 6 (mod 7)`. -/
theorem reps_formF_seven_mul (X : HardFacts) {N' : ℤ} (h0 : 0 < N')
    (h7 : N' % 7 = 1 ∨ N' % 7 = 2 ∨ N' % 7 = 4) (h1 : N' % 12 ≠ 1) (h10 : N' % 12 ≠ 10) :
    Represents (ofList 3 formF) (7 * N') :=
  reps_formF X (by omega) (not_inExc_seven_of_int (by omega) (by omega) (by omega) (by omega)
    (by omega)) (by omega) (by omega)

/-! ### The index-seven coset of `f ⊥ ⟨7 c⟩` -/

/-- If `f = x² + 2 y² + 2 y z + 4 z²` represents `7 N`, then
`N = 7 X² + 14 Y² + 14 Y Z + 4 Z²` for some `X`, `Y`, with `Z` unchanged. -/
lemma formF_descent {X Y Z N : ℤ} (h : X ^ 2 + 2 * Y ^ 2 + 2 * Y * Z + 4 * Z ^ 2 = 7 * N) :
    ∃ X' Y' : ℤ, N = 7 * X' ^ 2 + 14 * Y' ^ 2 + 14 * Y' * Z + 4 * Z ^ 2 := by
  have hm : ∀ x y z : ZMod 7, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 = 0 →
      x = 0 ∧ y - 3 * z = 0 := by decide
  have hc := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at hc
  rw [show (7 : ZMod 7) = 0 from rfl, zero_mul] at hc
  obtain ⟨hx, hy⟩ := hm _ _ _ hc
  obtain ⟨X', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd X 7).mp hx
  obtain ⟨Y', hY'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (Y - 3 * Z) 7).mp (by push_cast; exact hy)
  refine ⟨X', Y', ?_⟩
  push_cast at hY' h
  have hY : Y = 3 * Z + 7 * Y' := by linarith
  have : 7 * N = 7 * (7 * X' ^ 2 + 14 * Y' ^ 2 + 14 * Y' * Z + 4 * Z ^ 2) := by
    rw [← h, hY]; ring
  exact mul_left_cancel₀ (by norm_num) this

/-- **The index-seven coset.** Let `L` be a quaternary Gram matrix whose vectors
`(X, Y + 3 t + m s, -t, s)` have norm `X² + (14 Y² + 14 Y Z + 4 Z² + c s²) / 7` with
`Z = k s + 7 t` (an embedding of `f ⊥ ⟨7 c⟩` with index `7`, together with the coset vectors),
and suppose `4 Z² + c s² ≡ 0 (mod 7)` forces `Z ≡ ± k s`. Then `L` represents `n` whenever `f`
represents `7 (7 n - c s²)`. -/
theorem reps_of_sevenCoset {L : List (List ℤ)} (c k m : ℤ)
    (hvec : ∀ X Y t s : ℤ, 7 * evalQ (ofList 4 L) ![X, Y + 3 * t + m * s, -t, s] =
      7 * X ^ 2 + 14 * Y ^ 2 + 14 * Y * (k * s + 7 * t) + 4 * (k * s + 7 * t) ^ 2 + c * s ^ 2)
    (hck : ∀ z s : ZMod 7, 4 * z ^ 2 + (c : ZMod 7) * s ^ 2 = 0 →
      z = (k : ZMod 7) * s ∨ z = -((k : ZMod 7) * s))
    {n s : ℤ} (h : Represents (ofList 3 formF) (7 * (7 * n - c * s ^ 2))) :
    Represents (ofList 4 L) n := by
  obtain ⟨X, Y, Z, hXYZ⟩ := reps_three_iff.mp h
  rw [evalQ_formF] at hXYZ
  obtain ⟨X', Y', hN⟩ := formF_descent hXYZ
  have key : ∀ s' : ℤ, s' ^ 2 = s ^ 2 → (7 : ℤ) ∣ Z - k * s' → Represents (ofList 4 L) n := by
    rintro s' hs ⟨t, ht⟩
    refine ⟨![X', Y' + 3 * t + m * s', -t, s'], ?_⟩
    have h1 := hvec X' Y' t s'
    have hZ : k * s' + 7 * t = Z := by linarith
    rw [hZ, hs] at h1
    have : 7 * evalQ (ofList 4 L) ![X', Y' + 3 * t + m * s', -t, s'] = 7 * n := by
      rw [h1]; linarith
    exact mul_left_cancel₀ (by norm_num) this
  have e : 4 * Z ^ 2 + c * s ^ 2 = 7 * (n - X' ^ 2 - 2 * Y' ^ 2 - 2 * Y' * Z) := by linarith
  have hc := congrArg (Int.cast : ℤ → ZMod 7) e
  push_cast at hc
  rw [show (7 : ZMod 7) = 0 from rfl, zero_mul] at hc
  rcases hck _ _ hc with hz | hz
  · refine key s rfl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_)
    push_cast; rw [hz]; ring
  · refine key (-s) (by ring) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_)
    push_cast; rw [hz]; ring

end QuaternaryHard

end MathlibExt.NumberTheory.FifteenTheorem
