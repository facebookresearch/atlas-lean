/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for stationary divisor methods and breaking points

* Roundings: Webster's rounding (`δ = 1/2`) sends `3/4` to `{1}` and `1/2` to `{0, 1}`, and
  Jefferson's (`δ = 1`) sends `3/2` to `{1}`.
* Two states with populations `3` and `1` and two seats: the output of the `δ`-divisor method is
  `{(1, 1)}` for `δ ∈ (0, 1/2)` and `{(2, 0)}` for `δ ∈ (1/2, 1)`, Webster's method (`δ = 1/2`)
  outputs both, and the breaking points are `0`, `1/2` and `1`.
* Three states with population `1` and two seats: Adams's method (`δ = 0`) has no output.
* Seat lines and the threshold: a seat line evaluates to `(t + δ) / p_i`; with one seat the
  threshold is the least of the values `δ / p_i`, so it is `δ ↦ δ` for one state of population `1`,
  and `1/2` at `δ = 1` for two states of populations `1` and `2`.
* Meeting and vertices: the only seat line of one state of population `1` meets the threshold; with
  populations `1` and `2` and one seat, `δ = 0` is a vertex; with populations `1` and `1` and two
  seats, the threshold at `δ = 1` is `1`, counted with multiplicity, and `δ = 1` is no vertex,
  since the two lines taking that value coincide.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.StationaryDivisorMethods

open MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods

/-! ## Roundings -/

-- Membership in the `δ`-rounding of a positive number, from the theorem.
theorem mem_rounding_iff {δ r : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hr : 0 < r) (t : ℕ) :
    t ∈ rounding δ r ↔ (t : ℝ) - 1 + δ ≤ r ∧ r ≤ t + δ :=
  (((divisorMethod_eq_apportionmentSet (⟨fun _ : Unit => 1, 1, fun _ => le_rfl, le_rfl⟩ :
    Instance Unit) h0 h1).2.2.2.1 r hr).1 t).1

-- Webster's rounding sends `3/4` to `{1}`.
example : rounding (1 / 2) (3 / 4) = {1} := by
  ext t
  rw [mem_rounding_iff (by norm_num) (by norm_num) (by norm_num), Set.mem_singleton_iff]
  rcases t with _ | _ | t
  · norm_num
  · norm_num
  · constructor
    · intro h
      push_cast at h
      linarith [h.1, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · intro h
      simp at h

-- Webster's rounding sends `1/2` to `{0, 1}`: a tie.
example : rounding (1 / 2) (1 / 2) = {0, 1} := by
  ext t
  rw [mem_rounding_iff (by norm_num) (by norm_num) (by norm_num), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases t with _ | _ | t
  · norm_num
  · norm_num
  · constructor
    · intro h
      push_cast at h
      linarith [h.1, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · rintro (h | h) <;> simp at h

-- Jefferson's rounding sends `3/2` to `{1}`: it rounds down.
example : rounding 1 (3 / 2) = {1} := by
  ext t
  rw [mem_rounding_iff (by norm_num) (by norm_num) (by norm_num), Set.mem_singleton_iff]
  rcases t with _ | _ | t
  · norm_num
  · norm_num
  · constructor
    · intro h
      push_cast at h
      linarith [h.1, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · intro h
      simp at h

/-! ## Two states with populations `3` and `1`, and two seats -/

/-- Two states with populations `3` and `1`, and house size `2`. -/
def two : Instance (Fin 2) where
  p := ![3, 1]
  H := 2
  one_le_p i := by fin_cases i <;> simp
  one_le_H := by norm_num

-- Membership in the output for `two`, for `δ ∈ [0, 1]`.
theorem mem_two_iff {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x : Fin 2 → ℕ) :
    x ∈ divisorMethod two δ ↔ x 0 + x 1 = 2 ∧ ∃ μ : ℝ, 0 < μ ∧
      ((x 0 : ℝ) - 1 + δ ≤ μ * 3 ∧ μ * 3 ≤ x 0 + δ) ∧ ((x 1 : ℝ) - 1 + δ ≤ μ ∧ μ ≤ x 1 + δ) := by
  simp only [divisorMethod, Set.mem_ofPred_eq, Fin.sum_univ_two, Fin.forall_fin_two]
  refine and_congr (by simp [two]) (exists_congr fun μ => and_congr_right fun hμ => ?_)
  have h3 : (0 : ℝ) < μ * 3 := by positivity
  rw [mem_rounding_iff h0 h1 (by simpa [two] using h3), mem_rounding_iff h0 h1 (by simpa [two])]
  simp [two]

-- The vectors with two seats in all.
theorem eq_of_sum {x : Fin 2 → ℕ} (h : x 0 + x 1 = 2) :
    x = ![0, 2] ∨ x = ![1, 1] ∨ x = ![2, 0] := by
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  have : x 0 ≤ 2 := by omega
  interval_cases h0 : x 0
  · exact Or.inl (hx.trans (by rw [show x 1 = 2 by omega]))
  · exact Or.inr (Or.inl (hx.trans (by rw [show x 1 = 1 by omega])))
  · exact Or.inr (Or.inr (hx.trans (by rw [show x 1 = 0 by omega])))

-- Below `1/2`, the output is `{(1, 1)}`.
theorem divisorMethod_two_low {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 2)) :
    divisorMethod two δ = {![1, 1]} := by
  obtain ⟨h0, h1⟩ := hδ
  ext x
  rw [mem_two_iff h0.le (by linarith), Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, μ, hμ, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases eq_of_sum hs with rfl | rfl | rfl
    · simp at a2 b1
      linarith
    · rfl
    · simp at a1 b2
      linarith
  · rintro rfl
    refine ⟨rfl, δ, h0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

-- Above `1/2`, the output is `{(2, 0)}`.
theorem divisorMethod_two_high {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2) 1) :
    divisorMethod two δ = {![2, 0]} := by
  obtain ⟨h0, h1⟩ := hδ
  ext x
  rw [mem_two_iff (by linarith) h1.le, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, μ, hμ, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases eq_of_sum hs with rfl | rfl | rfl
    · simp at a2 b1
      linarith
    · simp at a2 b1
      linarith
    · rfl
  · rintro rfl
    refine ⟨rfl, δ, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

-- Webster's method outputs both vectors: `1/2` is a tie.
example : ![1, 1] ∈ divisorMethod two (1 / 2) ∧ ![2, 0] ∈ divisorMethod two (1 / 2) := by
  constructor <;> rw [mem_two_iff (by norm_num) (by norm_num)] <;>
    exact ⟨rfl, 1 / 2, by norm_num, by norm_num, by norm_num⟩

/-- The breaking points of `two`, as a sequence: `0`, `1/2`, `1`. -/
noncomputable def σ₂ (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 1 / 2 else 1

theorem isBreakingSeq_two : IsBreakingSeq two 2 σ₂ := by
  refine ⟨by simp [σ₂], by simp [σ₂], fun i hi => ?_⟩
  have s0 : σ₂ 0 = 0 := by simp [σ₂]
  have s1 : σ₂ (0 + 1) = 1 / 2 := by simp [σ₂]
  have s2 : σ₂ (1 + 1) = 1 := by simp [σ₂]
  interval_cases i
  · rw [s0, s1]
    refine ⟨by norm_num, ⟨⟨⟨by norm_num, by norm_num⟩, fun δ₁ h₁ δ₂ h₂ => ?_⟩, fun δ hδ => ?_⟩⟩
    · rw [divisorMethod_two_low h₁, divisorMethod_two_low h₂]
    · obtain ⟨⟨hδ0, hδ1⟩, hc⟩ := hδ
      by_contra hlt
      push Not at hlt
      have e := hc (1 / 4) ⟨by norm_num, by linarith⟩ ((1 / 2 + δ) / 2) ⟨by linarith, by linarith⟩
      rw [divisorMethod_two_low ⟨by norm_num, by norm_num⟩,
        divisorMethod_two_high ⟨by linarith, by linarith⟩, Set.singleton_eq_singleton_iff] at e
      have := congrFun e 0
      simp at this
  · rw [show σ₂ 1 = 1 / 2 from s1, s2]
    refine ⟨by norm_num, ⟨⟨⟨by norm_num, le_rfl⟩, fun δ₁ h₁ δ₂ h₂ => ?_⟩, fun δ hδ => hδ.1.2⟩⟩
    rw [divisorMethod_two_high h₁, divisorMethod_two_high h₂]

-- The breaking points of `two` are `0`, `1/2` and `1`.
example : breakingPoints two = {0, 1 / 2, 1} := by
  ext τ
  simp only [breakingPoints, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, σ, h, i, hi, rfl⟩
    obtain ⟨rfl, he⟩ := isBreakingSeq_two.unique h
    rw [← he i hi]
    interval_cases i <;> simp [σ₂]
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, σ₂, isBreakingSeq_two, 0, by norm_num, by simp [σ₂]⟩
    · exact ⟨2, σ₂, isBreakingSeq_two, 1, by norm_num, by simp [σ₂]⟩
    · exact ⟨2, σ₂, isBreakingSeq_two, 2, le_rfl, by simp [σ₂]⟩

/-! ## Adams's method with fewer seats than states -/

/-- Three states with population `1`, and house size `2`. -/
def three : Instance (Fin 3) where
  p := fun _ => 1
  H := 2
  one_le_p _ := le_rfl
  one_le_H := by norm_num

-- Adams's method gives every state a seat, so with two seats for three states it has no output.
example : divisorMethod three 0 = ∅ :=
  (divisorMethod_eq_apportionmentSet three le_rfl zero_le_one).2.2.2.2.2 rfl (by simp [three])

/-! ## Seat lines and the threshold -/

-- A seat line evaluates to `(t + δ) / p_i`.
private theorem seatLine_apply {ι : Type*} (I : Instance ι) (i : ι) (t : ℕ) (δ : ℝ) :
    seatLine I i t δ = (t + δ) / I.p i :=
  rfl

-- With one seat, every seat line of `L(p, H)` has `t = 0`.
private theorem seatLines_of_H_eq_one {ι : Type*} (I : Instance ι) (hH : I.H = 1)
    (x : ι × Fin I.H) (δ : ℝ) : seatLines I x δ = δ / I.p x.1 := by
  have hx : (x.2 : ℕ) = 0 := by
    have := x.2.isLt
    omega
  simp [seatLines, seatLine_apply, hx]

-- With one seat, the threshold is the least of the values `δ / p_i`: it is `c` when the reals
-- above some `δ / p_i` are exactly those above `c`.
private theorem threshold_of_H_eq_one {ι : Type*} [Fintype ι] (I : Instance ι) (hH : I.H = 1)
    (δ c : ℝ) (hc : ∀ y, (∃ i, δ / I.p i ≤ y) ↔ c ≤ y) : threshold I δ = c := by
  have hset : {y : ℝ | I.H ≤
      (Finset.univ.filter fun x => seatLines I x δ ≤ y).card} = Set.Ici c := by
    ext y
    show I.H ≤ _ ↔ c ≤ y
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Finset.one_le_card.mp (hH.symm.le.trans h)
      rw [Finset.mem_filter, seatLines_of_H_eq_one I hH] at hx
      exact (hc y).mp ⟨x.1, hx.2⟩
    · intro h
      obtain ⟨i, hi⟩ := (hc y).mpr h
      refine hH.le.trans (Finset.one_le_card.mpr ⟨(i, ⟨0, hH ▸ Nat.one_pos⟩), ?_⟩)
      rw [Finset.mem_filter, seatLines_of_H_eq_one I hH]
      exact ⟨Finset.mem_univ _, hi⟩
  rw [threshold, level, hset, csInf_Ici]

-- One state of population `1` and one seat.
private def oneState : Instance Unit := ⟨fun _ => 1, 1, fun _ => le_rfl, le_rfl⟩

-- With one state of population `1` and one seat, the threshold is `δ ↦ δ`.
example (δ : ℝ) : threshold oneState δ = δ :=
  threshold_of_H_eq_one oneState (by simp [oneState]) δ δ fun y => by simp [oneState]

-- Two states with populations `1` and `2` and one seat.
private def pops12 : Instance (Fin 2) :=
  ⟨![1, 2], 1, fun i => by fin_cases i <;> simp, le_rfl⟩

-- With populations `1` and `2` and one seat, the seat lines `δ ↦ δ` and `δ ↦ δ / 2` take the values
-- `1` and `1/2` at `δ = 1`, and the threshold is the smaller one.
example : threshold pops12 1 = 1 / 2 := by
  refine threshold_of_H_eq_one pops12 (by simp [pops12]) 1 (1 / 2) fun y => ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [pops12] at hi ⊢ <;> linarith
  · intro h
    exact ⟨1, by simpa [pops12] using h⟩

/-! ## Meeting the threshold and vertices -/

-- The only seat line of one state of population `1` with one seat meets the threshold at `δ = 0`.
example : MeetsThreshold oneState ((), ⟨0, by simp [oneState]⟩) :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by
    rw [threshold_of_H_eq_one oneState (by simp [oneState]) 0 0 fun y => by simp [oneState],
      seatLines_of_H_eq_one oneState (by simp [oneState])]
    simp⟩

-- With populations `1` and `2` and one seat, the seat lines `δ ↦ δ` and `δ ↦ δ / 2` differ as
-- functions and both take the threshold value `0` at `δ = 0`, so `0` is a vertex.
example : IsThresholdVertex pops12 0 := by
  have hH : pops12.H = 1 := by simp [pops12]
  have hthr : threshold pops12 0 = 0 :=
    threshold_of_H_eq_one pops12 hH 0 0 fun y => by simp [pops12]
  have hval (x : Fin 2 × Fin pops12.H) : seatLines pops12 x 0 = 0 := by
    rw [seatLines_of_H_eq_one pops12 hH]
    simp
  refine ⟨⟨le_rfl, zero_le_one⟩, (0, ⟨0, hH ▸ Nat.one_pos⟩), (1, ⟨0, hH ▸ Nat.one_pos⟩),
    fun h => ?_, (hval _).trans hthr.symm, (hval _).trans hthr.symm⟩
  have h1 := congrArg (fun F : ℝ →ᵃ[ℝ] ℝ => F 1) h
  simp only [seatLines_of_H_eq_one pops12 hH] at h1
  simp [pops12] at h1

-- Two states of population `1` and two seats.
private def pops11 : Instance (Fin 2) :=
  ⟨![1, 1], 2, fun i => by fin_cases i <;> simp, by norm_num⟩

private theorem pops11_p (i : Fin 2) : pops11.p i = 1 := by
  fin_cases i <;> simp [pops11]

-- The seat lines of `pops11` at `δ = 1` take the values `t + 1`.
private theorem pops11_val (x : Fin 2 × Fin pops11.H) :
    seatLines pops11 x 1 = ((x.2 : ℕ) : ℝ) + 1 := by
  simp [seatLines, seatLine_apply, pops11_p]

-- With populations `1` and `1` and two seats, the second smallest of the values `1, 1, 2, 2` at
-- `δ = 1` is `1`, counted with multiplicity.
private theorem threshold_pops11 : threshold pops11 1 = 1 := by
  have hH : pops11.H = 2 := by simp [pops11]
  let a : Fin 2 × Fin pops11.H := (0, ⟨0, by omega⟩)
  let b : Fin 2 × Fin pops11.H := (1, ⟨0, by omega⟩)
  have hset : {y : ℝ | pops11.H ≤
      (Finset.univ.filter fun x => seatLines pops11 x 1 ≤ y).card} = Set.Ici 1 := by
    ext y
    show pops11.H ≤ _ ↔ 1 ≤ y
    constructor
    · intro h
      by_contra hy
      have hempty : (Finset.univ.filter fun x => seatLines pops11 x 1 ≤ y) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun x _ hx => hy ?_
        rw [pops11_val] at hx
        linarith [(Nat.cast_nonneg (x.2 : ℕ) : (0 : ℝ) ≤ (x.2 : ℕ))]
      rw [hempty, Finset.card_empty, hH] at h
      omega
    · intro hy
      have hab : a ≠ b := by simp [a, b]
      have hsub : ({a, b} : Finset (Fin 2 × Fin pops11.H)) ⊆
          Finset.univ.filter fun x => seatLines pops11 x 1 ≤ y := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl <;> simpa [pops11_val, a, b] using hy
      calc pops11.H = 2 := hH
        _ = ({a, b} : Finset (Fin 2 × Fin pops11.H)).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hsub
  rw [threshold, level, hset, csInf_Ici]

-- The two seat lines taking the threshold value `1` at `δ = 1` coincide, so `δ = 1` is no vertex.
example : ¬ IsThresholdVertex pops11 1 := by
  rintro ⟨-, j, k, hne, hj, hk⟩
  have zero_of (x : Fin 2 × Fin pops11.H) (hx : seatLines pops11 x 1 = threshold pops11 1) :
      (x.2 : ℕ) = 0 := by
    rw [pops11_val, threshold_pops11] at hx
    exact_mod_cast (by linarith : ((x.2 : ℕ) : ℝ) = 0)
  have hj0 := zero_of j hj
  have hk0 := zero_of k hk
  apply hne
  ext δ
  simp [seatLines, seatLine_apply, pops11_p, hj0, hk0]

end MathlibExtTest.GameTheory.SocialChoice.StationaryDivisorMethods
