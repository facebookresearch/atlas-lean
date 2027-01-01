/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Coordinated sampling of two production lines -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedQualityTestRouting

/-- **Detection probabilities under two allocated quality tests.** A defective batch
comes from one of two production lines. Only tests on the defective line can detect the
defect. Conditional on the allocation, tests there succeed independently with probability
$p$ on the first line or $q$ on the second. Give probability
$a$ to testing the first line twice, $b$ to testing the second twice, and the rest
to one test per line. There is no information about the line before the two tests.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, specifies randomized
strategies. The allocation of tests and the detection criterion are defined here. -/
def scores (p q a b : ℝ) : ℝ × ℝ :=
  (a * (1 - (1 - p) ^ 2) + (1 - a - b) * p, b * (1 - (1 - q) ^ 2) + (1 - a - b) * q)

/-- **Coordinated quality tests strictly improve worst-case detection.** Suppose
$0<p≤q<1$ and the defective line is unknown. Among all joint allocations, the
unique optimal probabilities for testing one line twice are $T=(q-p)/(q+p(1-p))$
on the first line and zero on the second. This equalizes the two detection chances.
Even the best rule that routes the tests independently with the same first-line probability
is strictly worse. Its unique optimal first-line probability is $q/(p+q)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, considers mixed
choices. The sharp comparison of joint and iid schedules is established here. -/
theorem routing (p q : ℝ) (pp : 0 < p) (order : p ≤ q) (upper : q < 1) :
    let T := (q - p) / (q + p * (1 - p)); let S := q / (p + q)
    let value := fun a b => min (scores p q a b).1 (scores p q a b).2
    let iid := fun z : ℝ => value (z ^ 2) ((1 - z) ^ 2)
    T ∈ Set.Ico (0 : ℝ) 1 ∧ S ∈ Set.Ioo (0 : ℝ) 1 ∧ (scores p q T 0).1=(scores p q T 0).2 ∧
      (∀ a b, 0≤a → 0≤b → a + b≤1 → value a b≤value T 0 ∧ (value a b=value T 0 ↔ a=T ∧ b=0)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, iid z ≤ iid S ∧ (iid z=iid S ↔ z=S)) ∧ iid S<value T 0 := by
  intro T S value iid; have qp := pp.trans_le order; have pu := order.trans_lt upper
  have den : 0<q + p * (1 - p) := by positivity [sub_pos.mpr pu]
  have den2 : 0<p + q := add_pos pp qp
  have TA : T * (q + p * (1 - p))=q - p := (div_mul_cancel₀ _ den.ne')
  have SA : S * (p + q)=q := div_mul_cancel₀ _ den2.ne'
  have t0 : 0≤T := div_nonneg (sub_nonneg.mpr order) den.le
  have t1 : T<1 := (div_lt_iff₀ den).2 (by nlinarith only [pp, mul_pos pp (sub_pos.mpr pu)])
  have s0 : 0<S := div_pos qp den2
  have s1 : S<1 := (div_lt_iff₀ den2).2 (by linarith)
  have tie : (scores p q T 0).1=(scores p q T 0).2 := by dsimp [scores]; nlinarith only [TA]
  have both : value T 0=(scores p q T 0).1 := min_eq_left tie.le
  have force a b (bn : 0≤b) (win : value T 0≤value a b) : a=T ∧ b=0 := by
    have l := win.trans (min_le_left ..); have h := win.trans (min_le_right ..)
    rw [both] at l h; rw [tie] at h; dsimp [scores] at l h
    have first : b≤(1 - p) * (a - T) := by
      apply le_of_mul_le_mul_left (a := p) _ pp; nlinarith only [l]
    have second : a - T≤(1 - q) * b := by
      apply le_of_mul_le_mul_left (a := q) _ qp; nlinarith only [h]
    have nonneg : 0≤a - T := nonneg_of_mul_nonneg_right (bn.trans first) (sub_pos.mpr pu)
    have zero : b=0 := by
      by_contra ne; nlinarith only [mul_nonneg pp.le nonneg,
        mul_pos qp (lt_of_le_of_ne bn (Ne.symm ne)), first, second]
    rw [zero] at second; exact ⟨by linarith, zero⟩
  have joint a b (bn : 0≤b) : value a b≤value T 0 ∧ (value a b=value T 0 ↔ a=T ∧ b=0) := by
    constructor
    · by_contra! better; obtain ⟨rfl, rfl⟩ := force _ _ bn better.le; exact lt_irrefl _ better
    · exact ⟨fun eq => force _ _ bn eq.ge, fun ⟨rfl, rfl⟩ => rfl⟩
  let F := fun x : ℝ => 1 - (1 - x) ^ 2
  have rising x y (lt : x<y) (hi : y≤1) : F x<F y := by
    dsimp [F]; nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<2 - x - y by linarith)]
  have model z : iid z=min (F (p * z)) (F (q * (1 - z))) := by
    dsimp [iid, value, scores, F]; congr 1 <;> ring
  have equal : p * S=q * (1 - S) := by linarith only [SA]
  have center : iid S=F (p * S) := by rw [model,← equal, min_self]
  have strict z (ne : z≠S) : iid z < iid S := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [model, center]; apply lt_of_le_of_lt (min_le_left ..)
      exact rising _ _ (mul_lt_mul_of_pos_left lt pp) ((mul_le_mul_of_nonneg_left s1.le pp.le).trans
        (by linarith))
    · rw [model, center, equal]; apply lt_of_le_of_lt (min_le_right ..)
      apply rising _ _ (mul_lt_mul_of_pos_left (by linarith) qp)
      nlinarith only [upper, mul_nonneg qp.le s0.le]
  refine ⟨⟨t0, t1⟩,⟨s0, s1⟩, tie, fun a b _ bn _ => joint a b bn, ?_, ?_⟩
  · intro z _; by_cases e : z=S
    · subst z; simp
    · have lt := strict _ e; exact ⟨lt.le, iff_of_false lt.ne e⟩
  · have h := joint (S ^ 2) ((1 - S) ^ 2) (sq_nonneg _); apply lt_of_le_of_ne h.1
    intro eq; have bad := (h.2.1 eq).2; nlinarith only [bad, sq_pos_of_pos (sub_pos.mpr s1)]

end MathlibExt.GameTheory.PairedQualityTestRouting
