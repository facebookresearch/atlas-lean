/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Finite-time arrival at a bounded clearing-price cycle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CobwebClearingCycle

/-- **Next clearing quote, in deviations from the stationary price.** Supply responds
to the previous quote. Before compression to the permitted band, a deviation $x$ gives
next-period deviation $-sx$. The floor and ceiling are $-a$ and $b$ relative to the
stationary quote. This reduced clearing response is the input to the dynamics.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
choices. The lag in the aggregate supply response and the price limits are specified here. -/
def quote (a b s x : ℝ) := max (-a) (min b (-(s * x)))

/-- **A steep lagged response reaches a single nonstationary cycle after finitely many dates.**
Assume both distances to the allowed boundaries are strictly positive and the
unclipped response has slope $-s$ with $s>1$. Every nonzero starting quote in the
band reaches the same alternating pair, not merely a neighborhood of it. The
stationary price is the only other quote repeated after two dates. The lower and
upper quotes of the cycle are given separately: both controls bind when neither
boundary is farther away than $s$ times the distance to the other one; otherwise
only the nearer control binds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the incentive
background. The bounded clearing-cycle classification and finite arrival are proved here. -/
theorem capture (a b s : ℝ) (floor : 0 < a) (cap : 0 < b) (steep : 1 < s) :
    let T := quote a b s; let L := -min a (s * b); let U := min b (s * a)
    T L=U ∧ T U=L ∧ (∀ x, T (T x)=x ↔ x=0 ∨ x=L ∨ x=U) ∧
      ∀ x ∈ Set.Icc (-a) b, x≠0 → ∃ n : ℕ, T^[n] x=U ∧ T^[n + 1] x=L := by
  intro T L U; have sp := zero_lt_one.trans steep
  have sq : 1<s * s := by nlinarith only [steep, mul_pos (sub_pos.mpr steep) sp]
  have down x (xn : 0≤x) : T x= -min a (s * x) := by
    dsimp [T, quote]; rw [min_eq_right (by linarith only [mul_nonneg sp.le xn, cap] : -(s * x)≤b)]
    rcases le_total a (s * x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
  have up x (xn : x≤0) : T x=min b (-(s * x)) := by
    dsimp [T, quote]; apply max_eq_right
    exact le_min (by linarith only [floor, cap])
      (by linarith only [mul_nonpos_of_nonneg_of_nonpos sp.le xn, floor])
  have scale x y : s * min x y=min (s * x) (s * y) := by
    rcases le_total x y with l|l
    · rw [min_eq_left l, min_eq_left (mul_le_mul_of_nonneg_left l sp.le)]
    · rw [min_eq_right l, min_eq_right (mul_le_mul_of_nonneg_left l sp.le)]
  have twice x (nn : 0≤x) : T (T x)=min U ((s * s) * x) := by
    rw [down x nn, up _ (neg_nonpos.mpr (le_min floor.le (mul_nonneg sp.le nn))),
      mul_neg, neg_neg, scale]
    dsimp [U]; rw [min_assoc, mul_assoc]
  have upos : 0<U := lt_min cap (mul_pos sp floor)
  have lo : L<0 := neg_neg_of_pos (lt_min floor (mul_pos sp cap))
  have tu : T U=L := by
    rw [down _ upos.le]; dsimp [U, L]; rw [scale,← min_assoc, min_comm a (s * b), min_assoc]
    rw [min_eq_left (by nlinarith only [mul_pos (sub_pos.mpr sq) floor] : a≤s * (s * a))]
  have tl : T L=U := by
    rw [← tu, twice _ upos.le, min_eq_left (by nlinarith only [mul_pos (sub_pos.mpr sq) upos])]
  have z : T 0=0 := by rw [down _ le_rfl]; simp [floor.le]
  have high x (xp : 0<x) (fix : T (T x)=x) : x=U := by
    rw [twice _ xp.le] at fix; rcases le_total U ((s * s) * x) with c|c
    · simpa only [min_eq_left c] using fix.symm
    · rw [min_eq_right c] at fix; nlinarith only [fix, mul_pos (sub_pos.mpr sq) xp]
  have reach x (xp : 0<x) : ∃ n : ℕ, T^[n] x=U := by
    have iter j : T^[2 * (j + 1)] x=min U ((s * s) ^ (j + 1) * x) := by
      induction j with
      | zero => simpa [Function.iterate_succ_apply, pow_one] using twice x xp.le
      | succ j ih =>
        rw [Nat.mul_succ, Nat.add_comm (2 * (j + 1)) 2, Function.iterate_add_apply,
          Function.iterate_succ_apply',
          Function.iterate_one, ih]
        have v := pow_pos (mul_pos sp sp) (j + 1)
        rw [twice _ (le_min upos.le (mul_nonneg v.le xp.le))]
        let A := (s * s) ^ (j + 1) * x
        change min U ((s * s) * min U A)=min U _
        rcases le_total U A with c|c
        · rw [min_eq_left c]
          have p : U≤(s * s) * U := by nlinarith only [mul_pos (sub_pos.mpr sq) upos]
          have q := p.trans (mul_le_mul_of_nonneg_left c (mul_nonneg sp.le sp.le))
          rw [min_eq_left p]; apply (min_eq_left _).symm; dsimp [A] at q
          rw [pow_succ]; nlinarith only [q]
        · rw [min_eq_right c]; congr 1; dsimp [A]; rw [pow_succ]; ring
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (U / x) sq
    have v := (div_lt_iff₀ xp).1 hj
    refine ⟨2 * (j + 1), (iter j).trans (min_eq_left ?_)⟩
    rw [pow_succ]
    nlinarith only [v, mul_pos (mul_pos (pow_pos (mul_pos sp sp) j) xp) (sub_pos.mpr sq)]
  refine ⟨tl, tu, ?_, ?_⟩
  · intro x; constructor
    · intro fix; rcases lt_trichotomy x 0 with xn|eq|xp
      · have tx : 0<T x := by
          rw [up x xn.le]; exact lt_min cap (neg_pos.mpr (mul_neg_of_pos_of_neg sp xn))
        have h := high _ tx (congrArg T fix); exact Or.inr (Or.inl (by rw [← tu,← h, fix]))
      · exact Or.inl eq
      · exact Or.inr (Or.inr (high x xp fix))
    · rintro (rfl|rfl|rfl) <;> simp only [z, tl, tu]
  · intro x _ ne; have ex : ∃ n : ℕ, T^[n] x=U := by
      rcases lt_or_gt_of_ne ne with xn|xp
      · have tx : 0<T x := by
          rw [up x xn.le]; exact lt_min cap (neg_pos.mpr (mul_neg_of_pos_of_neg sp xn))
        obtain ⟨j, h⟩ := reach _ tx; exact ⟨j + 1, (Function.iterate_succ_apply ..).trans h⟩
      · exact reach _ xp
    obtain ⟨j, h⟩ := ex; exact ⟨j, h, by rw [Function.iterate_succ_apply', h, tu]⟩

end MathlibExt.GameTheory.CobwebClearingCycle
