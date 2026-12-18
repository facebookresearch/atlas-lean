/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Inverting survival of a symmetric costly concession contest -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConcessionSurvivalInverse

/-- **Interior symmetric play in a concession contest.** Conditional on reaching date
$i<n$, the two firms independently concede with the same probability $q_i$ strictly
between zero and one. A single stayer gets $v_i$, a single conceder gets zero and two
conceders split $v_i$ equally. If both stay, each pays $c_i$ and receives the discounted
continuation $d_iW_{i+1}$. Conditional indifference makes either pure action worth $W_i$.
After $n$ dates the continuation is a specified terminal value $z$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, considers repeated discounted
play. The two-action concession and observed survival conditions are defined here. -/
def Fits (n : ℕ) (s v d : ℕ → ℝ) (z : ℝ) (q W c : ℕ → ℝ) := W n=z ∧ ∀ i < n,
  q i ∈ Set.Ioo 0 1 ∧ s (i + 1)=s i * (1 - q i) ^ 2 ∧ W i=q i * v i / 2 ∧
    W i=q i * v i + (1 - q i) * (d i * W (i + 1) - c i)

/-- **Unique costs supporting an observed interior survival curve.** Take positive prizes and
nonnegative discounts on the played dates and a nonnegative terminal value. Start survival at one
and suppose it stays positive and strictly decreases through the last date. Let
$h_i=1-\sqrt{s_{i+1}/s_i}$ for $i<n$. The concession probability must be $h_i$, the live
value must be $h_iv_i/2$, and the cost paid on mutual continuation must equal the discounted
next live value plus $h_iv_i/[2(1-h_i)]$. At the final transition use the given terminal
value instead. These formulas attain the observations and are unique on the played dates.
All recovered costs are positive. Survival concerns both firms remaining, not one firm's refusal
alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts future payoffs.
The inverse survival and equilibrium cost calculations are proved here. -/
theorem recover (n : ℕ) (s v d : ℕ → ℝ) (z : ℝ) (start : s 0 = 1)
    (curve : ∀ i < n, 0 < s (i + 1) ∧ s (i + 1) < s i)
    (prize : ∀ i < n, 0 < v i) (disc : ∀ i < n, 0 ≤ d i) (terminal : 0 ≤ z) :
    let h := fun i => 1 - Real.sqrt (s (i + 1) / s i)
    let U := fun i => if i < n then h i * v i / 2 else z
    let C := fun i => d i * U (i + 1) + h i * v i / (2 * (1 - h i))
    Fits n s v d z h U C ∧ (∀ i < n, 0 < C i) ∧
      ∀ q W c, Fits n s v d z q W c ↔ W n=z ∧
        ∀ i < n, q i=h i ∧ W i=U i ∧ c i=C i ∧ s i=(∏ j ∈ Finset.range i, (1 - q j) ^ 2) := by
  classical
  intro h U C
  have facts i (lt : i < n) : h i ∈ Set.Ioo 0 1 ∧ s (i + 1)=s i * (1 - h i) ^ 2 := by
    obtain ⟨positive, drop⟩ := curve i lt; have ps := positive.trans drop
    have ratio := div_pos positive ps; have small : s (i + 1) / s i < 1 := (div_lt_one ps).2 drop
    have root := Real.sq_sqrt ratio.le; have nn := Real.sqrt_pos.2 ratio
    dsimp [h]; refine ⟨⟨by nlinarith, by linarith⟩, ?_⟩
    rw [sub_sub_cancel, root]; field_simp
  have atU i (lt : i < n) : U i=h i * v i / 2 := ite_eq_left lt
  have last : U n=z := by simp [U]
  have work : Fits n s v d z h U C := by
    refine ⟨last, ?_⟩; intro i lt; obtain ⟨interval, step⟩ := facts i lt
    refine ⟨interval, step, atU i lt, ?_⟩; rw [atU i lt]; dsimp [C]
    field_simp [(sub_pos.mpr interval.2).ne']; ring
  refine ⟨work, ?_, ?_⟩
  · intro i lt; have hh := (facts i lt).1
    have nn : 0 ≤ U (i + 1) := by
      by_cases before : i + 1 < n
      · rw [atU _ before]
        exact div_nonneg (mul_nonneg (facts _ before).1.1.le (prize _ before).le) (by norm_num)
      · simp [U, before, terminal]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (disc i lt) nn)
      (div_pos (mul_pos hh.1 (prize i lt)) (mul_pos (by norm_num) (sub_pos.mpr hh.2)))
  · intro q W c; constructor
    · intro ok
      have identify i (lt : i < n) : q i=h i ∧ W i=U i := by
        obtain ⟨iq, sq, uv, _⟩ := ok.2 i lt; obtain ⟨ih, sh⟩ := facts i lt
        have ps := (curve i lt).1.trans (curve i lt).2
        have same := mul_left_cancel₀ ps.ne' (sq.symm.trans sh)
        have a := (mul_self_inj_of_nonneg (sub_nonneg.mpr iq.2.le)
          (sub_nonneg.mpr ih.2.le)).1 (by nlinarith only [same])
        have eq : q i=h i := by linarith only [a]
        exact ⟨eq, by rw [uv, eq, atU i lt]⟩
      have product i (le : i ≤ n) : s i=∏ j ∈ Finset.range i, (1 - q j) ^ 2 := by
        induction i with
        | zero => simpa only [Finset.range_zero, Finset.prod_empty] using start
        | succ i ih => rw [Finset.prod_range_succ,← ih (by omega), (ok.2 i (by omega)).2.1]
      refine ⟨ok.1, ?_⟩; intro i lt; obtain ⟨iq, uw⟩ := identify i lt
      have un : W (i + 1)=U (i + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt lt) with pre|fin
        · exact (identify _ pre).2
        · change i + 1=n at fin; rw [fin, ok.1, last]
      have eq := (ok.2 i lt).2.2.2; rw [iq, uw, un] at eq
      have eq' := (work.2 i lt).2.2.2
      have zz : (1 - h i) * (c i - C i)=0 := by linarith only [eq, eq']
      have ne := (sub_pos.mpr (facts i lt).1.2).ne'
      exact ⟨iq, uw, sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left ne), product _ lt.le⟩
    · rintro ⟨endW, all⟩; refine ⟨endW, ?_⟩; intro i lt; obtain ⟨iq, uw, ic, _⟩ := all i lt
      have un : W (i + 1)=U (i + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt lt) with pre|fin
        · exact (all _ pre).2.1
        · change i + 1=n at fin; rw [fin, endW, last]
      rw [iq, uw, ic, un]; exact work.2 i lt

end MathlibExt.GameTheory.ConcessionSurvivalInverse
