/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Unanimity under a limit on the number of compensated voters -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CompensationRosterZigzag
open Finset

/-- **Least cash needed for unanimous participation at policy $y$.** Every voter
loses the squared distance between the common policy and its own ideal and accepts
when the loss is reimbursed. The named groups have ideal $z_i$ and size $w_i$;
two more voters each have their own ideal, $u$ or $v$. Paying each exact loss is
feasible and no accepting voter can cost less. A voter at its ideal needs no cash.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the payoff
comparison. The participation rule and side payments are specified here. -/
def bill {I : Type*} [Fintype I] (w : I → ℕ) (z : I → ℝ) (u v y : ℝ) :=
  (∑ i, (w i : ℝ) * (y - z i) ^ 2) + (y - u) ^ 2 + (y - v) ^ 2

/-- **Successive roster caps can put the unique cheapest unanimous deal on any side pattern.**
For $n$ named groups and any prescribed assignment of their ideals to opposite
sides of zero, group $i$ (starting at zero) has $i+2$ voters and lies $i+1$ units
from zero. There exist two additional single voters such that the unrestricted
cheapest deal is zero. Requiring at least $k+2$ voters to consent without cash
instead makes group $k$'s ideal uniquely cheapest, for every $k<n$. Thus reducing
the uncompensated quota one voter at a time can reverse the chosen side on every
step in a single unchanged electorate, for arbitrarily many successive steps.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the alternative
payoff comparison. The policy changes as the compensation roster expands are derived here. -/
theorem policies (n : ℕ) (s : Fin n → Bool) :
    let w := fun i : Fin n => i.val + 2
    let z := fun i : Fin n => if s i then ((i.val : ℝ) + 1) else -((i.val : ℝ) + 1)
    ∃ u v : ℝ, let count := fun y : ℝ =>
        (∑ i : Fin n, if z i=y then w i else 0) + (if u=y then 1 else 0) + (if v=y then 1 else 0)
      let C := bill w z u v
      (∀ y, C 0≤C y ∧ (C y=C 0 ↔ y=0)) ∧ ∀ k : Fin n,
        count (z k)=w k ∧ ∀ y, w k≤count y → C (z k)≤C y ∧ (C y=C (z k) ↔ y=z k) := by
  classical
  intro w z; let S := ∑ i : Fin n, (w i : ℝ) * z i; let u := (n : ℝ)+|S|+3; let v := -u - S
  have absz i : |z i|=(i.val : ℝ) + 1 := by
    dsimp only [z]; split_ifs
    · exact abs_of_nonneg (by positivity)
    · rw [abs_neg, abs_of_nonneg (by positivity)]
  have rangeZ i : |z i|≤n := by rw [absz]; exact_mod_cast i.isLt
  have big : (n : ℝ)<u := by dsimp [u]; linarith only [abs_nonneg S]
  have small : v< -(n : ℝ) := by dsimp [v, u]; linarith only [neg_le_abs S]
  have uz i : u≠z i := by intro e; linarith only [big, rangeZ i, le_abs_self (z i), e]
  have vz i : v≠z i := by intro e; linarith only [small, rangeZ i, neg_le_abs (z i), e]
  have apart : u≠v := by linarith only [big, small, Nat.cast_nonneg n (α := ℝ)]
  have inj : Function.Injective z := by
    intro i j e; have eq := congrArg abs e; rw [absz, absz] at eq; apply Fin.ext
    exact_mod_cast (show (i.val : ℝ)=j.val by linarith only [eq])
  refine ⟨u, v, ?_⟩; intro count C
  let N := 2+∑ i : Fin n, (w i : ℝ); have Np : 0<N := by dsimp [N]; positivity
  have expansion y : C y=C 0 + N * y ^ 2 := by
    have loc i : (w i : ℝ) * (y - z i) ^ 2=
        (w i : ℝ) * (0 - z i) ^ 2 + (w i : ℝ) * y ^ 2 - 2 * y * ((w i : ℝ) * z i) := by ring
    dsimp only [C, bill, N]; simp_rw [loc]
    rw [sum_sub_distrib, sum_add_distrib,← sum_mul,← mul_sum]
    change _ - _ * S + _ + _=_; dsimp only [v]; ring
  have counted k : count (z k)=w k := by
    dsimp [count]; simp only [inj.eq_iff, uz, vz, ite_false, add_zero]; simp
  constructor
  · intro y; rw [expansion y]; constructor
    · nlinarith only [mul_nonneg Np.le (sq_nonneg y)]
    · constructor
      · intro eq; by_contra ne; nlinarith only [eq, mul_pos Np (sq_pos_of_ne_zero ne)]
      · rintro rfl; ring
  · intro k; refine ⟨counted k, ?_⟩; intro y hy
    have atGroup : ∃ i, z i=y := by
      by_contra! away
      dsimp [count] at hy; simp only [away, ite_false, sum_const_zero, zero_add] at hy
      have wk : 2≤w k := by dsimp [w]; omega
      split_ifs at hy <;> first | omega | exact apart (by grind)
    obtain ⟨i, rfl⟩ := atGroup; rw [counted] at hy
    have inds : k.val ≤ i.val := by dsimp [w] at hy; omega
    by_cases eq : k=i
    · rw [eq]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · have lt := lt_of_le_of_ne inds (fun e => eq (Fin.ext e))
      have ltZ : |z k| < |z i| := by rw [absz, absz]; exact_mod_cast Nat.add_lt_add_right lt 1
      have sq0 := mul_self_lt_mul_self (abs_nonneg _) ltZ
      have q : (z k) ^ 2<(z i) ^ 2 := by simpa only [← sq, sq_abs] using sq0
      have costs : C (z k)<C (z i) := by
        rw [expansion (z k), expansion (z i)]; linarith only [mul_lt_mul_of_pos_left q Np]
      exact ⟨costs.le, iff_of_false costs.ne' (fun h => eq (inj h).symm)⟩

end MathlibExt.GameTheory.CompensationRosterZigzag
