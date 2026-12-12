/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-tick displacement conditioned on leaving the start

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and self-loops, pp. 35–37. Vadhan describes directed walk matrices
with loops. The two-tick censored experiment and its cyclic inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CyclicDoubleStepCensoring
open Finset

/-- **Rate propagated by successive conditional displacement readings.** On a directed holding
cycle of length at least three, at each tick conditional on the entire past and current site
$i$, advance one place with probability $p_i$ and otherwise hold. Starting at $i$, $r_i$ is
the chance of a two-site advance conditional on not returning to the start in two ticks.
Propagate from a proposed rate $a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and self-loops, pp. 35–37. Vadhan defines finite directed walk
transitions. The propagation using censored endpoints is defined here. -/
def propagate (r : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => r i*(2-propagate r a i)

/-- **The closing equation calibrates every forward rate without retention counts.**
Use at least three sites and strictly interior two-step readings. Conditional on the entire past
and current site $i$, each tick advances one place with probability $p_i$ and otherwise holds.
For interior rates, two advances have mass $p_i p_{i+1}$, while the one-advance paths have mass
$p_i(2-p_i-p_{i+1})$. After conditioning, one full circuit is an affine map with slope
of absolute value less than one. Its unique fixed point reconstructs the initial rate.
The readings are feasible precisely when every reconstructed site rate is strictly interior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and self-loops, pp. 35–37. Vadhan allows self-loops in walks. The
two-tick reconstruction and data-only feasibility test are proved here. -/
theorem calibrate (n : ℕ) (many : 3 ≤ n)
    (r : ℕ → ℝ) (ok : ∀ i, i < n → r i ∈ Set.Ioo (0 : ℝ) 1) :
    let s := fun k ↦ ∏ i ∈ range k, (-r i)
    let a := propagate r 0 n/(1-s n); let p := propagate r a
    let fits := fun q : ℕ → ℝ ↦ q n=q 0 ∧ (∀ i,i < n → q i∈Set.Ioo (0:ℝ) 1) ∧
      ∀ i,i < n → r i=(q i*q (i+1))/(q i*q (i+1)+q i*(2-q i-q (i+1)))
    p n=p 0 ∧ (∀ q,fits q → ∀ i,i ≤ n → q i=p i) ∧
      ((∃ q,fits q) ↔ ∀ i,i < n → p i∈Set.Ioo (0:ℝ) 1) := by
  intro s a p fits
  have aff k t : propagate r t k=propagate r 0 k+s k*t := by
    induction k with
    | zero => simp [propagate,s]
    | succ k ih => dsimp only [propagate]; rw [ih]; dsimp only [s]; rw [prod_range_succ]; ring
  have strict : |s n| < 1 := by
    have bound k (hk : k ≤ n) : |s k| ≤ 1 := by
      induction k with
      | zero => simp [s]
      | succ k ih =>
        have rr := ok k (by omega); dsimp only [s]
        rw [prod_range_succ,abs_mul,abs_neg,abs_of_pos rr.1]
        exact (mul_le_mul_of_nonneg_right (ih (by omega)) rr.1.le).trans (by simpa using rr.2.le)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have rr := ok k (Nat.lt_succ_self k)
    dsimp only [s]; rw [prod_range_succ,abs_mul,abs_neg,abs_of_pos rr.1]
    exact (mul_le_mul_of_nonneg_right (bound k (Nat.le_succ k)) rr.1.le).trans_lt
      (by simpa using rr.2)
  have nz : 1-s n ≠ 0 := sub_ne_zero.mpr (abs_lt.mp strict).2.ne.symm
  have closed : p n=p 0 := by
    change propagate r a n=a; rw [aff]; dsimp only [a]; field_simp [nz]; ring
  have ratio (u v t : ℝ) (hu : u∈Set.Ioo (0:ℝ) 1) :
      t=(u*v)/(u*v+u*(2-u-v)) ↔ v=t*(2-u) := by
    have h : u*v+u*(2-u-v)=u*(2-u) := by ring
    rw [h,eq_div_iff (mul_ne_zero hu.1.ne' (by linarith [hu.2]))]; constructor
    · intro eq; apply mul_left_cancel₀ hu.1.ne'; linear_combination -eq
    · intro eq; linear_combination -u*eq
  have uniq q (fit : fits q) : ∀ i,i ≤ n → q i=p i := by
    obtain ⟨last,inside,obs⟩ := fit
    have z i (hi : i ≤ n) : q i=propagate r (q 0) i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [propagate,← ih (by omega)]
        exact (ratio _ _ _ (inside i (by omega))).mp (obs i (by omega))
    have endpt := z n le_rfl; rw [last,aff] at endpt
    have start : q 0=a := (eq_div_iff nz).mpr (by linear_combination endpt)
    intro i hi; exact (z i hi).trans (congrArg (fun t ↦ propagate r t i) start)
  refine ⟨closed,uniq,⟨?_,?_⟩⟩
  · rintro ⟨q,fit⟩ i hi; rw [← uniq q fit i hi.le]; exact fit.2.1 i hi
  · intro inside; refine ⟨p,closed,inside,?_⟩; intro i hi; exact (ratio _ _ _ (inside i hi)).mpr rfl

end MathlibExt.Probability.CyclicDoubleStepCensoring
