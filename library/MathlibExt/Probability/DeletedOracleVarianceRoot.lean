/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Deleting one weighted oracle score at a time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. This inverse uses a
deck of conditional statistics from named omissions.
-/

@[expose] public section
namespace MathlibExt.Probability.DeletedOracleVarianceRoot
open Finset

/-- **Mean and variance conditional on omitting one named score.** The overall mean
is $m$, variance $v$, and the omitted atom has mass $0<p<1$ and score $x$. Relative
to $m$, the deleted conditional mean has displacement $d$. The deleted conditional
second moment about $m$, less $d^2$, gives the conditional variance. The weight of
the omitted atom is not reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates sampling as oracle-mean estimation.
The labeled weighted deletion deck is defined here. -/
noncomputable def report (m v p x : ℝ) :=
  let d := p*(m-x)/(1-p)
  (m+d,(v-p*(x-m)^2)/(1-p)-d^2)

private theorem fit (m v p x d z : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (mean : (report m v p x).1 = m + d) (moment : (report m v p x).2 = z - d ^ 2) :
    v=(1-p)*(z+d^2*((1-p)/p)) ∧ p*x=p*m-(1-p)*d := by
  dsimp only [report] at mean moment
  have e := (div_eq_iff (sub_pos.mpr hp.2).ne').mp (add_left_cancel mean)
  rw [add_left_cancel mean] at moment
  have c := (div_eq_iff (sub_pos.mpr hp.2).ne').mp
    (by linarith only [moment] : (v-p*(x-m)^2)/(1-p)=z)
  constructor
  · field_simp [hp.1.ne']; linear_combination p*c+((1-p)*d+p*(m-x))*e
  · linear_combination -e

private theorem down (p P d z : ℝ) (lo : 0 < p) (hi : P < 1) (lt : p < P)
    (live : 0 < (1 - p) * (z + d ^ 2 * ((1 - p) / p))) :
    (1-P)*(z+d^2*((1-P)/P)) < (1-p)*(z+d^2*((1-p)/p)) := by
  have high : 0<z+d^2*((1-p)/p) := (mul_pos_iff_of_pos_left (sub_pos.mpr (lt.trans hi))).mp live
  have ratio : (1-P)/P≤(1-p)/p := (div_le_div_iff₀ (lo.trans lt) lo).mpr (by nlinarith only [lt])
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ratio (sq_nonneg d)) z) (sub_nonneg.mpr hi.le))
    (mul_lt_mul_of_pos_right (by linarith only [lt]) high)

/-- **One full mean and all deleted conditional mean–variance pairs identify weighted atoms.**
On a finite set of atoms, both weight vectors are positive, below one, and sum to one. The
overall reference variance is positive (equivalently the scores are not all equal). Agreement of
the full mean and all labeled deletion readings determines every weight and score; neither the
full variance nor any omitted weight is observed. At constant scores all deletion readings agree
for any two interior weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a bounded oracle mean. The
missing-variance inverse uses only named deletion summaries, and its constant-score obstruction
is derived here. -/
theorem identify {I : Type*} [Fintype I] (p P x X : I → ℝ)
    (mass : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1)
    (pos : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ P i ∈ Set.Ioo (0 : ℝ) 1) :
    let m := ∑ i,p i*x i; let M := ∑ i,P i*X i
    let v := ∑ i,p i*(x i-m)^2; let V := ∑ i,P i*(X i-M)^2
    (0<v → ((m=M ∧ ∀ i,report m v (p i) (x i)=report M V (P i) (X i)) ↔ p=P ∧ x=X)) ∧
      ∀ y a b : ℝ,report y 0 a y=report y 0 b y := by
  intro m M v V; constructor
  · intro pv; constructor
    · rintro ⟨mm,obs⟩
      let d := fun i ↦ p i*(m-x i)/(1-p i); let z := fun i ↦ (v-p i*(x i-m)^2)/(1-p i)
      have left i := fit m v (p i) (x i) (d i) (z i) (pos i).1 rfl rfl
      have right i := fit m V (P i) (X i) (d i) (z i) (pos i).2
        (by rw [←mm] at obs; exact congrArg Prod.fst (obs i).symm)
        (by rw [←mm] at obs; exact congrArg Prod.snd (obs i).symm)
      have order i (h : p i<P i) : V<v := by
        rw [(right i).1,(left i).1]; exact down _ _ _ _ (pos i).1.1 (pos i).2.2 h ((left i).1 ▸ pv)
      have order' i (h : P i<p i) : v<V := by
        have hpos : 0<z i+(d i)^2*((1-p i)/p i) :=
          (mul_pos_iff_of_pos_left (sub_pos.mpr (pos i).1.2)).mp ((left i).1 ▸ pv)
        have le : (1-p i)/p i≤(1-P i)/P i := (div_le_div_iff₀ (pos i).1.1 (pos i).2.1).mpr
          (by nlinarith only [h])
        have inc := mul_le_mul_of_nonneg_left le (sq_nonneg (d i))
        rw [(left i).1,(right i).1]; exact down _ _ _ _ (pos i).2.1 (pos i).1.2 h
          (mul_pos (sub_pos.mpr (pos i).2.2) (by linarith only [inc,hpos]))
      have pp : p=P := by
        rcases le_total v V with l|l
        · have h i : P i≤p i := le_of_not_gt (fun t ↦ l.not_gt (order i t))
          have zero : ∑ i,(p i-P i)=0 := by rw [sum_sub_distrib,mass.1,mass.2,sub_self]
          exact funext fun i ↦ sub_eq_zero.mp
            ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (h j))).mp zero i (mem_univ _))
        · have h i : p i≤P i := le_of_not_gt (fun t ↦ l.not_gt (order' i t))
          have zero : ∑ i,(P i-p i)=0 := by rw [sum_sub_distrib,mass.1,mass.2,sub_self]
          exact funext fun i ↦ (sub_eq_zero.mp
            ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (h j))).mp
              zero i (mem_univ _))).symm
      refine ⟨pp,?_⟩; funext i; have e := (right i).2; rw [←pp] at e
      exact mul_left_cancel₀ (pos i).1.1.ne' ((left i).2.trans e.symm)
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,fun _ ↦ rfl⟩
  · intro y a b; simp [report]

end MathlibExt.Probability.DeletedOracleVarianceRoot
