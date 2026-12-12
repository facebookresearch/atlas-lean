/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A hidden one-or-two-step observation clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices and walk powers, pp. 35–37. Vadhan uses transition matrices and their
powers for finite walks. The mixed clock, quantitative inverse and two-state aliases are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.HiddenShortLagKernelStability
open Finset Matrix
variable {I : Type*} [Fintype I]

/-- **One-or-two-step readout.** For a row-stochastic $P$ and $0\le a\le1$, choose the lag
independently of the walk conditional on its start; with probability $a$ report the endpoint after
one step, and otherwise take two steps. The elapsed number of steps is not part of the
observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices and walk powers, pp. 35–37. Vadhan uses powers of a transition matrix
to describe a walk. The hidden random lag is defined here. -/
noncomputable def readout (a : ℝ) (P : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j ↦ a*P i j+(1-a)*(P*P) i j

/-- **Stable recovery above the two-thirds short-lag threshold.** Let $0≤a≤1$. For nonempty finite
row-stochastic nonnegative kernels, measure table error by the largest row sum of absolute
entrywise differences. The error between readouts is at least $3a-2$ times the original error.
Thus a one-step probability greater than two thirds identifies the original kernel, with no
stationarity assumption. For $0≤a<2/3$ there are distinct symmetric two-state stochastic
kernels with identical readouts. No claim at equality is needed for the strict stability bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices and walk powers, pp. 35–37. Vadhan describes walk transition matrices
and their powers. The mixed-lag stability bound and below-threshold obstruction are proved here.
-/
theorem threshold [Nonempty I] (a : ℝ) (unit : a ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Matrix I I ℝ) (pn : ∀ i j, 0 ≤ P i j) (qn : ∀ i j, 0 ≤ Q i j)
    (pr : ∀ i, (∑ j, P i j) = 1) (qr : ∀ i, (∑ j, Q i j) = 1) :
    let gap := fun (M N : Matrix I I ℝ) ↦ univ.sup' univ_nonempty (fun i ↦ ∑ j,|M i j-N i j|)
    (3*a-2)*gap P Q≤gap (readout a P) (readout a Q) ∧
      (2<3*a → (readout a P=readout a Q ↔ P=Q)) ∧
      (3*a<2 → ∃ x y : ℝ,x∈Set.Icc (0:ℝ) 1 ∧ y∈Set.Icc (0:ℝ) 1 ∧ x≠y ∧
        let K := fun (r : ℝ) (i j : Bool) ↦ if i=j then 1-r else r
        readout a (K x)=readout a (K y)) := by
  classical
  intro gap; let D := P-Q; let B := gap P Q
  have row i : (∑ j,|D i j|)≤B := le_sup' (fun i ↦ ∑ j,|P i j-Q i j|) (mem_univ i)
  have each i : (∑ j,|(P*P) i j-(Q*Q) i j|)≤2*B := by
    have ident : P*P-Q*Q=P*D+D*Q := by dsimp [D]; noncomm_ring
    have e j : |(P*P) i j-(Q*Q) i j|≤(∑ k,P i k* |D k j|)+∑ k,|D i k| * Q k j := by
      change |(P*P-Q*Q) i j|≤_; rw [ident]; apply (abs_add_le ..).trans
      apply add_le_add
      · exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl
          (fun k _ ↦ by rw [abs_mul,abs_of_nonneg (pn i k)]))
      · exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl
          (fun k _ ↦ by rw [abs_mul,abs_of_nonneg (qn k j)]))
    have h := sum_le_sum (s := univ) (fun j _ ↦ e j)
    rw [sum_add_distrib,sum_comm (f := fun j k ↦ P i k* |D k j|),
      sum_comm (f := fun j k ↦ |D i k| * Q k j)] at h
    simp_rw [← mul_sum,qr,mul_one] at h
    have v := sum_le_sum (s := univ) (fun k _ ↦ mul_le_mul_of_nonneg_left (row k) (pn i k))
    rw [← sum_mul,pr,one_mul] at v; linarith only [row i,h,v]
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ ∑ j,|P i j-Q i j|)
  have l j : a* |D i j|≤|readout a P i j-readout a Q i j|+(1-a)* |(P*P) i j-(Q*Q) i j| := by
    have e : a*(D i j)=(readout a P i j-readout a Q i j)-(1-a)*((P*P) i j-(Q*Q) i j) := by
      dsimp [D,readout]; ring
    calc a* |D i j| = |a*(D i j)| := by rw [abs_mul,abs_of_nonneg unit.1]
         _ ≤ _ := by
           rw [e]; have h := abs_sub (readout a P i j-readout a Q i j) ((1-a)*((P*P) i j-(Q*Q) i j))
           simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr unit.2)] using h
  have s := sum_le_sum (s := univ) (fun j _ ↦ l j); simp_rw [sum_add_distrib,← mul_sum] at s
  have m : B=∑ j,|D i j| := eq
  have ob := le_sup' (fun i ↦ ∑ j,|readout a P i j-readout a Q i j|) (mem_univ i)
  change _≤gap (readout a P) (readout a Q) at ob
  rw [← m] at s; have lo : (3*a-2)*B≤gap (readout a P) (readout a Q) := by
    linarith only [s,ob,mul_le_mul_of_nonneg_left (each i) (sub_nonneg.mpr unit.2)]
  refine ⟨lo,?_,?_⟩
  · intro big; constructor; swap; · rintro rfl; rfl
    intro same; rw [same] at lo; have ez : gap (readout a Q) (readout a Q)=0 := by simp [gap]
    rw [ez] at lo; have bz := nonpos_of_mul_nonpos_right lo (by linarith : 0<3*a-2)
    ext k j; have h := (single_le_sum (f := fun j ↦ |D k j|)
      (fun j _ ↦ abs_nonneg _) (mem_univ j)).trans (row k)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.trans bz))
  · intro sm; let y := a/(2*(1-a)); have den : 0<2*(1-a) := by linarith
    have yl : y<1 := (div_lt_one den).mpr (by linarith)
    refine ⟨1,y,by simp,⟨div_nonneg unit.1 den.le,yl.le⟩,yl.ne.symm,?_⟩
    let K : ℝ → Matrix Bool Bool ℝ := fun r i j ↦ if i=j then 1-r else r
    change readout a (K 1)=readout a (K y); ext i j
    change a*K 1 i j+(1-a)*(∑ k,K 1 i k*K 1 k j)=a*K y i j+(1-a)*(∑ k,K y i k*K y k j)
    cases i <;> cases j <;> simp [K,y] <;>
      field_simp [show 1-a≠0 by linarith] <;> ring

end MathlibExt.Probability.HiddenShortLagKernelStability
