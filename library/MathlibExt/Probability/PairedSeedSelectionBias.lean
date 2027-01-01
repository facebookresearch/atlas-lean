/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bias induced by comparing two averaging rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, averaging samplers and bounded tests, pp. 69–71. Vadhan tests averaging samplers with
bounded functions. This two-row selection rule and sharp event witness are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedSeedSelectionBias
open Finset
variable {S I : Type*} [Fintype S] [Fintype I]

/-- **Extra score from keeping the better of two sampler rows.** Compare the
larger reported score to choosing one of the two equally at random. Sum the weighted
uplifts. For nonnegative trial weights summing to one and a conditionally fair choice given
each trial, this is the upward bias caused by selection when the random choice is unbiased
for the target. No independence of the two candidate rows is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, averaging samplers and bounded tests, pp. 69–71. Vadhan tests finite averaging samplers
by bounded functions. This paired selection rule is defined here. -/
noncomputable def bias (w : S → ℝ) (A B : S → I → ℝ) (f : I → ℝ) :=
  ∑ s,w s*(max (∑ i,A s i*f i) (∑ i,B s i*f i)-((∑ i,A s i*f i)+(∑ i,B s i*f i))/2)

/-- **Trial signs and event tests give the same sharp selection bias.** For each
trial, sign the difference of its two rows according to a choice of orientation. Multiply each
signed difference by its trial weight, sum across trials, then sum the positive parts of the
coordinates. Maximizing this quantity over orientations equals twice the worst score uplift
over all tests in the unit
cube; one Boolean event attains it. The uplift vanishes for every test exactly when every
positive-weight trial presents identical rows. Nonnegative trial weights suffice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, averaging samplers and bounded tests, pp. 69–71. Vadhan uses bounded numerical tests on
sampler rows. The event and orientation witnesses and the zero-bias characterization are proved
here. -/
theorem sharp [DecidableEq I] (w : S → ℝ) (A B : S → I → ℝ) (nn : ∀ s, 0 ≤ w s) :
    let bit := fun H : Finset I ↦ fun i ↦ if i∈H then (1:ℝ) else 0
    let sign := fun (h : S → Bool) s ↦ if h s then (1:ℝ) else -1
    let col := fun h i ↦ ∑ s,w s*sign h s*(A s i-B s i)
    let value := fun h ↦ ∑ i,max 0 (col h i)
    ∃ h : S → Bool,∃ H : Finset I,2*bias w A B (bit H)=value h ∧
      (∀ g,value g ≤ value h) ∧ (∀ f,(∀ i,f i∈Set.Icc (0:ℝ) 1) → 2*bias w A B f ≤ value h) ∧
      (value h=0 ↔ ∀ s,0 < w s → A s=B s) := by
  classical
  intro bit sign col value
  let z := fun (f : I → ℝ) s ↦ ∑ i,(A s i-B s i)*f i
  let V := fun (g : S → Bool) (f : I → ℝ) ↦ ∑ s,w s*sign g s*z f s
  have absform f : 2*bias w A B f=∑ s,w s*|z f s| := by
    dsimp [bias]; rw [mul_sum]; apply sum_congr rfl; intro s _
    dsimp [z]; simp_rw [sub_mul,sum_sub_distrib]
    rcases le_total (∑ i,A s i*f i) (∑ i,B s i*f i) with l|l
    · rw [max_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]; ring
    · rw [max_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)]; ring
  have orient f : ∃ g,V g f=2*bias w A B f := by
    refine ⟨fun s ↦ decide (0 ≤ z f s),?_⟩; rw [absform]; apply sum_congr rfl; intro s _
    by_cases l : 0 ≤ z f s
    · simp [sign,l,abs_of_nonneg l]
    · simp [sign,l,abs_of_neg (lt_of_not_ge l)]
  have bound g f : V g f ≤ 2*bias w A B f := by
    rw [absform]; apply sum_le_sum; intro s _; rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (nn s)
    dsimp [sign]; split_ifs <;> simp [le_abs_self,neg_le_abs]
  have dual g f : V g f=∑ i,col g i*f i := by
    dsimp [V,z,col]; simp_rw [mul_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro s _; ring
  have best g f (ok : ∀ i,f i∈Set.Icc (0:ℝ) 1) : V g f ≤ value g := by
    rw [dual]; apply sum_le_sum; intro i _; rcases le_total 0 (col g i) with e|e
    · rw [max_eq_right e]; exact mul_le_of_le_one_right e (ok i).2
    · rw [max_eq_left e]; exact mul_nonpos_of_nonpos_of_nonneg e (ok i).1
  obtain ⟨h,_,great⟩ := exists_max_image (univ : Finset (S → Bool)) value univ_nonempty
  let H := univ.filter (fun i ↦ 0 ≤ col h i)
  have ok H i : bit H i∈Set.Icc (0:ℝ) 1 := by dsimp [bit]; split_ifs <;> norm_num
  have upper f (hf : ∀ i,f i∈Set.Icc (0:ℝ) 1) : 2*bias w A B f ≤ value h := by
    obtain ⟨g,e⟩ := orient f; exact e ▸ (best g f hf).trans (great g (mem_univ g))
  have atH : V h (bit H)=value h := by
    rw [dual]; apply sum_congr rfl; intro i _; by_cases l : 0 ≤ col h i
    · simp [H,bit,l]
    · simp [H,bit,l,max_eq_left (le_of_not_ge l)]
  have win := le_antisymm (upper _ (ok H)) (atH ▸ bound h (bit H))
  refine ⟨h,H,win,fun g ↦ great g (mem_univ g),upper,⟨?_,?_⟩⟩
  · intro zero s positive; funext i
    have zz := upper _ (ok {i}); rw [absform,zero] at zz
    have localLe := single_le_sum (s := univ)
      (fun j _ ↦ mul_nonneg (nn j) (abs_nonneg (z (bit {i}) j))) (mem_univ s)
    have eq : |z (bit {i}) s| ≤ 0 := by
      by_contra! gt; exact (mul_pos positive gt).not_ge (localLe.trans zz)
    have a := abs_eq_zero.mp (le_antisymm eq (abs_nonneg _))
    simpa [z,bit,mul_ite,sub_eq_zero] using a
  · intro eq; rw [← win,absform]; apply sum_eq_zero; intro s _
    rcases (nn s).eq_or_lt with z|p; · rw [← z,zero_mul]
    simp [z,eq s p]

end MathlibExt.Probability.PairedSeedSelectionBias
