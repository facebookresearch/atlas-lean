/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The uniquely missing label in consecutive occupancy panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan samples with independent repetitions. The omission
profiles and their inverse under label-dependent recording are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneMissingLabelBatchCalibration
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Two short occupancy weights for a named missing label.** Within each panel draw
independently from the same law $p$, recording with efficiency depending only on the missing
label. In the shorter panel,
every other label occurs once. In the longer panel one other label occurs twice, so its
probability contributes one extra factor. Within each panel the number of orders does not
depend on which label is missing or repeated, so those common factors are omitted.
Both weights include the missing label's positive reporting efficiency.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan draws independent samples. The consecutive
occupancy weights with private reporting efficiencies are defined here. -/
noncomputable def weights (p e : I → ℝ) (i : I) :=
  let w := e i*∏ j ∈ univ.erase i,p j
  (w,∑ j ∈ univ.erase i,w*p j)

/-- **Missing-label histograms separate the source from the recording efficiencies.**
On a finite alphabet with at least two labels, all source masses and efficiencies are
positive and the source sums to one. For two such experiments, let each histogram have
an arbitrary positive relative scale. They are proportional at both panel lengths if and
only if the two scales coincide, the source laws agree, and all efficiencies change by
that common factor. Thus separate normalization of the panels retains the law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan uses independent sampling. The identification
criterion for uniquely missing labels in the two short panels is proved here. -/
theorem identify (p q e f : I → ℝ) (many : 2 ≤ Fintype.card I)
    (pPos : ∀ i, 0 < p i) (ePos : ∀ i, 0 < e i) (ps : ∑ i, p i = 1) (qs : ∑ i, q i = 1)
    (a b : ℝ) (ha : 0 < a) :
    (∀ i,(weights q f i).1=a*(weights p e i).1 ∧ (weights q f i).2=b*(weights p e i).2) ↔
      a=b ∧ q=p ∧ ∀ i,f i=a*e i := by
  have second (u v : I → ℝ) (us : ∑ i,u i=1) i : (weights u v i).2=(weights u v i).1*(1-u i) := by
    dsimp only [weights]; rw [← mul_sum]; have h := sum_erase_add univ u (mem_univ i)
    rw [us] at h; congr 1; linarith only [h]
  constructor
  · intro h
    have rel i : a*(1-q i)=b*(1-p i) := by
      apply mul_right_cancel₀ (show (weights p e i).1≠0 from
        (mul_pos (ePos i) (prod_pos fun j _ ↦ pPos j)).ne')
      have t := (h i).2; rw [second _ _ qs,second _ _ ps,(h i).1] at t; linear_combination t
    have tot := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦ rel i)
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,ps,qs] at tot
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at tot
    have positive : (1:ℝ) < Fintype.card I := by exact_mod_cast (by omega : 1 < Fintype.card I)
    have ab : a=b := mul_right_cancel₀ (sub_ne_zero.mpr positive.ne') tot
    subst b
    have qp : q=p := funext fun i ↦ by have t := mul_left_cancel₀ ha.ne' (rel i); linarith
    subst q; refine ⟨rfl,rfl,?_⟩; intro i
    apply mul_right_cancel₀ (prod_pos (s := univ.erase i) (fun j _ ↦ pPos j)).ne'
    change f i*(∏ j ∈ univ.erase i,p j)=_; simpa only [weights,mul_assoc] using (h i).1
  · rintro ⟨ab,qp,eff⟩ i; subst b; subst q
    have base : (weights p f i).1=a*(weights p e i).1 := by
      dsimp only [weights]; rw [eff,mul_assoc]
    exact ⟨base,by rw [second _ _ ps,second _ _ ps,base,mul_assoc]⟩

end MathlibExt.Probability.OneMissingLabelBatchCalibration
