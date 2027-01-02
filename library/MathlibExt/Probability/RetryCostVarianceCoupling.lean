/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cost and failure dependence under independent retries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided decisions and expected running time, pp. 19–21; §2.2.3, independent repetitions,
pp. 22–23. Vadhan discusses randomized running times and repeated trials. Assuming the first two
renewal identities for independent identically distributed cost and failure pairs, we solve for the
mean and variance and optimize at fixed failure mass.
-/

@[expose] public section
namespace MathlibExt.Probability.RetryCostVarianceCoupling
open Finset
variable {I : Type*} [Fintype I]

/-- **Cost paid on failure before a fresh attempt.** Sum the one-attempt costs
weighted by their masses and their conditional failure probabilities. This is an
unconditional mixed moment, not the mean cost conditional on failing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided decisions and expected running time, pp. 19–21; §2.2.3, independent
repetitions, pp. 22–23. Vadhan discusses expected running time and independent repetitions. This
quantity tracks cost-dependent failures within one attempt. -/
noncomputable def failedCost (p c f : I → ℝ) := ∑ i,p i*c i*f i

/-- **Exact retry variance and extremal cost-failure coupling.** Fix a normalized
positive finite cost law of positive mean and a marginal failure probability below one.
Attempts are independent across retries but the failure flag within an attempt may
depend on its cost. The first two renewal moment equations give the same mean for every
admissible coupling; variance differences are proportional to differences in the cost
paid on failures. A coupling that fails surely above a threshold and never below it
maximizes variance; reversing the rule minimizes it. Equality requires agreement off
the threshold layer, including when the layer contains several outcomes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided decisions and expected running time, pp. 19–21; §2.2.3, independent
repetitions, pp. 22–23. Vadhan distinguishes expected running time from decision error. The
variance response and extremal couplings for a repeated costed trial are proved here. -/
theorem rangeCost (p c : I → ℝ) (pp : ∀ i, 0 < p i) (tot : (∑ i, p i) = 1)
    (pos : 0 < ∑ i, p i * c i) (q : ℝ) (pq : q ∈ Set.Ico (0 : ℝ) 1) :
    let E := fun f : I → ℝ ↦ ∑ i,p i*f i; let μ := E c/(1-q)
    let V := fun f ↦ (E (fun i ↦ (c i)^2)+2*μ*failedCost p c f)/(1-q)-μ^2
    let valid := fun f ↦ (∀ i,f i ∈ Set.Icc (0:ℝ) 1) ∧ E f=q
    (∀ f m s,m=E c+q*m → s=E (fun i ↦ (c i)^2)+2*failedCost p c f*m+q*s → m=μ ∧ s-m^2=V f) ∧
      ∀ t t' f g,valid f → valid g →
        (∀ i,c i<t → g i=0) → (∀ i,t<c i → g i=1) →
          (∀ i,t'<c i → f i=0) → (∀ i,c i<t' → f i=1) →
            ∀ a,valid a → V f≤V a ∧ V a≤V g ∧
              (V a=V g ↔ ∀ i,c i≠t → a i=g i) ∧ (V a=V f ↔ ∀ i,c i≠t' → a i=f i) := by
  intro E μ V valid; have d : 0<1-q := sub_pos.mpr pq.2; have mp : 0<μ := div_pos pos d
  have mass : E (fun _ ↦ 1)=1 := by simpa [E] using tot
  have compare (a b : I → ℝ) : V a≤V b ↔ failedCost p c a≤failedCost p c b := by
    dsimp only [V]; rw [sub_le_sub_iff_right,div_le_div_iff_of_pos_right d,add_le_add_iff_left,
      mul_le_mul_iff_of_pos_left (by linarith : 0<2*μ)]
  have difference (a b : I → ℝ) (aa : E a=q) (bb : E b=q) t :
      failedCost p c b-failedCost p c a=∑ i,p i*((c i-t)*(b i-a i)) := by
    dsimp only [failedCost,E] at *
    have cell i : p i*((c i-t)*(b i-a i))=(p i*c i*b i-p i*c i*a i)-t*(p i*b i-p i*a i) := by ring
    simp_rw [cell,sum_sub_distrib,← mul_sum]; rw [sum_sub_distrib,aa,bb]; ring
  constructor
  · intro f m s mEq sEq; have em : m=μ := (eq_div_iff d.ne').mpr (by linarith only [mEq])
    refine ⟨em,?_⟩
    rw [em] at sEq ⊢; dsimp only [V]; congr 1; apply (eq_div_iff d.ne').mpr; linarith only [sEq]
  · intro t t' f g vf vg gl gh fh fl a va
    have bound (t : ℝ) (u v : I → ℝ) (vu : valid u) (vv : valid v)
        (sl : ∀ i,c i<t → v i≤u i) (sh : ∀ i,t<c i → u i≤v i) :
        V u≤V v ∧ (V u=V v ↔ ∀ i,c i≠t → u i=v i) := by
      have term i : 0≤p i*((c i-t)*(v i-u i)) := by
        apply mul_nonneg (pp i).le; rcases lt_trichotomy (c i) t with l|l|l
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l.le) (sub_nonpos.mpr (sl i l))
        · rw [l,sub_self,zero_mul]
        · exact mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr (sh i l))
      have diff := difference u v vu.2 vv.2 t
      have le : V u≤V v := (compare u v).mpr (by
        linarith [sum_nonneg (s := univ) (fun i _ ↦ term i)])
      refine ⟨le,?_⟩; constructor
      · intro eq i ne; have rev := (compare v u).mp eq.ge
        have van : (∑ i,p i*((c i-t)*(v i-u i)))=0 := by linarith [(compare u v).mp le]
        have each := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ term i)).mp van i (mem_univ _)
        have inner := (mul_eq_zero.mp each).resolve_left (pp i).ne'
        exact (sub_eq_zero.mp ((mul_eq_zero.mp inner).resolve_left (sub_ne_zero.mpr ne))).symm
      · intro eq; have van : (∑ i,p i*((c i-t)*(v i-u i)))=0 := by
          apply sum_eq_zero; intro i _; by_cases e : c i=t; · simp [e]
          simp [eq i e]
        apply le_antisymm le; apply (compare v u).mpr; linarith
    have max := bound t a g va vg (fun i h ↦ gl i h ▸ (va.1 i).1) (fun i h ↦ gh i h ▸ (va.1 i).2)
    have min := bound t' f a vf va (fun i h ↦ fl i h ▸ (va.1 i).2) (fun i h ↦ fh i h ▸ (va.1 i).1)
    exact ⟨min.1,max.1,max.2,by rw [eq_comm]; exact min.2.trans (by simp [eq_comm])⟩

end MathlibExt.Probability.RetryCostVarianceCoupling
