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
# Conditional label laws under serial and parallel selection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25; §6.1.2, finite sources, pp. 171–173. Vadhan
discusses finite sampling and source masses. The three gating experiments and calibration without
raw acceptance counts are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SerialParallelGatePopulationCalibration
open Finset
variable {I : Type*} [Fintype I]

/- **Conditional label histogram under a pass rule.** A label of mass $p_i$
passes with chance $g_i$. Only the proportions of labels among accepted trials are kept.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25; §6.1.2, finite sources, pp. 171–173. Vadhan
studies independent samples and finite masses. This normalized gate experiment is defined here.
-/

/-- **Serial and parallel gates separate source mass from label acceptance.**
Assume normalized strictly positive source masses and individual pass probabilities in
$(0,1]$. Repeating an independent gate on the same label and requiring both passes, together
with one ordinary pass, identifies the source and all pass ratios. A constant rescaling of
the pass probabilities cannot be detected by these first two experiments. Adding the law
conditional on at least one of the two passes identifies the scale unless the gate is
constant across labels, in which case every admissible common scale is invisible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25; §6.1.2, finite sources, pp. 171–173. Vadhan
considers independent finite observations. The three conditional experiments and their exact
scale exception are proved here. -/
theorem classify (p q r s : I → ℝ) (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1)
    (hs : ∀ i, s i ∈ Set.Ioc (0 : ℝ) 1) :
    let hist := fun (p g : I → ℝ) (i : I) ↦ p i*g i/(∑ j,p j*g j)
    let two := fun t : I → ℝ ↦ fun i ↦ (t i)^2
    let either := fun t : I → ℝ ↦ fun i ↦ t i*(2-t i)
    let base := hist p r=hist q s ∧ hist p (two r)=hist q (two s)
    (base ↔ p=q ∧ ∃ a : ℝ,0 < a ∧ ∀ i,s i=a*r i) ∧
      (base → (hist p (either r)=hist q (either s) ↔ r=s ∨ ∀ i j,r i=r j)) := by
  classical
  intro hist two either base
  have non : (univ : Finset I).Nonempty := by by_contra! e; rw [e,sum_empty] at sp; norm_num at sp
  have prop (a b : I → ℝ) (pa : ∀ i,0 < a i) (pb : ∀ i,0 < b i) :
      (∀ i,a i/(∑ j,a j)=b i/(∑ j,b j)) ↔ ∃ c : ℝ,0 < c ∧ ∀ i,b i=c*a i := by
    have A := sum_pos (fun i _ ↦ pa i) non; have B := sum_pos (fun i _ ↦ pb i) non
    constructor
    · intro h; refine ⟨_,div_pos B A,?_⟩; intro i; have eq := (div_eq_div_iff A.ne' B.ne').mp (h i)
      field_simp [A.ne']; linarith only [eq]
    · rintro ⟨c,pc,eq⟩ i; simp_rw [eq,← mul_sum]; field_simp [pc.ne',A.ne']
  have cv (a b f g : I → ℝ) (pa : ∀ i,0 < a i*f i) (pb : ∀ i,0 < b i*g i) :
      hist a f=hist b g ↔ ∃ c : ℝ,0 < c ∧ ∀ i,b i*g i=c*(a i*f i) := by
    dsimp only [hist]; rw [funext_iff]; exact prop _ _ pa pb
  have one := cv p q r s (fun i ↦ mul_pos (hp i) (hr i).1) (fun i ↦ mul_pos (hq i) (hs i).1)
  have quad := cv p q (two r) (two s) (fun i ↦ mul_pos (hp i) (sq_pos_of_pos (hr i).1))
    (fun i ↦ mul_pos (hq i) (sq_pos_of_pos (hs i).1))
  have first : base ↔ p=q ∧ ∃ a : ℝ,0 < a ∧ ∀ i,s i=a*r i := by
    change (_ ∧ _) ↔ _; rw [one,quad]; constructor
    · rintro ⟨⟨c,pc,C⟩,b,pb,B⟩; have ratio i : s i=(b/c)*r i := by
        have v : c*s i=b*r i := by
          apply mul_left_cancel₀ (mul_pos (hp i) (hr i).1).ne'
          dsimp only [two] at B; linear_combination B i-s i*C i
        field_simp [pc.ne']; linarith only [v]
      have scale i : q i=(c/(b/c))*p i := by
        have e := C i; rw [ratio] at e
        have v : q i*(b/c)=c*p i := by
          apply mul_right_cancel₀ (hr i).1.ne'; linear_combination e
        field_simp [pc.ne',pb.ne'] at v ⊢; linarith only [v]
      have sums := sum_congr (s₁ := univ) rfl (fun i _ ↦ scale i)
      rw [← mul_sum,sp,sq,mul_one] at sums
      exact ⟨funext (fun i ↦ by rw [scale,← sums,one_mul]),_,div_pos pb pc,ratio⟩
    · rintro ⟨rfl,a,pa,eq⟩; refine ⟨⟨a,pa,?_⟩,a^2,sq_pos_of_pos pa,?_⟩ <;> intro i
      · rw [eq]; ring
      · dsimp only [two]; rw [eq]; ring
  refine ⟨first,?_⟩; intro base0; obtain ⟨rfl,a,pa,scale⟩ := first.mp base0
  have positive (g : I → ℝ) (pg : ∀ i,g i∈Set.Ioc (0:ℝ) 1) i : 0 < p i*either g i :=
    mul_pos (hp i) (mul_pos (pg i).1 (by linarith only [(pg i).2]))
  rw [cv p p _ _ (positive _ hr) (positive _ hs)]; constructor
  · rintro ⟨c,pc,h⟩; by_cases eq : a=1
    · left; funext i; simp [scale,eq]
    · right; have localE i : a*(2-a*r i)=c*(2-r i) := by
        apply mul_left_cancel₀ (mul_pos (hp i) (hr i).1).ne'
        have e := h i; dsimp only [either] at e; rw [scale] at e; linear_combination e
      have nz : c-a^2≠0 := by
        intro z; obtain ⟨i,_⟩ := non; have e := localE i; rw [sub_eq_zero.mp z] at e
        apply eq; have z : a*(a-1)=0 := by linear_combination -e/2
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pa.ne')
      intro i j; apply mul_left_cancel₀ nz; linear_combination localE i-localE j
  · rintro (rfl|flat)
    · exact ⟨1,one_pos,fun i ↦ by ring⟩
    · obtain ⟨i,_⟩ := non
      have ep : 0 < either r i := (mul_pos_iff_of_pos_left (hp i)).mp (positive _ hr i)
      have fp : 0 < either s i := (mul_pos_iff_of_pos_left (hp i)).mp (positive _ hs i)
      refine ⟨either s i/either r i,div_pos fp ep,?_⟩; intro j
      have eq : either r j=either r i := by dsimp [either]; rw [flat j i]
      have eq' : either s j=either s i := by dsimp [either]; rw [scale,scale,flat j i]
      rw [eq,eq']; field_simp [ep.ne']

end MathlibExt.Probability.SerialParallelGatePopulationCalibration
