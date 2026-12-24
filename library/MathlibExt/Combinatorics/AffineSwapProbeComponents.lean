/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Affine identity audits by coordinate transpositions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14. Vadhan tests polynomial identities by evaluation.
The restricted transposition design and complete description of its blind directions are proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineSwapProbeComponents
open Finset
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- **Affine measurement at a chosen input.** Each coordinate contributes its
coefficient times the corresponding input value, in addition to a single intercept.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14. Vadhan studies evaluation as a test of polynomial
identities. This readout is restricted to affine forms over a field. -/
def score (c : F) (a x : I → F) := c+∑ i,a i*x i

/-- **Blind directions of a restricted swap audit.** Query the baseline and selected
coordinate exchanges. Agreement of two affine forms holds exactly when their baseline
scores agree and their coefficient differences are constant along every informative path:
an exchange is informative when its endpoints carry unequal baseline values. In the
connected case, every blind perturbation adds a single constant to all coefficients and
subtracts that constant times the baseline coordinate sum from the intercept. The field
characteristic is unrestricted; a baseline with repeated coordinates is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14. Vadhan treats polynomial identity testing by
evaluation. The null directions of the restricted transposition probes are proved here. -/
theorem characterize (x a b : I → F) (c d : F) (E : I → I → Prop) :
    let edge := fun i j ↦ (E i j ∨ E j i) ∧ x i≠x j
    let ok := score c a x=score d b x ∧
      ∀ i j,E i j → score c a (x ∘ Equiv.swap i j)=score d b (x ∘ Equiv.swap i j)
    (∀ i j,score c a (x ∘ Equiv.swap i j)-score c a x=(a i-a j)*(x j-x i)) ∧
      (ok ↔ score c a x=score d b x ∧ ∀ i j,Relation.ReflTransGen edge i j → a i-b i=a j-b j) ∧
      ∀ o,(∀ j,Relation.ReflTransGen edge o j) →
        (ok ↔ ∃ t : F,(∀ j,a j=b j+t) ∧ c=d-t*(∑ j,x j)) := by
  classical
  intro edge ok
  have delta (k : F) (u : I → F) i j :
      score k u (x ∘ Equiv.swap i j)-score k u x=(u i-u j)*(x j-x i) := by
    by_cases eq : i=j; · subst j; simp [score]
    dsimp [score,Function.comp_def]; rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
    have part (h : I) (hh : h≠i) (hj : h≠j) : u h*x (Equiv.swap i j h)-u h*x h=0 := by
      rw [Equiv.swap_apply_of_ne_of_ne hh hj,sub_self]
    let f := fun h ↦ u h*x (Equiv.swap i j h)-u h*x h
    change (∑ h,f h)=_
    rw [← sum_erase_add univ f (mem_univ i),
      ← sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨Ne.symm eq,mem_univ j⟩)]
    have z : (∑ h ∈ (univ.erase i).erase j,f h)=0 := sum_eq_zero fun h hh ↦
      part h (mem_erase.mp (mem_erase.mp hh).2).1 (mem_erase.mp hh).1
    rw [z]; dsimp only [f]; simp only [Equiv.swap_apply_left,Equiv.swap_apply_right]; ring
  have direct i j (h : E i j) (ne : x i≠x j) (audit : ok) : a i-b i=a j-b j := by
    have t := audit.2 i j h
    have z : ((a i-a j)-(b i-b j))*(x j-x i)=0 := by
      linear_combination -(delta c a i j)+(delta d b i j)+t-audit.1
    have := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (Ne.symm ne)); linear_combination this
  have iffAll : ok ↔ score c a x=score d b x ∧
      ∀ i j,Relation.ReflTransGen edge i j → a i-b i=a j-b j := by
    constructor
    · intro h; refine ⟨h.1,?_⟩; intro i j path; induction path with
      | refl => rfl
      | @tail k j _ e ih =>
        rcases e.1 with f|r
        · exact ih.trans (direct _ _ f e.2 h)
        · exact ih.trans (direct _ _ r (Ne.symm e.2) h).symm
    · rintro ⟨base,all⟩; refine ⟨base,?_⟩; intro i j h; by_cases same : x i=x j
      · have l := delta c a i j; have r := delta d b i j
        rw [same,sub_self,mul_zero] at l r; linear_combination l-r+base
      · have e := all i j (.single (show edge i j from ⟨Or.inl h,same⟩))
        have v : a i-a j=b i-b j := by linear_combination e
        have l := delta c a i j; rw [v] at l; linear_combination l-(delta d b i j)+base
  refine ⟨delta c a,iffAll,?_⟩; intro o reach
  constructor
  · intro h; let t := a o-b o; have shift j : a j=b j+t := by
      have z := (iffAll.mp h).2 _ _ (reach j); dsimp [t]; linear_combination -z
    refine ⟨t,shift,?_⟩; have v := h.1; dsimp [score] at v
    simp_rw [shift,add_mul,sum_add_distrib,← mul_sum] at v; linear_combination v
  · rintro ⟨t,shift,off⟩; apply iffAll.mpr; constructor
    · dsimp [score]; simp_rw [shift,add_mul,sum_add_distrib,← mul_sum]; rw [off]; ring
    · intro i j _; rw [shift,shift]; ring

end MathlibExt.Combinatorics.AffineSwapProbeComponents
