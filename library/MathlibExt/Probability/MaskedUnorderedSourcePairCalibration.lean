/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Source ambiguity under masked unordered pair measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independently sampled scores, p. 24; §6.2.1, independent label collisions, pp. 179–180.
Vadhan uses independent draws and collision probabilities. The graphical ambiguity and mass
constraint for a masked two-source experiment are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MaskedUnorderedSourcePairCalibration
open Finset Relation
variable {I : Type*} [Fintype I]

/-- **Cross-label observation without source order.** The sum combines the two ordered
assignments of the labels. For independent draws with probability laws `p` and `q`, it is
the probability of the unordered pair when `i ≠ j`. Repeated-label masses are supplied
separately, without doubling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independently sampled scores, p. 24; §6.2.1, independent label collisions, pp. 179–180.
Vadhan compares independent labels through collisions. Interchanging the two arrays
leaves this sum unchanged. -/
noncomputable def cross (p q : I → ℝ) (i j : I) := p i*q j+q i*p j

/-- **All compatible source orderings on an observation mask.** Start with two finite probability
laws. Independently draw one label from each law. At each label the pooled and repeated-label
masses are known. On a supplied mask, the unordered two-label masses are known as well. The
compatible pairs of laws are exactly the local swaps constant along every path of observed edges
between unequal-mass labels, subject to a single normalization for the first law. These paths use
only vertices where $p_i\ne q_i$. Nonnegativity and normalization of the second law then follow
automatically. Equal-mass labels impose no orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independently sampled scores, p. 24; §6.2.1, independent label collisions, pp. 179–180.
Vadhan computes independent collision masses. The partial observations, component orientations
and global mass test are proved here. -/
theorem characterize (p q : I → ℝ) (pp : ∀ i, 0 ≤ p i) (pq : ∀ i, 0 ≤ q i)
    (oneP : (∑ i, p i) = 1) (oneQ : (∑ i, q i) = 1) (E : I → I → Prop) (u v : I → ℝ) :
    let active := fun i j ↦ (E i j ∨ E j i) ∧ p i≠q i ∧ p j≠q j
    let fit := (∀ i,0≤u i ∧ 0≤v i) ∧ (∑ i,u i)=1 ∧ (∑ i,v i)=1 ∧
      (∀ i,u i+v i=p i+q i ∧ u i*v i=p i*q i) ∧ ∀ i j,E i j → cross u v i j=cross p q i j
    fit ↔ ∃ flip : I → Bool,(∀ i j,ReflTransGen active i j → flip i=flip j) ∧
      (∀ i,u i=if flip i then q i else p i) ∧
      (∀ i,v i=if flip i then p i else q i) ∧ (∑ i,u i)=1 := by
  classical
  intro active fit; constructor
  · rintro ⟨_,unit,_,rows,edges⟩; let f := fun i ↦ decide (u i≠p i)
    have choice i : u i=p i ∧ v i=q i ∨ u i=q i ∧ v i=p i := by
      obtain ⟨s,m⟩ := rows i; have z : (u i-p i)*(u i-q i)=0 := by linear_combination u i*s-m
      rcases mul_eq_zero.mp z with z|z
      · exact Or.inl ⟨sub_eq_zero.mp z,by linear_combination s-z⟩
      · exact Or.inr ⟨sub_eq_zero.mp z,by linear_combination s-z⟩
    have assign i : u i=(if f i then q i else p i) ∧ v i=(if f i then p i else q i) := by
      rcases choice i with a|a <;> simp_all [f]
    have edge {i j} (h : active i j) : f i=f j := by
      obtain ⟨test,ni,nj⟩ := h
      have obs : cross u v i j=cross p q i j := by
        rcases test with h|h; · exact edges i j h
        simpa [cross,mul_comm,add_comm] using edges j i h
      rw [cross,cross,(assign i).1,(assign i).2,(assign j).1,(assign j).2] at obs
      cases a : f i <;> cases b : f j <;> simp_all only [Bool.false_eq_true,ite_false,ite_true]
      all_goals exfalso; apply (mul_ne_zero (sub_ne_zero.mpr ni) (sub_ne_zero.mpr nj)); nlinarith
    refine ⟨f,?_,fun i ↦ (assign i).1,fun i ↦ (assign i).2,unit⟩
    intro i j path; induction path with
    | refl => rfl
    | tail path h ih => exact ih.trans (edge h)
  · rintro ⟨f,paths,hu,hv,unit⟩
    have localLaw i : u i+v i=p i+q i ∧ u i*v i=p i*q i := by
      rw [hu,hv]; cases f i <;> simp [add_comm,mul_comm]
    have norm := sum_congr (s₁ := univ) rfl (fun i _ ↦ (localLaw i).1)
    rw [sum_add_distrib,sum_add_distrib,oneP,oneQ,unit] at norm
    refine ⟨fun i ↦ ?_,unit,by linarith only [norm],localLaw,?_⟩
    · rw [hu,hv]; cases f i <;> simp [pp,pq]
    · intro i j test
      by_cases ni : p i=q i; · rw [cross,cross,hu i,hv i,hu j,hv j,ni]; cases f j <;> simp; ring
      by_cases nj : p j=q j; · rw [cross,cross,hu i,hv i,hu j,hv j,nj]; cases f i <;> simp; ring
      have eq := paths i j (.single ⟨Or.inl test,ni,nj⟩); rw [cross,cross,hu i,hv i,hu j,hv j,eq]
      cases f j <;> simp [add_comm]

end MathlibExt.Probability.MaskedUnorderedSourcePairCalibration
