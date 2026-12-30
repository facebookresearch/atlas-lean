/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-leaf cut probes with one unprobed hub

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines the cut size of a graph. The partial weighted-cut
observations, hub meter and exceptional four-leaf cancellation are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.HiddenHubPairCutContrasts
open Finset

/-- **Weight of the cut whose shore consists of two distinct visible leaves.**
For leaf degrees $d_i$ the sum $d_i+d_j$ counts their internal edge twice. Degrees
include each leaf's edge to an extra unprobed hub. No observation is required on the
diagonal; weights may be signed for the comparison of measurement tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines the cut size via crossing edges. This two-leaf
weighted readout with a hidden hub is defined here. -/
def cut {I : Type*} (d : I → ℝ) (w : I → I → ℝ) (i j : I) := d i+d j-2*w i j

/-- **A hub-degree meter leaves precisely a zero-sum family of leaf potentials.**
For at least three labelled leaves, use symmetric zero-diagonal edge tables and one
hub-to-leaf weight for each leaf. The algebra also holds without symmetry.
Measure all two-leaf cuts and only the total degree
at the hub. In equal readings, twice each change in a leaf-pair weight is the sum of
two leaf potentials. Twice each change on a spoke is four minus the number of leaves
times the leaf potential. The potentials sum to zero. Thus four leaves are exceptional:
the individual spoke weights are then visible despite the missing hub probes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan discusses graph cuts. The hidden-hub ambiguity under
two-leaf measurements and its four-leaf cancellation are derived here. -/
theorem fibers {I : Type*} [Fintype I] (w v : I → I → ℝ) (a b : I → ℝ)
    (diag : ∀ i, w i i = 0 ∧ v i i = 0) (size : 3 ≤ Fintype.card I) :
    let d := fun i ↦ a i+∑ j,w i j; let D := fun i ↦ b i+∑ j,v i j
    let hubMatch := (∑ i,a i)=∑ i,b i
    let obs := hubMatch ∧ ∀ i j,i≠j → cut d w i j=cut D v i j
    let n : ℝ := Fintype.card I
    let gauge := ∃ u : I → ℝ,(∑ i,u i)=0 ∧ (∀ i,2*(b i-a i)=(4-n)*u i) ∧
      ∀ i j,i≠j → 2*(v i j-w i j)=u i+u j
    (obs ↔ gauge) ∧ (obs → n=4 → a=b) := by
  classical
  intro d D hubMatch obs n gauge
  have row (u : I → ℝ) (links : ∀ i j,i≠j → 2*(v i j-w i j)=u i+u j) i :
      2*(∑ j,(v i j-w i j))=(n-2)*u i+∑ j,u j := by
    have point j : 2*(v i j-w i j)=u i+u j-(if i=j then 2*u i else 0) := by
      by_cases h : i=j
      · subst j; rw [(diag i).1,(diag i).2]; simp; ring
      · rw [links i j h,ite_eq_right h,sub_zero]
    rw [mul_sum]; simp_rw [point]; rw [sum_sub_distrib,sum_add_distrib]
    simp [n]; ring
  have inv (h : obs) : gauge := by
    obtain ⟨hub,eq⟩ := h; let u := fun i ↦ D i-d i; let T := ∑ i,u i
    have links i j (ne : i≠j) : 2*(v i j-w i j)=u i+u j := by
      have z := eq i j ne; dsimp only [cut] at z; dsimp only [u]; linarith only [z]
    have spokes i : 2*(b i-a i)=(4-n)*u i-T := by
      have e := row u links i; rw [sum_sub_distrib] at e
      have z : u i=b i+(∑ j,v i j)-(a i+∑ j,w i j) := rfl
      change 2*(b i-a i)=(4-n)*u i-(∑ j,u j); linear_combination -e-2*z
    have sum := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦ spokes i)
    simp only [←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at sum
    change (∑ i,a i)=∑ i,b i at hub; rw [hub,sub_self,mul_zero] at sum
    have nz : (4-2*n)≠0 := by
      have hi : (3:ℝ)≤n := by dsimp only [n]; exact_mod_cast size
      linarith
    have zero : T=0 := by
      apply mul_left_cancel₀ nz; dsimp only [T,n] at *; linear_combination -sum
    exact ⟨u,zero,fun i ↦ by simpa [zero] using spokes i,links⟩
  refine ⟨⟨inv,?_⟩,?_⟩
  · rintro ⟨u,zero,spokes,links⟩
    have deg i : D i-d i=u i := by
      have e := row u links i; rw [zero,add_zero,sum_sub_distrib] at e
      dsimp only [D,d]; linear_combination (spokes i+e)/2
    constructor
    · have sum := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦ spokes i)
      simp only [←mul_sum,sum_sub_distrib,zero,mul_zero] at sum; dsimp only [hubMatch]; linarith
    · intro i j ne; dsimp only [cut]; linear_combination links i j ne-deg i-deg j
  · intro h four; obtain ⟨_,_,sp,_⟩ := inv h; funext i; have e := sp i; rw [four] at e; linarith

end MathlibExt.Combinatorics.HiddenHubPairCutContrasts
