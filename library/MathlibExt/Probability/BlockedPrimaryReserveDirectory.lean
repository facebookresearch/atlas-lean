/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Replacement through an unknown reserve directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address lookup, p. 67. Vadhan uses hash-address lookup. The rerouting experiment with
unknown primary and reserve laws is defined here.
-/

@[expose] public section
namespace MathlibExt.Probability.BlockedPrimaryReserveDirectory
open Finset

/-- **Output share of a surviving label when one primary address is blocked.**
For a blocked address $i$, send its original mass to a fresh reserve draw
conditioned not to name $i$. For $j$ different from $i$, the first summand
is its undisturbed primary mass and the second is its replacement traffic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address lookup, p. 67. Vadhan checks an address in a hashed directory. The primary and
conditional reserve routing rule is defined here. -/
noncomputable def share {I : Type*} (w q : I → ℝ) (i j : I) := w j+w i/(1-q i)*q j

/-- **Separated spill factors identify both laws; a flat deck can hide any reserve law.**
The directory is finite and has at least two named addresses. Both reserve
laws have all masses strictly between zero and one. Both primary laws and both
reserve laws sum to one. Outside each pair of distinct output columns assume
there are two rows with different reference spill factors $w_i/(1-q_i)$. Then
all the surviving output shares identify both laws. Without that separation,
for any interior normalized reserve law the primary masses proportional to its
complement give the same uniform shares on every surviving directory.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address lookup, p. 67. Vadhan considers lookup at named addresses. The inverse for an
unreported independent reserve and the uniform-survivor ambiguity are proved here. -/
theorem identify {I : Type*} [Fintype I] (w q W Q : I → ℝ) (a b : I) (ab : a ≠ b)
    (mass : (∑ i, w i) = 1 ∧ (∑ i, W i) = 1 ∧ (∑ i, q i) = 1 ∧ (∑ i, Q i) = 1)
    (live : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1 ∧ Q i ∈ Set.Ioo (0 : ℝ) 1) :
    let u := fun i ↦ w i/(1-q i)
    ((∀ j k,j≠k → ∃ i l,i≠j ∧ l≠j ∧ i≠k ∧ l≠k ∧ u i≠u l) →
      ((∀ i j,i≠j → share w q i j=share W Q i j) ↔ w=W ∧ q=Q)) ∧
      (let n : ℝ := Fintype.card I; let flat := fun i ↦ (1-q i)/(n-1)
       (∑ i,flat i)=1 ∧ (∀ i,0<flat i) ∧ ∀ i j,share flat q i j=1/(n-1)) := by
  classical
  intro u
  have n : (1:ℝ)<Fintype.card I := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr ⟨a,b,ab⟩
  constructor
  · intro sep; refine ⟨?_,by rintro ⟨rfl,rfl⟩; simp⟩; intro obs
    let U := fun i ↦ W i/(1-Q i)
    have row i j (ij : i≠j) : w j+u i*q j=W j+U i*Q j := obs i j ij
    have ratios j k : q j*Q k=q k*Q j := by
      by_cases same : j=k
      · rw [same]
      obtain ⟨i,l,ij,lj,ik,lk,ne⟩ := sep j k same
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination Q k*(row i j ij)-Q k*(row l j lj)-Q j*(row i k ik)+Q j*(row l k lk)
    have eq j : q j=Q j := by
      have e := sum_congr (s₁:=univ) rfl (fun k _ ↦ ratios j k)
      rwa [←mul_sum,←sum_mul,mass.2.2.1,mass.2.2.2,mul_one,one_mul] at e
    have reserve := funext eq; subst Q
    have many3 : ∀ i j : I,∃ k,i≠k ∧ j≠k := by
      intro i j; by_cases z : i=j
      · subst j; by_cases z : i=a
        · exact ⟨b,by simpa [z] using ab,by simpa [z] using ab⟩
        · exact ⟨a,z,z⟩
      · obtain ⟨k,_,ki,_,kj,_,_⟩ := sep i j z; exact ⟨k,Ne.symm ki,Ne.symm kj⟩
    have same i : U i-u i=U a-u a := by
      obtain ⟨j,ij,aj⟩ := many3 i a; apply mul_right_cancel₀ (live j).1.1.ne'
      linear_combination row a j aj-row i j ij
    have diff i : w i-W i=(U a-u a)*q i := by
      obtain ⟨j,ij,_⟩ := many3 i i; linear_combination row j i (Ne.symm ij)+q i*(same j)
    have s := sum_congr (s₁:=univ) rfl (fun i _ ↦ diff i)
    rw [sum_sub_distrib,mass.1,mass.2.1,←mul_sum,mass.2.2.1,mul_one,sub_self] at s
    exact ⟨funext fun i ↦ by have e := diff i; rw [←s,zero_mul] at e; exact sub_eq_zero.mp e,rfl⟩
  · intro N flat; have pos : 0<N-1 := sub_pos.mpr n
    refine ⟨?_,fun i ↦ div_pos (sub_pos.mpr (live i).1.2) pos,?_⟩
    · dsimp only [flat]; rw [←sum_div,sum_sub_distrib,mass.2.2.1]
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]; exact div_self pos.ne'
    · intro i j; dsimp only [share,flat]; field_simp [(sub_pos.mpr (live i).1.2).ne']; ring

end MathlibExt.Probability.BlockedPrimaryReserveDirectory
