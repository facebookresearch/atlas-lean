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
# Recovering a binary migration from local collision changes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing and collisions, pp. 66–67. Vadhan uses collisions in a fixed directory. The
two-bucket migration probes and their inverse up to reversing both bucket signs are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BinaryDirectoryMigrationProbes
open Finset

/-- **Change in a two-bucket collision score under selected migrations.** Use the old
load imbalance $b$ and a signed change $d_i$ for each key. For unit keys the changes are
zero or signed two; the squared imbalance changes by four times the change in unordered
colliding pairs when the total load stays fixed. A common unobserved baseline drops out.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing and collisions, pp. 66–67. Vadhan counts collisions in a static hash
table. The selected binary migrations and their imbalance score are defined here. -/
def change {I : Type*} (b : ℝ) (d : I → ℝ) (S : Finset I) := (b+∑ i ∈ S,d i)^2-b^2

/-- **Singleton and doubleton migrations reveal all signed moves up to reversing the buckets.**
With three distinct nonzero reference changes, observe the change of squared imbalance for
every singleton and pair of named keys. Two parameter tables agree on these observations
exactly when their original imbalances and all their signed changes agree or are negated
together. Consequently every larger intervention has the same score. The algebraic
criterion permits signed real changes and does not require equal-size keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing and collisions, pp. 66–67. Vadhan investigates colliding bucket addresses.
This recovery from at most two simultaneous switches is proved here. -/
theorem identify {I : Type*} (b c : ℝ) (p q : I → ℝ) (i j k : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (nz : p i ≠ 0 ∧ p j ≠ 0 ∧ p k ≠ 0) :
    let obs := fun S ↦ change b p S=change c q S
    ((∀ S : Finset I,S.card ≤ 2 → obs S) ↔ (b=c ∧ p=q) ∨ (b= -c ∧ ∀ l,p l= -q l)) ∧
      ((∀ S : Finset I,S.card ≤ 2 → obs S) → ∀ S,obs S) := by
  classical
  intro obs
  have all (h : (b=c ∧ p=q) ∨ (b= -c ∧ ∀ l,p l= -q l)) S : obs S := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,eq⟩; · rfl
    dsimp [obs,change]; simp_rw [eq]; rw [sum_neg_distrib]; ring
  have inv (h : ∀ S : Finset I,S.card ≤ 2 → obs S) : (b=c ∧ p=q) ∨ (b= -c ∧ ∀ l,p l= -q l) := by
    have single a : (b+p a)^2-b^2=(c+q a)^2-c^2 := by simpa [obs,change] using h {a} (by simp)
    have pairs a z (az : a≠z) : p a*p z=q a*q z := by
      have sz : ({a,z} : Finset I).card ≤ 2 := (card_insert_le ..).trans (by simp)
      have e := h {a,z} sz; simp [obs,change,az] at e
      linear_combination (e-single a-single z)/2
    have u := pairs i j ij; have v := pairs i k ik; have w := pairs j k jk
    have sq : (p i)^2=(q i)^2 := by
      apply mul_right_cancel₀ (mul_ne_zero nz.2.1 nz.2.2)
      linear_combination p i*p k*u+q i*q j*v-(q i)^2*w
    have diff : (p i-q i)*(p i+q i)=0 := by linear_combination sq
    rcases mul_eq_zero.mp diff with z|z
    · have e := sub_eq_zero.mp z; have eq : p=q := by
        funext l; by_cases il : i=l; · simpa [il] using e
        apply mul_left_cancel₀ nz.1; simpa [← e] using pairs i l il
      left; refine ⟨?_,eq⟩; have s := single i; rw [← e] at s
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) nz.1); linear_combination s
    · have e : q i= -p i := by linarith only [z]
      right; have eq l : p l= -q l := by
        by_cases il : i=l; · rw [← il,e,neg_neg]
        apply mul_left_cancel₀ nz.1; have s := pairs i l il; rw [e] at s; linear_combination s
      refine ⟨?_,eq⟩; have s := single i; rw [e] at s
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) nz.1); linear_combination s
  exact ⟨⟨inv,fun h S _ ↦ all h S⟩,fun h ↦ all (inv h)⟩

end MathlibExt.Combinatorics.BinaryDirectoryMigrationProbes
