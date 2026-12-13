/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Collision mass behind an unequal-only table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash collisions, p. 67. Vadhan considers collisions in assigning addresses. This
conditional two-law experiment, the minor criterion and its ambiguity example are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CensoredUnequalBucketMinors
open Finset

/-- **Symmetrized pair frequency at a known positive probability $z$ of unequal addresses.** Two
independent address laws are $p,q$. After an equal pair is discarded, assign the two
orders of every surviving unordered pair equal weight. Off the diagonal this is the
observed ordered table. Its algebraic diagonal extension is not an observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash collisions, p. 67. Vadhan discusses address collisions. The conditional
symmetrized table and its diagonal extension are defined here. -/
noncomputable def cell {I : Type*} (p q : I → ℝ) (z : ℝ) (i j : I) :=
  (p i*q j+q i*p j)/(2*z)

/-- **Off-diagonal minors recover the discarded mass, but three sites need not suffice.**
Each site's anchors specify two rows and two columns away from it, with disjoint row and column
sets and a nonzero observable minor. For normalized independent address laws on finitely many
sites with positive retention, the indicated ratios recover every diagonal collision mass
divided by retention. Their sum gives the missing normalization. With just three sites, two
strictly positive models have the same conditional off-diagonal entries yet different retention.
This statement does not identify the separate laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash collisions, p. 67. Vadhan uses collisions in static lookup. The
missing-diagonal reconstruction from unequal-only data and its three-site counterexample are
derived here. -/
theorem reconstruct {I : Type*} [Fintype I] (p q : I → ℝ) (z : ℝ) (pos : 0 < z)
    (norm : z = 1 - ∑ i, p i * q i) (r s u v : I → I)
    (H : I → I → ℝ) (read : ∀ i j, i ≠ j → H i j = cell p q z i j)
    (sep : ∀ i, i ≠ r i ∧ i ≠ s i ∧ i ≠ u i ∧ i ≠ v i ∧ r i ≠ u i ∧
      r i ≠ v i ∧ s i ≠ u i ∧ s i ≠ v i) :
    let det := fun i ↦ H (r i) (u i)*H (s i) (v i)-H (r i) (v i)*H (s i) (u i)
    let missing := fun i ↦ (H i (u i)*(H (s i) (v i)*H (r i) i-H (r i) (v i)*H (s i) i)+
      H i (v i)*(H (r i) (u i)*H (s i) i-H (s i) (u i)*H (r i) i))/det i
    ((∀ i,det i≠0) → (∀ i,missing i=p i*q i/z) ∧ z=1/(1+∑ i,missing i) ∧
      ∀ i,p i*q i=missing i/(1+∑ j,missing j)) ∧
      (let a : Fin 3 → ℝ := ![2/5,3/10,3/10]; let b : Fin 3 → ℝ := ![1/4,3/8,3/8]
       let f : Fin 3 → ℝ := fun _ ↦ 1/3
       let Z := 1-∑ i,(a i*b i); let W := 1-∑ i,(f i*f i)
       Z≠W ∧ ∀ i j,i≠j → cell a b Z i j=cell f f W i j) := by
  intro det missing; constructor
  · intro live; have diag i : missing i=p i*q i/z := by
      obtain ⟨a,b,c,d,e,f,g,h⟩ := sep i
      apply (div_eq_iff (live i)).mpr; dsimp only [det]; rw [read _ _ c,read _ _ h,read _ _ a.symm,
        read _ _ f,read _ _ b.symm,read _ _ d,read _ _ e,read _ _ g]
      dsimp [cell]; field_simp; ring
    have sum : ∑ i,missing i=(∑ i,(p i*q i))/z := by simp only [diag,sum_div]
    have eq : (1+∑ i,missing i)*z=1 := by
      rw [add_mul,one_mul,sum,div_mul_cancel₀ _ pos.ne']; linarith
    have nz : 1+∑ i,missing i≠0 := by intro n; rw [n,zero_mul] at eq; norm_num at eq
    have scale : z=1/(1+∑ i,missing i) := (eq_div_iff nz).mpr
      (by simpa only [mul_comm z] using eq)
    refine ⟨diag,scale,?_⟩; intro i; rw [div_eq_mul_one_div,←scale,diag,div_mul_cancel₀ _ pos.ne']
  · dsimp only; constructor
    · norm_num [Fin.sum_univ_succ]
    · intro i j ne; fin_cases i <;> fin_cases j <;>
        first | contradiction | norm_num [cell,Fin.sum_univ_succ]

end MathlibExt.Combinatorics.CensoredUnequalBucketMinors
