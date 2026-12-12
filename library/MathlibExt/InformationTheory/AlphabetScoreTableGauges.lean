/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Reconstruction from all alphabet relabelling scores and both margins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, q-ary words and coordinate disagreements, pp. 132–134. Vadhan defines q-ary words and
substitution distance. The information content of the whole family of relabelling scores is
investigated here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AlphabetScoreTableGauges
open Finset
variable {A : Type*} [Fintype A]

/-- **Permutation agreement score.** For each old letter add the joint table entry
at its new name. For counts of aligned letter pairs this is the number of agreements
after applying one global alphabet permutation to the first word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, q-ary words and coordinate disagreements, pp. 132–134. Vadhan describes q-ary words and
coordinate disagreements. All relabellings are probes of the same joint letter table here. -/
noncomputable def score (M : A → A → ℝ) (σ : Equiv.Perm A) := ∑ i,M i (σ i)

/-- **The invisible part of an alphabet score table.** On a finite nonempty
alphabet fix an anchor letter. The permutation agreement scores of two tables differ by
a common offset exactly when their entrywise difference splits into a row term plus a
column term. With equal row margins and equal column margins the two tables must then
coincide. The statement allows real weights and does not require positive occurrences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, q-ary words and coordinate disagreements, pp. 132–134. Vadhan defines Hamming agreement
through corresponding coordinates. The inverse from a family of permuted agreement totals is
proved here. -/
theorem identify (M N : A → A → ℝ) (o : A) :
    let D := fun i j ↦ M i j-N i j
    let flat := ∃ c : ℝ,∀ σ,score M σ-score N σ=c
    (flat ↔ ∃ r s : A → ℝ,∀ i j,D i j=r i+s j) ∧
      ((∀ i,(∑ j,M i j)=∑ j,N i j) → (∀ j,(∑ i,M i j)=∑ i,N i j) → (flat ↔ M=N)) := by
  classical
  intro D flat
  have sub σ : score M σ-score N σ=score D σ := by dsimp [score,D]; rw [sum_sub_distrib]
  have corner (h : flat) i j : D i j+D o o=D i o+D o j := by
    by_cases io : i=o; · subst i; ring
    by_cases jo : j=o; · subst j; ring
    obtain ⟨c,h⟩ := h; let σ := Equiv.swap i j; let τ := (Equiv.swap i o).trans σ
    have same : score D σ=score D τ := (sub _).symm.trans ((h σ).trans ((h τ).symm.trans (sub _)))
    let f := fun k ↦ D k (σ k)-D k (τ k)
    have sum : (∑ k,f k)=0 := by dsimp [f]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr same
    have net : (∑ k,f k)=f i+f o := by
      calc _ = ∑ k ∈ {i,o},f k := by
             symm; apply sum_subset (subset_univ _); intro k _ nk
             have nn : k≠i ∧ k≠o := by simpa using nk
             simp [f,τ,Equiv.swap_apply_of_ne_of_ne nn.1 nn.2]
           _ = _ := by simp [io]
    have so : σ o=o := Equiv.swap_apply_of_ne_of_ne (Ne.symm io) (Ne.symm jo)
    rw [net] at sum; dsimp only [f,τ,Equiv.trans_apply] at sum
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,so] at sum
    rw [show σ i=j from Equiv.swap_apply_left i j] at sum
    change D i j-D i o+(D o o-D o j)=0 at sum; linarith
  have iffA : flat ↔ ∃ r s : A → ℝ,∀ i j,D i j=r i+s j := by
    constructor
    · intro h; exact ⟨fun i ↦ D i o,fun j ↦ D o j-D o o,fun i j ↦ by linarith [corner h i j]⟩
    · rintro ⟨r,s,hs⟩; refine ⟨(∑ i,r i)+∑ j,s j,?_⟩; intro σ; rw [sub]
      dsimp only [score]; simp_rw [hs,sum_add_distrib,Equiv.sum_comp]
  refine ⟨iffA,?_⟩; intro rows cols; constructor
  · intro h; obtain ⟨r,s,h⟩ := iffA.mp h; let n : ℝ := Fintype.card A
    have : Nonempty A := ⟨o⟩; have np : n≠0 := by dsimp [n]; positivity
    have zr i : n*r i+(∑ j,s j)=0 := by
      have z : (∑ j,D i j)=0 := by dsimp [D]; rw [sum_sub_distrib,rows,sub_self]
      simpa [h,sum_add_distrib,n] using z
    have zc j : (∑ i,r i)+n*s j=0 := by
      have z : (∑ i,D i j)=0 := by dsimp [D]; rw [sum_sub_distrib,cols,sub_self]
      simpa [h,sum_add_distrib,n] using z
    have con i : r i=r o := by apply (mul_right_inj' np).mp; linarith [zr i,zr o]
    have const : (∑ i,r i)=n*r o := by simp_rw [con]; simp [n]
    funext i j; apply sub_eq_zero.mp; change D i j=0; rw [h,con]
    apply (mul_right_inj' np).mp; have z := zc j; rw [const] at z; linarith
  · rintro rfl; exact ⟨0,by simp⟩

end MathlibExt.InformationTheory.AlphabetScoreTableGauges
