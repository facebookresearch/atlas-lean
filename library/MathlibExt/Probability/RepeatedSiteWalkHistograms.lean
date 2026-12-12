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
# Unordered three-site observations with one repetition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transitions, pp. 35–37. Vadhan describes finite walk transitions. The partially
observed triple counts and edgewise flow ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.RepeatedSiteWalkHistograms
open Finset

/-- **Mass of a three-site histogram with a repeated site.** For three consecutive
visits of a time-homogeneous Markov chain started at stationarity and distinct $i,j$,
write $F$ for its directed edge traffic and $m$ for the stationary site masses.
The three possible orderings of two visits to $i$ and one to $j$ contribute two terms
with a hold at $i$ and one with a return via $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transitions, pp. 35–37. Vadhan composes finite walk transitions. The unordered
repeated-site histogram is defined here. -/
noncomputable def repeated {I : Type*} (m : I → ℝ) (F : I → I → ℝ) (i j : I) :=
  F i i/m i*(F i j+F j i)+F i j*F j i/m j

/-- **Repeated-site observations fix unordered flows; stationary reversals must balance.**
Assume positive masses, known diagonal traffic, and distinct holding-rate-to-mass ratios
at every pair of distinct sites. Equality of all repeated-site readings is then equivalent
to matching each pair's two directed flows as an unordered pair, with no matching shared
between pairs required. If the original incoming and outgoing totals both equal the masses,
a choice of pair reversals is balanced at every vertex precisely when it has zero outgoing
change there. The reverse incoming change is then zero as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transitions, pp. 35–37. Vadhan represents walks by finite transitions. The
repeated-site identification criterion and balance restriction are proved here. -/
theorem fibers {I : Type*} [Fintype I] (m : I → ℝ) (F G : I → I → ℝ) (pos : ∀ i, 0 < m i)
    (diag : ∀ i, G i i = F i i)
    (sep : ∀ i j, i ≠ j → m j * (F i i / m i) ≠ m i * (F j j / m j)) :
    let edge := ∀ i j,(G i j=F i j ∧ G j i=F j i) ∨ (G i j=F j i ∧ G j i=F i j)
    ((∀ i j,i≠j → repeated m F i j=repeated m G i j) ↔ edge) ∧
      (edge → (∀ i,(∑ j,F i j)=m i ∧ (∑ j,F j i)=m i) →
        ((∀ i,(∑ j,G i j)=m i ∧ (∑ j,G j i)=m i) ↔ ∀ i,(∑ j,(G i j-F i j))=0)) := by
  intro edge
  constructor
  · constructor
    · intro fit i j; by_cases eq : i=j
      · subst j; exact Or.inl ⟨diag i,diag i⟩
      let x := F i j+F j i; let y := G i j+G j i
      let s := F i j*F j i; let t := G i j*G j i
      let A := F i i/m i; let B := F j j/m j
      have h := fit i j eq; have k := fit j i (Ne.symm eq)
      simp only [repeated,diag] at h k
      rw [add_comm (F j i),add_comm (G j i),mul_comm (F j i) (F i j),mul_comm (G j i) (G i j)] at k
      change A*x+s/m j=A*y+t/m j at h; change B*x+s/m i=B*y+t/m i at k
      have h' : (m j*A)*(x-y)=t-s := by
        field_simp [(pos j).ne'] at h; linear_combination h
      have k' : (m i*B)*(x-y)=t-s := by
        field_simp [(pos i).ne'] at k; linear_combination k
      have sums : x=y := by
        apply sub_eq_zero.mp; apply mul_left_cancel₀ (sub_ne_zero.mpr (sep i j eq))
        linear_combination h'-k'
      have prods : s=t := by rw [sums,sub_self,mul_zero] at h'; linarith only [h']
      dsimp [x,y] at sums; dsimp [s,t] at prods
      have root : (G i j-F i j)*(G i j-F j i)=0 := by linear_combination -G i j*sums+prods
      rcases mul_eq_zero.mp root with z|z <;> rw [sub_eq_zero] at z
      · exact Or.inl ⟨z,by linarith only [sums,z]⟩
      · exact Or.inr ⟨z,by linarith only [sums,z]⟩
    · intro e i j _; rcases e i j with ⟨a,b⟩|⟨a,b⟩ <;> simp only [repeated,diag,a,b]; ring
  · intro e norm; constructor
    · intro balanced i; rw [sum_sub_distrib,(balanced i).1,(norm i).1,sub_self]
    · intro zero i; have h := zero i; rw [sum_sub_distrib,(norm i).1] at h
      have rev j : G j i-F j i= -(G i j-F i j) := by
        rcases e i j with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> ring
      have k := sum_congr (s₁ := univ) rfl (fun j _ ↦ rev j)
      rw [sum_sub_distrib,(norm i).2,sum_neg_distrib,zero,neg_zero] at k
      exact ⟨sub_eq_zero.mp h,sub_eq_zero.mp k⟩

end MathlibExt.Probability.RepeatedSiteWalkHistograms
