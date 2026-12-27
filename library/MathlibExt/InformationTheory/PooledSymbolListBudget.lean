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
# Pooled prediction lists for aligned symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Construction 5.27 and list agreement, pp. 152–153. Vadhan relates coordinate agreement to
membership in a set of tagged symbols. The pooled allocation with a compulsory prediction in each
row is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PooledSymbolListBudget
open Finset
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- **Covered agreement mass of symbol-dependent lists.** For each input symbol $i$, take any
finite set $L_i$ of output symbols (possibly empty). `score w L` is the total weight
$\sum_i\sum_{a\in L_i}w_i(a)$ of the selected cells. The real cell weights can be aligned word
counts or other nonnegative agreement scores. Mathematically they may also be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Construction 5.27 and list agreement, pp. 152–153. Vadhan relates coordinate agreement to
membership in a set of tagged symbols. Here prediction lists are indexed by input symbols. -/
noncomputable def score (w : I → A → ℝ) (L : I → Finset A) := ∑ i,∑ a ∈ L i,w i a

/-- **Optimal symbol lists at a pooled marginal price.** In each finite row require
at least one prediction, with one total size budget. Fix a highest-scoring symbol in every
row. At any real price, take all other cells strictly above price, optionally any ties,
and no cells below it. These lists are optimal among all nonempty-row lists of the same
total size, even if a competing list omits the designated row leader. The exact regret
includes the row-leader loss when an alternative must use a below-price entry, and every
missed positive excess or admitted negative excess elsewhere. A saturated table of
nonnegative counts loses no agreement exactly when every omitted cell has zero weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Construction 5.27 and list agreement, pp. 152–153. Vadhan defines list agreement with
tagged coordinates. The pooled-price certificate and equality criterion here are proved here. -/
theorem price (w : I → A → ℝ) (best : I → A) (top : ∀ i a, w i a ≤ w i (best i))
    (t : ℝ) (L : I → Finset A) (lead : ∀ i, best i ∈ L i)
    (high : ∀ i a, t < w i a → a ∈ L i) (low : ∀ i a, a ∈ L i → a ≠ best i → t ≤ w i a) :
    let size := fun S : I → Finset A ↦ ∑ i,(S i).card
    let R := fun i (a : A) ↦ w i a-t
    let regret := fun i (T : I → Finset A) ↦ (∑ a ∈ L i \ T i,R i a)-(∑ a ∈ T i \ L i,R i a)
    (∀ T,(∀ i,(T i).Nonempty) → score w L-score w T=
      t*((size L:ℝ)-size T)+∑ i,regret i T) ∧
      (∀ T,(∀ i,(T i).Nonempty) → size L=size T → score w T ≤ score w L) ∧
      ((∀ i a,0 ≤ w i a) → (score w L=score w (fun _ ↦ univ) ↔ ∀ i a,a ∉ L i → w i a=0)) := by
  classical
  intro size R regret
  have diff i (T : I → Finset A) : regret i T=(∑ a ∈ L i,R i a)-∑ a ∈ T i,R i a := by
    dsimp [regret]; have h := sum_sdiff (s₁ := L i ∩ T i) (s₂ := L i) (f := R i) inter_subset_left
    have k := sum_sdiff (s₁ := L i ∩ T i) (s₂ := T i) (f := R i) inter_subset_right
    have e : L i \ (L i ∩ T i)=L i \ T i := by ext; simp
    have f : T i \ (L i ∩ T i)=T i \ L i := by ext; simp
    rw [e] at h; rw [f] at k; linarith
  have id (T : I → Finset A) : score w L-score w T=t*((size L:ℝ)-size T)+∑ i,regret i T := by
    simp_rw [diff]; dsimp [R,score,size]
    simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]; push_cast; ring
  have row i (T : I → Finset A) (ne : (T i).Nonempty) : 0 ≤ regret i T := by
    by_cases maxBelow : w i (best i)<t
    · have only : L i={best i} := by
        ext a; constructor
        · intro ha; by_contra hn; have e := low i a ha (by simpa using hn); linarith [top i a]
        · intro h; rw [mem_singleton.mp h]; exact lead i
      have bound a : R i a ≤ 0 := sub_nonpos.mpr ((top i a).trans maxBelow.le)
      obtain ⟨a,ha⟩ := ne
      have e := sum_erase_add (T i) (R i) ha
      have g := sum_nonpos (s := (T i).erase a) (fun j _ ↦ bound j)
      rw [diff,only,sum_singleton]; dsimp [R] at *; linarith [top i a]
    · have losing a (ha : a ∈ L i \ T i) : 0 ≤ R i a := by
        by_cases e : a=best i
        · subst a; exact sub_nonneg.mpr (le_of_not_gt maxBelow)
        · exact sub_nonneg.mpr (low i a (mem_sdiff.mp ha).1 e)
      have excess a (ha : a ∈ T i \ L i) : R i a ≤ 0 :=
        sub_nonpos.mpr (le_of_not_gt (fun h ↦ (mem_sdiff.mp ha).2 (high i a h)))
      exact sub_nonneg.mpr ((sum_nonpos excess).trans (sum_nonneg losing))
  refine ⟨fun T _ ↦ id T,fun T ne eq ↦ ?_,?_⟩
  · have h := id T; rw [eq,sub_self,mul_zero,zero_add] at h
    linarith [sum_nonneg (s := univ) (fun i _ ↦ row i T (ne i))]
  · intro nn; have rest : score w (fun _ ↦ univ)-score w L=∑ i,∑ a ∈ univ \ L i,w i a := by
      dsimp [score]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
      linarith [sum_sdiff (s₁ := L i) (s₂ := univ) (f := w i) (subset_univ _)]
    have rows i : 0 ≤ ∑ a ∈ univ \ L i,w i a := sum_nonneg (fun a _ ↦ nn i a)
    constructor
    · intro eq i a ha; rw [eq,sub_self] at rest
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ rows i)).mp rest.symm i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun a _ ↦ nn i a)).mp z a (mem_sdiff.mpr ⟨mem_univ _,ha⟩)
    · intro zero; have eq i : (∑ a ∈ univ \ L i,w i a)=0 :=
        sum_eq_zero fun a ha ↦ zero i a (mem_sdiff.mp ha).2
      simp_rw [eq,sum_const_zero] at rest; linarith

end MathlibExt.InformationTheory.PooledSymbolListBudget
