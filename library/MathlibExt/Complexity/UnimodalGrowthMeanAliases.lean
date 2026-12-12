/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Window concentration fixes the layers of a unimodal histogram but not their centers.**
Build a histogram by stacking nonnegative horizontal layers: layer $k$ spans $k+1$
consecutive positions and has height $h_k$. The layers are nested as their widths grow.
The largest mass in a window of width $j+1$ is $\sum_k h_k\min(j+1,k+1)$, independent of
where the layers start; consecutive differences recover their heights. Two such stacks
with the same heights have equal first moments exactly when the shifts of their left
endpoints, weighted by layer mass (height times width), cancel. For unit mass this
classifies equality of means.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, starts from a positive law on a finite alphabet.
The exact first-moment signature of endpoint growth for a unimodal histogram is proved here. -/
theorem unimodal_growth_mean_aliases (n : ℕ) (h : Fin (n + 1) → ℝ) (pos : ∀ i, 0 ≤ h i)
    (L M : Fin (n + 1) → ℕ) :
    let B := fun (l : Fin (n+1) → ℕ) i => Ico (l i) (l i+i.val+1)
    let nested := fun l => ∀ i j : Fin (n+1),i≤j → B l i⊆B l j
    let mass := fun l (A : Finset ℕ) => ∑ i,h i*((A∩B l i).card:ℝ)
    let maxmass := fun l (j : Fin (n+1)) => mass l (B l j)
    let C := fun (j : ℕ) => ∑ i,h i*(min j (i.val+1):ℕ)
    let mu := fun l => ∑ i,h i*(∑ x∈B l i,(x:ℝ))
    nested L → nested M → (∀ j,maxmass L j=maxmass M j ∧ ∀ A : Finset ℕ,A.card=j.val+1 →
      mass L A≤maxmass L j) ∧ (∀ j : ℕ,j+1<n+1 → ∀ (u v : Fin (n+1)),u.val=j → v.val=j+1 →
        maxmass L v-maxmass L u=∑ i,if j < i.val then h i else 0) ∧
      (mu L=mu M ↔ ∑ i,h i*((i.val+1:ℕ):ℝ)*((L i:ℝ)-M i)=0) ∧
        ∀ i : Fin (n+1),maxmass L i=C (i.val+1) ∧
          2*C (i.val+1)-C i.val-C (i.val+2)=h i := by
  intro B nested mass maxmass C mu nl nm
  have count l (i : Fin (n+1)) : (B l i).card=i.val+1 := by simp [B]; omega
  have prices l (nest : nested l) (j i : Fin (n+1)) :
      ((B l j)∩(B l i)).card=min (j.val+1) (i.val+1) := by
    rcases le_total j i with le|le
    · rw [inter_eq_left.mpr (nest j i le),count,min_eq_left (by omega)]
    · rw [inter_eq_right.mpr (nest i j le),count,min_eq_right (by omega)]
  have all l (nest : nested l) j : maxmass l j=∑ i,h i*(min (j.val+1) (i.val+1):ℕ) := by
    dsimp only [maxmass,mass]; simp_rw [prices l nest]
  refine ⟨fun j => ⟨(all L nl j).trans (all M nm j).symm,?_⟩,?_,?_,?_⟩
  · intro A size; dsimp only [mass]; rw [all L nl]; apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (pos i); exact_mod_cast le_min
      (size ▸ card_le_card (inter_subset_left (s₂ := B L i)))
      (count L i ▸ card_le_card (inter_subset_right (s₁ := A)))
  · intro j _ u v hu hv; rw [all L nl,all L nl,←sum_sub_distrib]; apply sum_congr rfl
    intro i _; by_cases le : j < i.val
    · rw [ite_eq_left le,hu,hv,min_eq_left (by omega),min_eq_left (by omega)]
      push_cast; ring
    · rw [ite_eq_right le,hu,hv,min_eq_right (by omega),min_eq_right (by omega)]; ring
  · have center (l : Fin (n+1) → ℕ) i : (∑ x∈B l i,(x:ℝ))=
        ((i.val+1:ℕ):ℝ)*l i+∑ j∈range (i.val+1),(j:ℝ) := by
      dsimp only [B]; rw [sum_Ico_eq_sum_range]
      rw [show l i+i.val+1-l i=i.val+1 by omega]
      simp [sum_add_distrib,add_comm,mul_comm]
    have diff : mu L-mu M=∑ i,h i*((i.val+1:ℕ):ℝ)*((L i:ℝ)-M i) := by
      dsimp only [mu]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
      rw [center L,center M]; ring
    rw [←diff,sub_eq_zero]
  · intro i; refine ⟨all L nl i,?_⟩
    dsimp only [C]; rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    have delta j : 2*(h j*(min (i.val+1) (j.val+1):ℕ))-h j*(min i.val (j.val+1):ℕ)-
        h j*(min (i.val+2) (j.val+1):ℕ)=(if i=j then h j else 0) := by
      rcases lt_trichotomy i j with l|eq|r
      · have ij : i.val < j.val := l
        simp only [min_eq_left (show i.val+1≤j.val+1 by omega),
          min_eq_left (show i.val≤j.val+1 by omega),
          min_eq_left (show i.val+2≤j.val+1 by omega),ite_eq_right l.ne]; push_cast; ring
      · subst j; simp; ring
      · have ji : j.val < i.val := r
        have e1 : min (i.val+1) (j.val+1)=j.val+1 := by omega
        have e2 : min i.val (j.val+1)=j.val+1 := by omega
        have e3 : min (i.val+2) (j.val+1)=j.val+1 := by omega
        rw [e1,e2,e3,ite_eq_right r.ne']; ring
    simp_rw [delta]; simp

end MathlibExt.Probability
