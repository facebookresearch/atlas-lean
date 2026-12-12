/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Even-set marginals identify individual bond odds on at least three edges.** On a finite
set of at least three edges, let positive odds $u_i$ describe independent binary defects before
conditioning their total to be even. Conditioned configurations $S$ have weights proportional to
$\prod_{i\in S}u_i$. Their one-edge defect probabilities determine all the original odds, including
odds greater than one. The symmetrized relative entropy between two such laws equals the pairing of
their marginal differences with the differences in log odds. In particular, identification does not
require joint edge counts, or an observation of the normalizer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite product laws. The identity for
the symmetrized relative entropy of the two conditioned laws and the identification of the
original odds are proved here. -/
theorem even_parity_bond_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (size : 3 ≤ Fintype.card I) (u v : I → ℝ) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) :
    let F := (univ : Finset (Finset I)).filter (fun S => Even S.card)
    let Z := fun (w : I → ℝ) => ∑ S∈F, ∏ i∈S,w i
    let P := fun w (S : Finset I) => (∏ i∈S,w i)/Z w
    let m := fun w i => ∑ S∈F with i∈S,P w S
    let J := ∑ S∈F,(P u S-P v S)*(log (P u S)-log (P v S))
    J=(∑ i,(m u i-m v i)*(log (u i)-log (v i))) ∧ 0≤J ∧
      (J=0 ↔ u=v) ∧ (m u=m v ↔ u=v) := by
  classical
  intro F Z P m J
  have empty : ∅∈F := by simp [F]
  have pos w (pw : ∀ i,0<w i) : 0<Z w := sum_pos (fun S _ => prod_pos (fun i _ => pw i)) ⟨∅,empty⟩
  have pp w (pw : ∀ i,0<w i) S : 0<P w S := div_pos (prod_pos fun i _ => pw i) (pos w pw)
  have prob w (pw : ∀ i,0<w i) : (∑ S∈F,P w S)=1 := by
    dsimp only [P]; rw [←sum_div,div_self (pos w pw).ne']
  let d := fun i => log (u i)-log (v i)
  have ll w (pw : ∀ i,0<w i) S : log (P w S)=(∑ i∈S,log (w i))-log (Z w) := by
    rw [show P w S=(∏ i∈S,w i)/Z w from rfl,
      log_div (prod_pos (fun i _ => pw i)).ne' (pos _ pw).ne',log_prod (fun i _ => (pw i).ne')]
  have cell S : log (P u S)-log (P v S)=(∑ i∈S,d i)-(log (Z u)-log (Z v)) := by
    rw [ll u pu,ll v pv]; dsimp only [d]; rw [sum_sub_distrib]; ring
  have flip (a : Finset I → ℝ) : (∑ S∈F,a S*(∑ i∈S,d i))=∑ i,(∑ S∈F with i∈S,a S)*d i := by
    simp_rw [sum_filter,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
  have id : J=(∑ i,(m u i-m v i)*d i) := by
    dsimp only [J]
    simp only [cell,mul_sub,sum_sub_distrib,←sum_mul,prob u pu,prob v pv,sub_self,sub_zero,sub_mul,
      sum_sub_distrib,flip,m]
  have nn S : 0≤(P u S-P v S)*(log (P u S)-log (P v S)) := by
    rcases le_total (P u S) (P v S) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log (pp u pu
        _) h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log (pp v pv _) h))
  have unique (h : J=0) : u=v := by
    have eq S (hs : S∈F) : P u S=P v S := by
      have z := (sum_eq_zero_iff_of_nonneg (fun s _ => nn s)).mp h S hs
      rcases mul_eq_zero.mp z with z|z; · exact sub_eq_zero.mp z
      exact log_injOn_pos (pp _ pu _) (pp _ pv _) (sub_eq_zero.mp z)
    have z : Z u=Z v := by have h := eq ∅ empty; simpa [P] using h
    have pairs i j (ne : i≠j) : d i+d j=0 := by
      have m : {i,j}∈F := by simp [F,ne]
      have h := cell {i,j}; rw [eq _ m,z,sub_self,sub_self,sub_zero] at h; simpa [ne] using h.symm
    funext i
    have three : ∃ j k : I,i≠j ∧ i≠k ∧ j≠k := by
      have h : 1<(univ.erase i).card := by rw [card_erase_of_mem (mem_univ _),card_univ]; omega
      obtain ⟨j,mj,k,mk,ne⟩ := one_lt_card.mp h
      exact ⟨j,k,(mem_erase.mp mj).1.symm,(mem_erase.mp mk).1.symm,ne⟩
    obtain ⟨j,k,ij,ik,jk⟩ := three
    have h : d i=0 := by linarith only [pairs i j ij,pairs i k ik,pairs j k jk]
    exact log_injOn_pos (pu _) (pv _) (sub_eq_zero.mp h)
  refine ⟨id,sum_nonneg (fun S _ => nn S),⟨unique,fun eq => ?_⟩,⟨fun h => ?_,fun h => h ▸ rfl⟩⟩
  · dsimp only [J]; simp [eq]
  · apply unique; rw [id,h]; simp

end MathlibExt.Probability
