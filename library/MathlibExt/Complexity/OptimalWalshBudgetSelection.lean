/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The optimal fixed-size Walsh masks are precisely those with no improving swap.**
For a real cube table and a frequency budget not exceeding the number of frequencies, a
mask of that size maximizes retained energy exactly when no omitted magnitude exceeds a
retained one. Ties are unrestricted. Truncation to any maximizing mask attains the least
squared error among tables supported on masks of the prescribed size.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.16, p. 87, asks for a small frequency collection
concentrating all but a given squared energy. The proof of Theorem 3.29, pp. 80-81, splits
`‖f - g‖₂²` by Parseval into the squared coefficient differences on `F` plus the squared
coefficients off `F`, for any `g` supported on `F`; this gives the least squared error for a
fixed mask. The swap criterion and the comparison across masks of the prescribed size are
proved here. -/
theorem optimal_walsh_budget_selection {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ)
    (hk : k ≤ Fintype.card (Finset (Fin n))) :
    let c := boolFourierCoeff n f
    let W := fun A : Finset (Finset (Fin n)) => ∑ S∈A,c S^2
    let best := fun A => A.card=k ∧ ∀ B : Finset (Finset (Fin n)), B.card=k → W B ≤ W A
    let trunc := fun (A : Finset (Finset (Fin n))) x => ∑ S,(if S∈A then c S else 0)*cubeChi n S x
    let err := fun g : BoolCube n → ℝ => 𝔼 x,(f x-g x)^2
    (∃ A,best A) ∧ (∀ A : Finset (Finset (Fin n)), A.card=k →
      (best A ↔ ∀ S∈A,∀ T∉A, |c T| ≤ |c S|)) ∧
      ∀ A,best A → IsLeast {z | ∃ B : Finset (Finset (Fin n)), B.card=k ∧ ∃ g : BoolCube n → ℝ,
        (∀ T∉B,boolFourierCoeff n g T=0) ∧ err g=z} (err (trunc A)) := by
  classical
  intro c W best trunc err
  let masks := (univ : Finset (Finset (Fin n))).powersetCard k
  have ne : masks.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨A,ha,top⟩ := exists_max_image masks W ne
  have eligible B : B∈masks ↔ B.card=k := by
        simp [masks]
  refine ⟨⟨A,(eligible A).mp ha,fun B hB => top _ ((eligible B).mpr hB)⟩,?_,?_⟩
  · intro A card; constructor
    · intro h S hs T ht; let B := insert T (A.erase S)
      have not : T∉A.erase S := fun e => ht (mem_of_mem_erase e)
      have bc : B.card=k := by
        simp [B,not,card_erase_of_mem hs,←card]; have := card_pos.mpr ⟨S,hs⟩; omega
      have e := h.2 B bc; dsimp only [W,B] at e; rw [sum_insert not] at e
      have v := sum_erase_add (s := A) (fun S => c S^2) hs
      apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp; simp only [sq_abs]; linarith only [e,v]
    · intro order; refine ⟨card,?_⟩; intro B bc
      let e := Finset.equivOfCardEq
        (card_sdiff_comm (bc.trans card.symm) : (B \ A).card=(A \ B).card)
      have off : (∑ T∈B \ A,c T^2) ≤ ∑ S∈A \ B,c S^2 := by
        rw [←sum_attach (B \ A),←sum_attach (A \ B)]
        calc _ ≤ ∑ T : ↥(B \ A),c (e T).val^2 := by
               apply sum_le_sum; intro T _
               have lo := order (e T).val (mem_sdiff.mp (e T).property).1
                 T.val (mem_sdiff.mp T.property).2
               simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr lo
             _ = _ := by rw [attach_eq_univ]; exact e.sum_comp (fun i => c i.val^2)
      have aa := sum_inter_add_sum_sdiff A B (fun S => c S^2)
      have bb := sum_inter_add_sum_sdiff B A (fun S => c S^2)
      rw [inter_comm B A] at bb; dsimp only [W]; linarith only [aa,bb,off]
  · intro A hA
    have cf B T : boolFourierCoeff n (trunc B) T=if T∈B then c T else 0 :=
      boolFourierCoeff_sum_mul_cubeChi ..
    have formula B : err (trunc B)=(∑ S,c S^2)-W B := by
      dsimp only [err]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [boolFourierCoeff_sub,cf]
      have each S : (c S-(if S∈B then c S else 0))^2=c S^2-(if S∈B then c S^2 else 0) := by
        split_ifs <;> simp
      change (∑ S,(c S-_)^2)=_; simp_rw [each,sum_sub_distrib,sum_ite_mem,univ_inter]; rfl
    refine ⟨⟨A,hA.1,trunc A,fun T ht => by simp [cf,ht],rfl⟩,?_⟩
    rintro z ⟨B,bk,g,supp,rfl⟩; rw [formula]
    apply le_trans (by linarith only [hA.2 B bk] : (∑ S,c S^2)-W A ≤ (∑ S,c S^2)-W B)
    rw [←formula]; dsimp only [err]
    simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,boolFourierCoeff_sub,cf]
    apply sum_le_sum; intro S _; by_cases e : S∈B
    · simp [e,c,sq_nonneg]
    · rw [ite_eq_right e,supp S e]

end BooleanCube
