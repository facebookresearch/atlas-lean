/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Bounded Fourier degree is equivalent to a sum of local tests.**
A real score on $n$ bits has degree at most $k$ precisely when it is a finite sum of local
scores, each determined by at most $k$ input positions. The local sets may overlap,
and scalar weights can be incorporated into the scores. No nonzero assumption is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.10(b), p. 36, which asks for the equivalence between bounded
real degree and linear combinations of functions on at most k coordinates. This certificate
absorbs the scalars into the local scores and also covers the zero score, k=0 and dimensions
below k. -/
theorem local_score_sum_degree {n : ℕ} (k : ℕ) (f : BoolCube n → ℝ) :
    MultilinearDegreeLE n f k ↔ ∃ m : ℕ, ∃ J : Fin m → Finset (Fin n),
      ∃ g : Fin m → BoolCube n → ℝ, (∀ t, (J t).card ≤ k ∧ DependsOn (g t) (J t)) ∧
        ∀ x, f x = ∑ t, g t x := by
  classical
  constructor
  · intro deg
    let e := (Fintype.equivFin (Finset (Fin n))).symm
    let J (S : Finset (Fin n)) := if S.card≤k then S else ∅
    let G (S : Finset (Fin n)) x := boolFourierCoeff n f S*cubeChi n (J S) x
    refine ⟨_,fun t => J (e t),fun t => G (e t),?_,?_⟩
    · intro t; constructor
      · dsimp only [J]; split_ifs <;> simp_all
      · intro x y h; apply congrArg (boolFourierCoeff n f (e t) * ·)
        exact prod_congr rfl fun i hi => congrArg cubeVal (h i hi)
    · intro x; rw [← sum_boolFourierCoeff_mul_cubeChi f x,e.sum_comp (fun S => G S x)]
      apply sum_congr rfl; intro S _; by_cases h : S.card≤k
      · simp [G,J,h]
      · simp [G,deg S (lt_of_not_ge h)]
  · rintro ⟨m,J,g,h,he⟩ S hi
    have van (t : Fin m) : boolFourierCoeff n (g t) S = 0 := by
      have notsub : ¬ S ⊆ J t := fun hst => (hi.not_ge ((card_le_card hst).trans (h t).1))
      obtain ⟨i,iS,iJ⟩ := not_subset.mp notsub
      have inv : (fun x => g t (flipCoord x i)) = g t := by
        funext x; apply (h t).2; intro j hj
        exact flipCoord_apply_of_ne x (by rintro rfl; exact iJ hj)
      have q := boolFourierCoeff_comp_flipCoord (g t) i S
      rw [inv] at q; simp only [iS,ite_true] at q; linarith
    rw [boolFourierCoeff_eq_sum_div_two_pow]
    simp_rw [he,sum_mul]; rw [sum_comm, sum_div]; apply sum_eq_zero; intro t _
    exact (boolFourierCoeff_eq_sum_div_two_pow (g t) S).symm.trans (van t)

end BooleanCube
