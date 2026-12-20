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

/-- **The union of occupied Walsh frequencies is the least determining set of bits.**
A set $J$ determines a real cube table if agreement on $J$ forces equal outputs. This
holds exactly when $J$ contains every coordinate appearing in a nonzero Fourier term.
A coordinate belongs to that union exactly when flipping it somewhere changes the score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition: Definition 2.18 with Theorem 2.20, pp. 47-48, for the characterization
of the coordinates that some flip changes; Corollary 8.20 with Proposition 8.19, pp. 212-213
(Exercise 3.28, p. 88, for the uniform cube), for the sets of coordinates that determine the
function. See also Exercise 2.11, p. 62. -/
theorem least_determining_walsh_support {n : ℕ} (f : BoolCube n → ℝ) :
    let U := (univ.filter fun S : Finset (Fin n) => boolFourierCoeff n f S ≠ 0).biUnion id
    let det := fun J : Finset (Fin n) => ∀ x y : BoolCube n, (∀ i∈J,x i=y i) → f x=f y
    (∀ i, i∈U ↔ ∃ x,f (flipCoord x i) ≠ f x) ∧
      (∀ J, det J ↔ U ⊆ J) ∧ IsLeast {J | det J} U := by
  classical
  intro U det
  have occ i : i∈U ↔ ∃ S, boolFourierCoeff n f S≠0 ∧ i∈S := by simp [U]
  have subset S (nz : boolFourierCoeff n f S≠0) : S ⊆ U := fun i hi => (occ i).mpr ⟨S,nz,hi⟩
  have enough J (h : U ⊆ J) : det J := by
    intro x y eq; rw [←sum_boolFourierCoeff_mul_cubeChi f x,←sum_boolFourierCoeff_mul_cubeChi f y]
    apply sum_congr rfl; intro S _; by_cases z : boolFourierCoeff n f S=0
    · simp [z]
    · have e : cubeChi n S x=cubeChi n S y :=
        prod_congr rfl fun i hi => by rw [eq i (h (subset S z hi))]
      rw [e]
  have active i : i∈U ↔ ∃ x,f (flipCoord x i)≠f x := by
    constructor
    · intro hi; obtain ⟨S,nz,mem⟩ := (occ i).mp hi
      by_contra! stable; have e := boolFourierCoeff_comp_flipCoord f i S
      rw [funext stable,ite_eq_left mem] at e; exact nz (by linarith only [e])
    · rintro ⟨x,ne⟩; by_contra notin; apply ne; apply enough U (Subset.rfl)
      exact fun j hj => flipCoord_apply_of_ne x (fun eq => notin (eq ▸ hj))
  have char J : det J ↔ U ⊆ J := by
    refine ⟨?_,enough J⟩; intro h i hi; by_contra ne
    obtain ⟨x,hx⟩ := (active i).mp hi
    exact hx (h _ _ (fun j hj => flipCoord_apply_of_ne x (fun e => ne (e ▸ hj))))
  exact ⟨active,char,⟨enough U Subset.rfl,fun J h => (char J).mp h⟩⟩

end BooleanCube
