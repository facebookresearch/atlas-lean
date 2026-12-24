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

/-- **Compatible half-differences on cube edges determine a unique centered potential.**
Let $L_i$ be half the difference between a score and its $i$-flip. For prescribed $h_i$,
a common primitive exists exactly when $L_i h_i=h_i$ and $L_i h_j=L_j h_i$ for every pair.
The primitive is unique at mean zero; any other one is obtained by adding a constant.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.26, p. 49, describes each coordinate Laplacian by the
half-difference across its edge and by its Walsh expansion. The criterion for a prescribed
family to be all coordinate Laplacians of one table, including the unique centered potential, is
proved here. -/
theorem cube_coordinate_potential_criterion {n : ℕ} (h : Fin n → BoolCube n → ℝ) :
    let L := fun i (f : BoolCube n → ℝ) x => (f x-f (flipCoord x i))/2
    let solves := fun f => ∀ i,L i f=h i
    let ok := (∀ i,L i (h i)=h i) ∧ ∀ i j,L i (h j)=L j (h i)
    ((∃ f,solves f) ↔ ok) ∧ (ok → ∃! f : BoolCube n → ℝ,(𝔼 x,f x)=0 ∧ solves f) ∧
      ∀ f,solves f → ∀ g,solves g ↔ ∃ a : ℝ,∀ x,g x=f x+a := by
  classical
  intro L solves ok
  have coeff i f S : boolFourierCoeff n (L i f) S=if i∈S then boolFourierCoeff n f S else 0 := by
    exact boolFourierCoeff_derivative f i S
  have char f : solves f ↔ ∀ i S,
      (if i∈S then boolFourierCoeff n f S else 0)=boolFourierCoeff n (h i) S := by
    constructor
    · intro e i S; rw [←coeff,e i]
    · intro e i; apply boolFourierCoeff_injective; funext S; rw [coeff,e]
  have nec f (sf : solves f) : ok := by
    refine ⟨?_,?_⟩
    · intro i; apply boolFourierCoeff_injective; funext S
      rw [coeff,←(char f).mp sf i S]; split_ifs <;> rfl
    · intro i j; apply boolFourierCoeff_injective; funext S
      rw [coeff,coeff,←(char f).mp sf i S,←(char f).mp sf j S]
      split_ifs <;> rfl
  have build (e : ok) : ∃ f : BoolCube n → ℝ,(𝔼 x,f x)=0 ∧ solves f := by
    let d := fun S : Finset (Fin n) =>
      if z : S.Nonempty then boolFourierCoeff n (h z.choose) S else 0
    let f := fun x => ∑ S,d S*cubeChi n S x
    have cf S : boolFourierCoeff n f S=d S := boolFourierCoeff_sum_mul_cubeChi ..
    refine ⟨f,by rw [expect_eq_boolFourierCoeff_empty,cf]; simp [d],(char f).mpr ?_⟩
    intro i S; rw [cf]; by_cases hit : i∈S
    · have nb : S.Nonempty := ⟨i,hit⟩; rw [ite_eq_left hit]; dsimp only [d]; rw [dite_eq_left nb]
      have c := congrArg (fun u => boolFourierCoeff n u S) (e.2 i nb.choose)
      simpa only [coeff,ite_eq_left hit,ite_eq_left nb.choose_spec] using c
    · rw [ite_eq_right hit]; have c := congrArg (fun u => boolFourierCoeff n u S) (e.1 i)
      simpa only [coeff,ite_eq_right hit] using c
  have same f g (sf : solves f) (sg : solves g) S (nb : S.Nonempty) :
      boolFourierCoeff n f S=boolFourierCoeff n g S := by
    obtain ⟨i,hi⟩ := nb
    exact (by simpa only [ite_eq_left hi] using
       ((char f).mp sf i S).trans ((char g).mp sg i S).symm)
  refine ⟨⟨fun ⟨f,sf⟩ => nec f sf,fun e => (build e).imp (fun _ h => h.2)⟩,?_,?_⟩
  · intro e; obtain ⟨f,mf,sf⟩ := build e; refine ⟨f,⟨mf,sf⟩,?_⟩; rintro g ⟨mg,sg⟩
    apply boolFourierCoeff_injective; funext S; rcases S.eq_empty_or_nonempty with z|z
    · subst S; simp only [←expect_eq_boolFourierCoeff_empty,mg,mf]
    · exact same g f sg sf S z
  · intro f sf g; constructor
    · intro sg; let a := boolFourierCoeff n g ∅-boolFourierCoeff n f ∅
      refine ⟨a,?_⟩; suffices eq : g=(fun x => f x+a) from congrFun eq
      apply boolFourierCoeff_injective; funext S; rw [boolFourierCoeff_add,boolFourierCoeff_const]
      rcases S.eq_empty_or_nonempty with z|z
      · subst S; simp [a]
      · simp [z.ne_empty,same g f sg sf S z]
    · rintro ⟨a,eq⟩ i; rw [←sf i]; funext x; dsimp only [L]; rw [eq,eq]; ring

end BooleanCube
