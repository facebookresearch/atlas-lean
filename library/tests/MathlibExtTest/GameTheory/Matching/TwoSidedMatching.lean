/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Option

/-! # Tests for exchanging the sides, acceptable partners and complete lists

A market with three men and three women in which man `2` finds no woman acceptable: his list is
incomplete, every stable matching leaves him and woman `2` single, and so no stable matching is
perfect, although the two sides have the same size. With complete lists (Roth's 1982 market with
remaining single ranked last) every stable matching is perfect.
-/

namespace MathlibExtTest.GameTheory.Matching.TwoSidedMatching

open MathlibExt.Order
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder rothMenPrefs rothWomenPrefs rothX
  rothY roth_isStable_iff)

/-- Rank on `Option α`: `r` on partners, `k` for remaining single. -/
private abbrev optRank {α : Type} (r : α → ℕ) (k : ℕ) : Option α → ℕ
  | none => k
  | some a => r a

/-- Men: `m₀ : w₀ ≻ w₁ ≻ w₂ ≻ single`, `m₁ : w₁ ≻ w₀ ≻ w₂ ≻ single`,
`m₂ : single ≻ w₀ ≻ w₁ ≻ w₂`. -/
private abbrev mp : MPrefsSingle (Fin 3) (Fin 3) := fun m =>
  rankOrder (optRank (![![0, 1, 2], ![1, 0, 2], ![1, 2, 3]] m) (![3, 3, 0] m))
    (by revert m; decide)

/-- Women, with complete lists: `w₀ : m₀ ≻ m₁ ≻ m₂`, `w₁ : m₁ ≻ m₀ ≻ m₂`, `w₂ : m₀ ≻ m₁ ≻ m₂`. -/
private abbrev wp : WPrefsSingle (Fin 3) (Fin 3) := fun w =>
  rankOrder (optRank (![![0, 1, 2], ![1, 0, 2], ![0, 1, 2]] w) 3) (by revert w; decide)

/-- `(m₀, w₀), (m₁, w₁)`, with `m₂` and `w₂` single. -/
private abbrev μ : Fin 3 ≃. Fin 3 :=
  ⟨![some 0, some 1, none], ![some 0, some 1, none], by decide⟩

/-- `μ` with `m₂` and `w₂` matched to each other. -/
private abbrev μ₂ : Fin 3 ≃. Fin 3 :=
  ⟨![some 0, some 1, some 2], ![some 0, some 1, some 2], by decide⟩

private theorem hμ : IsStableSingle mp wp μ := by unfold IsStableSingle; decide

/-- Man `2`'s list is incomplete; the other lists are complete. -/
example : ¬ IsCompleteList (mp 2) ∧ IsCompleteList (mp 0) ∧ IsCompleteList (mp 1) ∧
    ∀ w, IsCompleteList (wp w) := by
  unfold IsCompleteList Acceptable; decide

/-- Woman `2` is unacceptable to man `2`, who ranks remaining single above her. -/
example : ¬ Acceptable (mp 2) 2 ∧ (mp 2).lt none (some 2) :=
  ⟨by unfold Acceptable; decide, not_acceptable_iff.1 (by unfold Acceptable; decide)⟩

/-- The stable matching `μ` pairs only mutually acceptable partners. -/
example : Acceptable (mp 0) 0 ∧ Acceptable (wp 0) 0 := hμ.acceptable (m := 0) (w := 0) rfl

/-- Matching `m₂` with the unacceptable `w₂` is not individually rational, hence not stable. -/
example : ¬ IsStableSingle mp wp μ₂ := fun h =>
  absurd (isStableSingle_iff_acceptable.1 h).1 (by unfold Acceptable; decide)

/-- Every stable matching leaves man `2` and woman `2` single: although both sides have three
agents, no stable matching is perfect. -/
example (ρ : Fin 3 ≃. Fin 3) (hρ : IsStableSingle mp wp ρ) : ρ 2 = none ∧ ρ.symm 2 = none :=
  ⟨Option.not_isSome_iff_eq_none.1 fun h =>
      absurd ((isSome_iff_of_isStableSingle hμ hρ 2).2 h) (by decide),
    Option.not_isSome_iff_eq_none.1 fun h =>
      absurd ((isSome_symm_iff_of_isStableSingle hμ hρ 2).2 h) (by decide)⟩

/-- Remaining single ranked last gives complete lists, and keeps the ranking of the partners. -/
example (T : StrictTotalOrder (Fin 3)) :
    IsCompleteList (withSingleLast T) ∧ partnerOrder (withSingleLast T) = T :=
  ⟨isCompleteList_withSingleLast T, partnerOrder_withSingleLast T⟩

/-- A complete list is `withSingleLast` of its ranking of the women. -/
example : wp 1 = withSingleLast (partnerOrder (wp 1)) :=
  (isCompleteList_iff _).1 (by unfold IsCompleteList Acceptable; decide)

/-- With complete lists and sides of equal size every stable matching is perfect: Roth's 1982
market with remaining single ranked last. -/
example {ρ : Fin 3 ≃. Fin 3}
    (hρ : IsStableSingle (fun m => withSingleLast (rothMenPrefs m))
      (fun w => withSingleLast (rothWomenPrefs w)) ρ) :
    (∀ m, (ρ m).isSome) ∧ ∀ w, (ρ.symm w).isSome :=
  ⟨isSome_of_isStableSingle_of_isCompleteList rfl (fun _ => isCompleteList_withSingleLast _)
      (fun _ => isCompleteList_withSingleLast _) hρ,
    isSome_symm_of_isStableSingle_of_isCompleteList rfl (fun _ => isCompleteList_withSingleLast _)
      (fun _ => isCompleteList_withSingleLast _) hρ⟩

/-- The hypotheses of the last example are satisfiable: `rothX` is stable with singles. -/
example : IsStableSingle (fun m => withSingleLast (rothMenPrefs m))
    (fun w => withSingleLast (rothWomenPrefs w)) rothX.toPEquiv :=
  (isStableSingle_toPEquiv_iff _ _ _).2 ((roth_isStable_iff _).2 (Or.inl rfl))

/-- Exchanging the sides of Roth's market: the women-preferred stable matching `y`, read from the
women's side, is stable for the market in which the women propose. -/
example : MathlibExt.Combinatorics.Matching.GaleShapley.IsStable rothWomenPrefs rothMenPrefs
    rothY.symm :=
  (MathlibExt.Combinatorics.Matching.GaleShapley.isStable_symm_iff _ _ _).2
    ((roth_isStable_iff _).2 (Or.inr rfl))

end MathlibExtTest.GameTheory.Matching.TwoSidedMatching
