/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NonLocalFormationsLocalProductKourovka9Problem58

/-!
# Tests for local products of non-local formations

Each factor fails saturation on some finite group. The product contains the right-hand
counterexample and is closed under quotients and binary subdirect products.
-/

namespace MathlibExtTest.GroupTheory.NonLocalFormationsLocalProductKourovka9Problem58

open MathlibExt.GroupTheory.NonLocalFormationsLocalProductKourovka9Problem58Wanted
open MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51Wanted
open MathlibExt.GroupTheory.FiniteGroupFormationShared

private def FailsSaturation (F : FiniteGroupClass) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), F (G ⧸ frattini G) ∧ ¬ F G

private theorem failsSaturation {F : FiniteGroupClass} (hF : IsFormation F)
    (hUnit : F Unit) (h : ¬ IsLocalFormation F) : FailsSaturation F := by
  classical
  by_contra hn
  exact h ⟨hF, hUnit, fun G _ _ hG => by
    by_contra hNot
    exact hn ⟨G, inferInstance, inferInstance, hG, hNot⟩⟩

private theorem square_mem_iff {F : FiniteGroupClass} (hF : IsFormation F)
    (G : Type) [Group G] [Finite G] : F (G × G) ↔ F G := by
  let f := MonoidHom.fst G G
  let g := MonoidHom.snd G G
  have hf : Function.Surjective f := fun x => ⟨(x, 1), rfl⟩
  have hg : Function.Surjective g := fun x => ⟨(1, x), rfl⟩
  refine ⟨hF.1 _ _ f hf, fun h => ?_⟩
  let ef := QuotientGroup.quotientKerEquivOfSurjective f hf
  let eg := QuotientGroup.quotientKerEquivOfSurjective g hg
  have he : f.ker ⊓ g.ker = ⊥ := by
    apply le_antisymm _ bot_le
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Subgroup.mem_bot.mpr (Prod.ext hx hy)
  let e := (QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientBot : (G × G) ⧸ (⊥ : Subgroup (G × G)) ≃* G × G)
  exact hF.1 _ _ e.toMonoidHom e.surjective (hF.2 _ f.ker g.ker
    (hF.1 _ _ ef.symm.toMonoidHom ef.symm.surjective h)
    (hF.1 _ _ eg.symm.toMonoidHom eg.symm.surjective h))

private def SquareCounterexample (F : FiniteGroupClass) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    F ((G ⧸ frattini G) × (G ⧸ frattini G)) ∧ ¬ F (G × G)

private theorem squareCounterexample {F : FiniteGroupClass} (hF : IsFormation F)
    (h : FailsSaturation F) : SquareCounterexample F := by
  obtain ⟨G, _, _, hQ, hnG⟩ := h
  exact ⟨G, inferInstance, inferInstance, (square_mem_iff hF _).mpr hQ,
    fun hs => hnG ((square_mem_iff hF _).mp hs)⟩

example : ∃ F H : FiniteGroupClass, SquareCounterexample F ∧ SquareCounterexample H := by
  obtain ⟨F, H, hF, hFU, hnF, hH, hHU, hnH, _⟩ := existsNonLocalFormationsLocalProduct_holds
  exact ⟨F, H, squareCounterexample hF (failsSaturation hF hFU hnF),
    squareCounterexample hH (failsSaturation hH hHU hnH)⟩

example : ∃ F H : FiniteGroupClass, FailsSaturation F ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
       H (G ⧸ frattini G) ∧ ¬ H G ∧ formationProduct F H G) ∧
    formationProduct F H Unit := by
  obtain ⟨F, H, hF, hFU, hnF, hH, hHU, hnH, hProd⟩ :=
    existsNonLocalFormationsLocalProduct_holds
  obtain ⟨G, _, _, hG, hnG⟩ := failsSaturation hH hHU hnH
  let Q := G ⧸ frattini G
  have hBot : H (Q ⧸ (⊥ : Subgroup Q)) :=
    hH.1 _ _ QuotientGroup.quotientBot.symm.toMonoidHom
      QuotientGroup.quotientBot.symm.surjective hG
  have hR : residual H Q = ⊥ :=
    le_antisymm (iInf_le_of_le ⊥ (iInf_le_of_le inferInstance (iInf_le _ hBot))) bot_le
  have hProdQ : formationProduct F H Q := by
    change F (residual H Q)
    rw [hR]
    apply hF.1 Unit _ 1 _ hFU
    intro x
    exact ⟨(), Subsingleton.elim _ _⟩
  exact ⟨F, H, failsSaturation hF hFU hnF, ⟨G, inferInstance, inferInstance, hG, hnG,
    hProd.2.2 G hProdQ⟩, hProd.2.1⟩

example : ∃ F H : FiniteGroupClass,
    (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      formationProduct F H G → formationProduct F H (G ⧸ N)) ∧
    (∀ (G : Type) [Group G] [Finite G] (N M : Subgroup G) [N.Normal] [M.Normal],
      formationProduct F H (G ⧸ N) → formationProduct F H (G ⧸ M) →
      Disjoint N M → formationProduct F H G) := by
  obtain ⟨F, H, _, _, _, _, _, _, hProd⟩ := existsNonLocalFormationsLocalProduct_holds
  refine ⟨F, H, ?_, ?_⟩
  · intro G _ _ N _
    exact hProd.1.1 _ _ (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  · intro G _ _ N M _ _ hN hM hd
    let e := (QuotientGroup.quotientMulEquivOfEq hd.eq_bot).trans
      (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G)
    exact hProd.1.1 _ _ e.toMonoidHom e.surjective (hProd.1.2 G N M hN hM)

end MathlibExtTest.GroupTheory.NonLocalFormationsLocalProductKourovka9Problem58
