/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ComponentDeck
import MathlibExt.Topology.Covering.CyclicWedge
import Mathlib.Tactic

noncomputable section

open ComponentDeck CyclicWedgeCover Set Function Topology

namespace ComponentDeckTest

-- Attach a single point: these are the actual double and triple circle maps.
private abbrev pt : Unit := ()
private def degree : Bool → ℕ | false => 2 | true => 3
private instance (b : Bool) : NeZero (degree b) := by constructor; cases b <;> decide
private abbrev A (b : Bool) := total pt (degree b)
private abbrev q (b : Bool) := projection pt (degree b)
private def circle (b : Bool) : A b ≃ₜ UnitAddCircle where
  toFun x := x.val.1
  invFun x := circlePoint pt (degree b) x
  left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := by unfold circlePoint; fun_prop
private instance (b : Bool) : ConnectedSpace (A b) :=
  (circle b).symm.surjective.connectedSpace (circle b).symm.continuous
private instance (b : Bool) : CompactSpace (A b) := (circle b).symm.compactSpace
private abbrev J (b : Bool) := Fin (if b then 1 else 2)
private abbrev proj := copiesMap J q

private theorem separate {s t : Bool} (h : A s ≃ₜ A t) (he : q t ∘ h = q s) : s = t := by
  let x := baseCircle pt 0
  let H : (q s ⁻¹' {x}) ≃ₜ (q t ⁻¹' {x}) := h.subtype (fun a ↦ by
    change q s a = x ↔ q t (h a) = x; rw [show q t (h a) = q s a from congrFun he a])
  have hn := (sheets pt (degree s) x).symm.trans ((Nat.card_congr H.toEquiv).trans
    (sheets pt (degree t) x))
  cases s <;> cases t <;> first | rfl | contradiction

-- The seven-sheeted sum is an ordinary cover, not just a collection of maps.
private theorem cov : IsCoveringMap proj := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp; rintro ⟨⟨b, j⟩, a⟩
  have h : IsLocalHomeomorphOn (proj ∘ incl J j) univ :=
    (covering pt (degree b)).isLocalHomeomorph.isLocalHomeomorphOn
  have emb := IsOpenEmbedding.sigmaMk (σ := fun c : Sigma J ↦ A c.1) (i := ⟨b, j⟩)
  exact h.of_comp_right emb.isLocalHomeomorph.isLocalHomeomorphOn _
    (mem_image_of_mem _ (mem_univ a))

private lemma one_card (b : Bool) : Nat.card (deck (q b)) = degree b :=
  (Nat.card_congr (deckEquiv pt (degree b)).symm.toEquiv).trans (Nat.card_zmod _)

example : Nat.card (deck proj) = 24 := by
  rw [copies_card J q (fun h he ↦ separate h he)]
  simp [J]; exact congrArg₂ (fun a b : ℕ ↦ a * (b ^ 2 * 2)) (one_card true) (one_card false)

private def coordSwap (b : Bool) : Factor (J b) (q b) := by
  cases b
  · exact ⟨1, Equiv.swap 0 1⟩
  · exact 1
private def coordFlip (i : J false) (b : Bool) : Factor (J b) (q b) := by
  cases b
  · exact ⟨fun j ↦ if j = i then rotate pt 2 1 else 1, 1⟩
  · exact 1
private abbrev swapDeck := ofCopies J q (fun h he ↦ separate h he) coordSwap
private abbrev flipDeck (j : J false) := ofCopies J q (fun h he ↦ separate h he) (coordFlip j)

-- Exchanging the double components conjugates their local half turns; it fixes the third circle.
example : swapDeck * flipDeck 0 * swapDeck⁻¹ = flipDeck 1 := by
  rw [mul_inv_eq_iff_eq_mul]
  simp only [swapDeck, flipDeck, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
  funext b; cases b
  · apply SemidirectProduct.ext
    · funext j
      simp only [coordSwap, coordFlip, SemidirectProduct.mul_left, one_mul, Pi.mul_apply,
        reindex_apply, Pi.one_apply, mul_one]
      fin_cases j <;> rfl
    · rfl
  · rfl

example (x : A true) : swapDeck.val (incl J (0 : J true) x) = incl J (0 : J true) x := by
  apply (ofCopies_apply ..).trans; rfl

example (x : A false) :
    flipDeck 0 • incl J (0 : J false) x ≠ incl J (A := fun b ↦ ↥(A b)) (0 : J false) x := by
  intro he
  have key := ofCopies_apply J q (fun h hq ↦ separate h hq) (coordFlip 0) (0 : J false) x
  have eq := key.symm.trans he
  have hx := congrArg (fun z : CopiesSpace J (fun b ↦ ↥(A b)) ↦ z.2.val.1) eq
  change ((rotate pt 2 1).val (show total pt 2 from x)).val.1 = x.val.1 at hx
  have ex : x = circlePoint pt 2 x.val.1 := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  have hr := rotate_circlePoint pt 2 1 x.val.1
  have hh := (congrArg (fun z : total pt 2 ↦ (rotate pt 2 1).val z) ex).trans hr
  rw [show (rotate pt 2 1).val x = _ from hh] at hx
  change ZMod.toAddCircle (1 : ZMod 2) + x.val.1 = x.val.1 at hx
  have hz := add_right_cancel (hx.trans (zero_add x.val.1).symm)
  have hn := ZMod.toAddCircle_injective 2 (hz.trans (map_zero _).symm)
  exact (by decide : (1 : ZMod 2) ≠ 0) hn

private def baseChart : base pt ≃ₜ UnitAddCircle where
  toFun x := x.val.1
  invFun := baseCircle pt
  left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := by unfold baseCircle; fun_prop
private instance : LocallyPathConnectedSpace (base pt) := by
  have : LocallyPathConnectedSpace UnitAddCircle :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace
  exact baseChart.symm.isQuotientMap.locallyPathConnectedSpace

-- The intrinsic theorem applies to this same covering without any component labels as input.
example : Nonempty ((∀ t : Kind proj, Factor (copies proj t) (baseMap proj t)) ≃* deck proj) :=
  ⟨cover_equiv proj cov⟩

-- The swap is not a transformation within the first double component.
example (x : A false) : swapDeck.val (incl J (0 : J false) x) = incl J (1 : J false) x := by
  apply (ofCopies_apply ..).trans
  change incl J (t := false) (A := fun b ↦ ↥(A b)) ((Equiv.swap (0 : Fin 2) 1) 0) x = _
  rw [Equiv.swap_apply_left]

-- There is no finite-support condition: turn every copy in a countably infinite family.
example : ∃ g : deck (copiesMap (fun _ : Unit ↦ ℕ) (fun _ ↦ q false)),
    ∀ (j : ℕ) (x : A false), g.val (incl (fun _ : Unit ↦ ℕ) (t := ()) j x) =
      incl (fun _ : Unit ↦ ℕ) (t := ()) j ((rotate pt 2 1).val x) := by
  let k (_ : Unit) : Factor ℕ (q false) := ⟨fun _ ↦ rotate pt 2 1, 1⟩
  let e := ofCopies (fun _ : Unit ↦ ℕ) (fun _ ↦ q false) (fun _ _ ↦ Subsingleton.elim _ _)
  exact ⟨e k, fun j x ↦ ofCopies_apply _ _ _ k (t := ()) j x⟩

end ComponentDeckTest
