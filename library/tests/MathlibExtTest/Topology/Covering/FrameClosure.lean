/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.FrameClosure
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

noncomputable section

open FrameCover Set Function Topology

namespace FrameClosureTest

private abbrev T := UnitAddCircle
private instance : LocallyPathConnectedSpace T :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace
private abbrev p : T → T := (3 • ·)
private lemma cov : IsCoveringMap p :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 3).isCoveringMap
private def thirds : ZMod 3 ≃ p ⁻¹' {0} := by
  let f (i : ZMod 3) : p ⁻¹' {0} := ⟨ZMod.toAddCircle i, by
    change 3 • ZMod.toAddCircle i = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]⟩
  refine Equiv.ofBijective f
    ⟨fun _ _ h ↦ ZMod.toAddCircle_injective 3 (congrArg Subtype.val h), ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨m, _, he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 3)).mp hv
  refine ⟨m, Subtype.ext ?_⟩; change ZMod.toAddCircle (m : ZMod 3) = v
  rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using he

-- The cyclic triple cover has six full frames, but just three in the marked component's fiber.
private lemma isoEval : IsHomeomorph (eval thirds 0) := by
  apply (eval_homeomorph_iff cov thirds 0).mpr
  let w := AddCircle.windingNumberIso (0 : T)
  have : IsMulCommutative (FundamentalGroup T 0) :=
    ⟨⟨fun a b ↦ w.injective (by simp only [map_mul, mul_comm])⟩⟩
  infer_instance

example : Nat.card (proj (p := p) (ι := ZMod 3) ⁻¹' {(0 : T)}) = 6 ∧
    Nat.card (down thirds ⁻¹' {(0 : T)}) = 3 := by
  refine ⟨(frame_count thirds).trans (by rw [Nat.card_zmod]; decide), ?_⟩
  let H := isoEval.homeomorph
  let e : down thirds ⁻¹' {(0 : T)} ≃ p ⁻¹' {0} := {
    toFun u := ⟨H u.val, (eval_over thirds 0 u.val).trans u.property⟩
    invFun v := ⟨H.symm v.val, by
      have h : p (H (H.symm v.val)) = down thirds (H.symm v.val) := eval_over ..
      rw [H.apply_symm_apply] at h; exact h.symm.trans v.property⟩
    left_inv _ := Subtype.ext (H.symm_apply_apply _)
    right_inv _ := Subtype.ext (H.apply_symm_apply _) }
  exact (Nat.card_congr (e.trans thirds.symm)).trans (Nat.card_zmod 3)

-- A chosen loop permutes the original thirds by +1, not its inverse: check each endpoint
-- from a concrete lift of the circle loop, then read those points as slots in the lifted frame.
private def loop := AddCircle.zsmulLoop 1 0 1
example (i : ZMod 3) :
    eval thirds i (((closure_covering cov thirds).monodromy (.mk loop) ⟨mark thirds, rfl⟩).val) =
      (thirds i).val + (↑(1 / 3 : ℝ) : T) := by
  rw [← transport_slot cov thirds (.mk loop) i]
  let l : C(unitInterval, T) := ⟨fun t ↦ (thirds i).val + ↑((t : ℝ) / 3), by fun_prop⟩
  have hs : l 0 = (thirds i).val := by simp [l]
  have he : p ∘ l = loop := by
    funext t; change 3 • ((thirds i).val + ↑((t : ℝ) / 3)) = _
    rw [nsmul_add, show 3 • (thirds i).val = 0 from (thirds i).property, zero_add,
      ← AddCircle.coe_nsmul]; simp [loop, nsmul_eq_mul]; congr 1; ring
  exact (cov.monodromy_eq_apply_one (e := thirds i) (Γ := l) he hs).trans (by simp [l])

-- The sixfold circle cover dominates the triple cover by doubling. The marked factor through
-- its frame closure really recovers that doubling, including away from the chosen base point.
example : ∃! f : C(T, Closure thirds), f 0 = mark thirds ∧ down thirds ∘ f = (6 • ·) ∧
    FrameCover.eval thirds 0 ∘ f = (2 • ·) ∧ IsCoveringMap f ∧ Surjective f := by
  let r : T → T := (6 • ·)
  have hr : IsCoveringMap r :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 6).isCoveringMap
  let z : r ⁻¹' {(0 : T)} := ⟨0, nsmul_zero ..⟩
  let w := AddCircle.windingNumberIso (0 : T)
  have : IsMulCommutative (FundamentalGroup T 0) :=
    ⟨⟨fun a b ↦ w.injective (by simp only [map_mul, mul_comm])⟩⟩
  have hs := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 6).surjective
  have hreg := hr.isQuotientCoveringMap_deck_of_normal hs z inferInstance
  let v : C(T, T) := ⟨(2 • ·), by fun_prop⟩
  have hv : p ∘ v = r := by funext t; exact (mul_smul 3 2 t).symm
  exact universal cov thirds 0 hreg z v
    (by change 2 • (0 : T) = ZMod.toAddCircle (0 : ZMod 3); simp) hv

-- A nonregular test, conditional only on specified sheet transport. If a loop fixes the first
-- of three labels but moves the second to the third, projection onto the first slot identifies
-- two different frames in the *same* component. One cannot recover the frame from that slot.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {q : E → X} (hq : IsCoveringMap q) {x : X} (a : Fin 3 ≃ q ⁻¹' {x})
    (γ : FundamentalGroup X x) (h₀ : hq.monodromy γ.asHom (a 0) = a 0)
    (h₁ : hq.monodromy γ.asHom (a 1) = a 2) : ¬ Injective (FrameCover.eval a 0) := by
  let w := ((closure_covering hq a).monodromy γ.asHom ⟨mark a, rfl⟩).val
  intro hinj
  have h : w = mark a := hinj ((transport_slot hq a γ.asHom 0).symm.trans
    (congrArg Subtype.val h₀))
  have hs : (a 2).val = (a 1).val := (congrArg Subtype.val h₁).symm.trans
    ((transport_slot hq a γ.asHom 1).trans (congrArg (FrameCover.eval a 1) h))
  exact (by decide : (2 : Fin 3) ≠ 1) (a.injective (Subtype.ext hs))

end FrameClosureTest
