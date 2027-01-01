/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.FiberComponentPullback
import MathlibExt.Topology.Maps.SplitZeroFibers
import Mathlib.Tactic

open Set Function TopologicalSpace Topology FiberComponent unitInterval

namespace FiberComponentTest

local notation "J" => Icc (-1 : ℝ) 1
local notation "q(" f ")" => Quotient.mk (relation f)
local notation "sq" => (fun t : J ↦ (Subtype.val t)^2)
local notation "hgt" => (fun a : J × I ↦ sq (Prod.fst a))

-- A genuine nontrivial factorization. Each vertical interval is collapsed but the two
-- signs over a positive value are not identified. The light map need not be onto ℝ.
private lemma signed_model : IsProperMap hgt ∧ ∃ e : Quotient (relation hgt) ≃ₜ J,
    (∀ s u, e (q(hgt) (s,u)) = s) ∧ ∀ m, value hgt m = (e m : ℝ)^2 := by
  have hf : Continuous hgt := by fun_prop
  have mon (s : J) : IsConnected ((Prod.fst : J × I → J) ⁻¹' {s}) := by
    have c : Continuous (fun u : I ↦ (s,u)) := continuous_const.prodMk continuous_id
    have eq : range (fun u : I ↦ (s,u)) = Prod.fst ⁻¹' {s} := by
      ext a; constructor
      · rintro ⟨z,rfl⟩; rfl
      · intro e; exact ⟨a.2,Prod.ext (Eq.symm e) rfl⟩
    exact eq ▸ isConnected_range c
  have light (y : ℝ) : TotallyDisconnectedSpace (sq ⁻¹' {y}) := by
    let F := sq ⁻¹' {y}; rcases F.eq_empty_or_nonempty with he | ⟨a,ha⟩
    · have : IsEmpty F := ⟨fun z ↦ (not_nonempty_iff_eq_empty.mpr he) ⟨z.val,z.prop⟩⟩; infer_instance
    · have hfin : (Subtype.val '' F : Set ℝ).Finite := by
        apply ((finite_singleton (-(a : ℝ))).insert a.val).subset
        rintro _ ⟨z,hz,rfl⟩
        have hs : (z : ℝ)^2 = (a : ℝ)^2 := (show (z : ℝ)^2 = y from hz).trans ha.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h; exacts [Or.inl h,Or.inr h]
      have : DiscreteTopology F :=
        isDiscrete_iff_discreteTopology.mp (hfin.of_finite_image Subtype.val_injective.injOn).isDiscrete
      infer_instance
  obtain ⟨e,⟨h,v⟩,_⟩ := comparison hgt Prod.fst sq (isOpenMap_fst.isQuotientMap
    continuous_fst (fun s ↦ ⟨(s,0),rfl⟩))
    mon light rfl
  exact ⟨hf.isProperMap,e,fun s u ↦ congrFun h (s,u),fun m ↦ (congrFun v m).symm⟩

-- Pull back the example along another squaring map. The middle space is two diagonals
-- meeting at the origin, not the disjoint union of two copies of the interval.
example : let A := Function.Pullback hgt sq
    let B := Function.Pullback sq sq
    let v : A → J := Function.Pullback.snd
    ∃ e : Quotient (relation v) ≃ₜ B, ∀ a : A, (e (q(v) a)).val = (a.val.1.1,a.val.2) := by
  dsimp only
  obtain ⟨hf,e,he,hv⟩ := signed_model
  obtain ⟨p,hp,_⟩ := base_change hgt hf sq
  let k := e.prodCongr (Homeomorph.refl J)
  let E := k.subtype (p := fun a ↦ value hgt a.1 = sq a.2) (q := fun a ↦ sq a.1 = sq a.2)
    (fun a ↦ by change value hgt a.1 = sq a.2 ↔ sq (e a.1) = sq a.2; rw [hv a.1])
  refine ⟨p.trans E,fun a ↦ ?_⟩
  change k (p _).val = _; rw [hp]; exact Prod.ext (he _ _) rfl

-- Over a missing base value even the relative component space is empty. Over a singleton
-- base the fiber model specializes to the ordinary connected-component quotient.
example {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    IsEmpty ((value (fun _ : X ↦ false)) ⁻¹' {true}) := by
  constructor; rintro ⟨⟨x⟩,h⟩; cases (show false = true from h)

example {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    ∃ e : Quotient (relation (fun _ : X ↦ ())) ≃ₜ ConnectedComponents X,
      ∀ x, e (q(fun _ : X ↦ ()) x) = ConnectedComponents.mk x := by
  let f := fun _ : X ↦ (); let g := fun _ : ConnectedComponents X ↦ ()
  have mon (z : ConnectedComponents X) : IsConnected (ConnectedComponents.mk ⁻¹' {z}) := by
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe z
    rw [connectedComponents_preimage_singleton]; exact isConnected_connectedComponent
  have light (y : Unit) : TotallyDisconnectedSpace (g ⁻¹' {y}) := inferInstance
  obtain ⟨e,⟨rep,_⟩,_⟩ := comparison f ConnectedComponents.mk g
    ConnectedComponents.isQuotientMap_coe mon light rfl
  exact ⟨e,congrFun rep⟩

-- No topology on the target or separation on X is needed to model one closed fiber.
example {X Y : Type*} [TopologicalSpace X] (f : X → Y) (y : Y) (hy : IsClosed (f ⁻¹' {y})) :
    ∃ e : ConnectedComponents (f ⁻¹' {y}) ≃ₜ (value f ⁻¹' {y}),
      ∀ a : f ⁻¹' {y}, (e (ConnectedComponents.mk a)).val = q(f) a.val :=
  fiber_model f y hy

-- The split strip is not proper, yet its closed zero fiber has the marked fiber model.
example : let D := {p : ℝ × I // p.1 ≠ 0 ∨ p.2 = 0 ∨ p.2 = 1}
    let f := fun z : D ↦ z.val.1
    ¬ IsProperMap f ∧ ∃ e : ConnectedComponents (f ⁻¹' {(0 : ℝ)}) ≃ₜ (value f ⁻¹' {0}),
      ∀ a : f ⁻¹' {0}, (e (ConnectedComponents.mk a)).val = q(f) a.val := by
  exact ⟨split_zero.2.2.2.2.2.1, fiber_model _ 0 (isClosed_singleton.preimage split_zero.1)⟩

end FiberComponentTest
