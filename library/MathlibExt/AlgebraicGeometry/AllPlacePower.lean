/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
import MathlibExt.AlgebraicGeometry.HermitianLinePullback
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.SheafTensorSections

/-!
# Powers of the original line on completed fibres at every place

This module defines `allPlacePower`: every tensor power of the original line, with its actual
local sections and completed scalar maps at every place. It adapts the local frame argument of
`MathlibExt.AlgebraicGeometry.HermitianLinePullback` to a line and its tensor powers.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries SchemeModulesTensor MetrizedFibrePowerModels
open SheafTensorSections ValuedLineFibres
open WantedExt.AlgebraicGeometry.HermitianModels
  (pb pb_eq_unit pulled_frames coord_frame scaled_value)
open Scheme.Modules (IsFrameOn)

namespace WantedExt.AlgebraicGeometry.RationalAdelicModelOperations

variable {X : Scheme.{0}} {L M : X.Modules} {U V W : X.Opens}

-- Transport the frame property from the monoidal tensor to the fixed sheafification.
private theorem tensor_frame {s : Γ(L, U)} {t : Γ(M, U)} (hs : IsFrameOn s U)
    (ht : IsFrameOn t U) : IsFrameOn (tensorSectionAt L M U s t) U := by
  let e := Scheme.Modules.moduleTensorIso L M
  intro W i j
  have h := (hs.tensorSections ht).bijective i j
  refine (Function.Bijective.of_comp_iff'
    (ConcreteCategory.bijective_of_isIso (e.hom.app W)) _).mp ?_
  convert h using 1
  funext r
  dsimp only [Function.comp_apply]
  rw [e.hom.app_smul]
  exact congrArg (fun z ↦ r • z)
    (NatTrans.naturality_apply e.hom.mapPresheaf (homOfLE i).op (tensorSectionAt L M U s t))

private theorem power_frame {s : Γ(L, U)} (hs : IsFrameOn s U) (n : ℕ) :
    IsFrameOn (powerSectionAt L U s n) U := by
  induction n with
  | zero =>
    intro W i _
    change Function.Bijective (fun a : Γ(X, W) ↦ a * X.presheaf.map (homOfLE i).op (1 : Γ(X, U)))
    simp only [map_one, mul_one]
    exact Function.bijective_id
  | succ n ih => exact tensor_frame ih hs

private theorem power_relation (i : W ≤ U) (j : W ≤ V) (s : Γ(L, U)) (t : Γ(L, V))
    (a : Γ(X, W)) (ha : a • L.presheaf.map (homOfLE i).op s = L.presheaf.map (homOfLE j).op t)
    (n : ℕ) :
    a ^ n • (power L n).presheaf.map (homOfLE i).op (powerSectionAt L U s n) =
      (power L n).presheaf.map (homOfLE j).op (powerSectionAt L V t n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    change X.presheaf.map (homOfLE i).op (1 : Γ(X, U)) = X.presheaf.map (homOfLE j).op (1 : Γ(X, V))
    rw [map_one, map_one]
  | succ n ih =>
    let N := power L n
    have h (B : X.Opens) (k : W ≤ B) (b : Γ(L, B)) :
        (power L (n + 1)).presheaf.map (homOfLE k).op (powerSectionAt L B b (n + 1)) =
          tensorSectionAt N L W (N.presheaf.map (homOfLE k).op (powerSectionAt L B b n))
            (L.presheaf.map (homOfLE k).op b) :=
      tensorSection_restriction X N L B W k _ _
    rw [h U i, h V j, ← ha, ← ih, pow_succ, mul_smul]
    exact ((tensorSection_smul_left X N L W (a ^ n) _ _).trans
      (congrArg (fun z ↦ a ^ n • z) (tensorSection_smul_right X N L W a _ _))).symm

variable {k : Type} [NormedField k] {Y : Over (Spec (.of k))} (f : Y.left ⟶ X) (p : Point k Y)

private abbrev value {B : X.Opens} (s : Γ(L, B)) (h : f p.schemePoint ∈ B) :=
  evaluateSection k Y ((Scheme.Modules.pullback f).obj L) (pb f L B s) p h

-- Evaluate a relation valid only on the intersection, using the same scalar for every line.
private theorem value_relation (i : W ≤ U) (j : W ≤ V) (s : Γ(L, U)) (t : Γ(L, V))
    (a : Γ(X, W)) (ha : a • L.presheaf.map (homOfLE i).op s = L.presheaf.map (homOfLE j).op t)
    (hw : f p.schemePoint ∈ W) :
    value f p t (j hw) =
      completionUnit k Y p (Y.left.evaluation (f ⁻¹ᵁ W) p.schemePoint hw (f.app W a)) •
        value f p s (i hw) := by
  let i' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := fun _ h ↦ i h
  let j' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V := fun _ h ↦ j h
  refine scaled_value i' j' (pb f L U s) (pb f L V t) (f.app W a) ?_ p hw
  rw [pb_eq_unit, pb_eq_unit]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L
  have H := congrArg (η.app W) ha
  rw [η.app_smul] at H
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback f).obj L, f ⁻¹ᵁ W) ↦ f.app W a • z)
    (NatTrans.naturality_apply η.mapPresheaf (homOfLE i).op s).symm).trans
      (H.trans (NatTrans.naturality_apply η.mapPresheaf (homOfLE j).op t))

-- A frame cannot vanish after pullback: even a known nonzero pulled-back frame
-- would then vanish on the overlap.
private theorem value_frame_ne_zero (hL : IsLineBundle L) {s : Γ(L, U)} (hs : IsFrameOn s U)
    (hu : f p.schemePoint ∈ U) : value f p s hu ≠ 0 := by
  obtain ⟨V, hv, t, _, ht⟩ := pulled_frames f L hL p.schemePoint
  obtain ⟨d, hd⟩ := coord_frame p hv (pb f L V t) ht
  obtain ⟨a, ha, _⟩ := hs.existsUnique (W := U ⊓ V) inf_le_left inf_le_left
    (L.presheaf.map (homOfLE inf_le_right).op t)
  have h := value_relation f p inf_le_left inf_le_right s t a ha ⟨hu, hv⟩
  intro hz
  rw [hz, smul_zero] at h
  change d (value f p t hv) = 1 at hd
  rw [h, map_zero] at hd
  exact zero_ne_one hd

private theorem exists_power (L : X.Modules) (hL : IsLineBundle L) (n : ℕ) :
    ∃ g : Fibre k Y ((Scheme.Modules.pullback f).obj L) p →
        Fibre k Y ((Scheme.Modules.pullback f).obj (power L n)) p,
      (∀ (a : CompletedResidue k Y p) z, g (a • z) = a ^ n • g z) ∧
      (∀ (V : X.Opens) (t : Γ(L, V)) (hv : f p.schemePoint ∈ V),
        g (value f p t hv) = value f p (powerSectionAt L V t n) hv) ∧
      ∀ z, z ≠ 0 → g z ≠ 0 := by
  obtain ⟨U, hu, s, hs, hs'⟩ := pulled_frames f L hL p.schemePoint
  obtain ⟨e, he⟩ := coord_frame p hu (pb f L U s) hs'
  change e (value f p s hu) = 1 at he
  refine ⟨fun z ↦ e z ^ n • value f p (powerSectionAt L U s n) hu, ?_, ?_, ?_⟩
  · intro a z
    dsimp only
    rw [map_smul, smul_eq_mul, mul_pow, mul_smul]
  · intro V t hv
    dsimp only
    obtain ⟨a, ha, _⟩ := hs.existsUnique (W := U ⊓ V) inf_le_left inf_le_left
      (L.presheaf.map (homOfLE inf_le_right).op t)
    have hw : f p.schemePoint ∈ U ⊓ V := ⟨hu, hv⟩
    rw [value_relation f p inf_le_left inf_le_right s t a ha hw, map_smul, he, smul_eq_mul, mul_one,
      value_relation f p inf_le_left inf_le_right _ _ _
        (power_relation inf_le_left inf_le_right s t a ha n) hw, map_pow, map_pow, map_pow]
  · intro z hz
    exact smul_ne_zero (pow_ne_zero n (e.map_ne_zero_iff.mpr hz))
      (value_frame_ne_zero f p (hL.power n) (power_frame hs n) hu)

open PlacewiseMetrizedLineModels

/-- All original line powers retain their actual local section and completed scalar maps. -/
public def allPlacePower {K : Type} [Field K] (A : AdelicField K)
    (X : Over (Spec (.of K))) (L : X.left.Modules) (hL : IsLineBundle L) (n : ℕ) :
    MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics.AllPlacePower
      (A := A) (X := X) (L := L) n := by
  choose g hg hs hn using fun (v : A.places) (p : Point (A.completion v) (placeScheme A X v)) ↦
    exists_power (placeProjection A X v) p L hL n
  exact {
    map := g
    homogeneous := hg
    section_normalized := fun U s v p hp ↦ hs v p U s hp
    nonzero := fun _ ↦ hn }

end WantedExt.AlgebraicGeometry.RationalAdelicModelOperations
