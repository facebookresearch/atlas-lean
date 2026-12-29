/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic

/-! # Reading a section of the path-space homotopy fiber

Private pullback assembly follows the coordinate construction of ATLAS #33932 and #51124.
-/
noncomputable section
open TopCat CategoryTheory CategoryTheory.Limits ContinuousMap Topology
universe u

namespace PathFiberSection
variable {X G : TopCat.{u}} [One G] (f : X ⟶ G)
local notation "F" => homotopyFiber f 1
local notation "π" => homotopyFiberToTotal f 1
local notation "Sec" => {s : C(X, F) // Function.RightInverse s π}

public def trace : C(F, C(unitInterval, G)) := ⟨fun z ↦ (homotopyFiberPath f 1 z).comp
  (ContinuousMap.ofClass TopCat.I.homeomorph.symm), (continuous_precomp _).comp
    (homotopyFiberPath f 1).hom.continuous⟩

public theorem trace_apply (z : F) (t : unitInterval) : trace f z t = homotopyFiberPath f 1 z
    (TopCat.I.homeomorph.symm t) := by rfl

public theorem trace_start (z : F) : trace f z 0 = f (π z) := by
  rw [trace_apply, show TopCat.I.homeomorph.symm 0 = 0 by apply TopCat.I.homeomorph.injective; simp]
  exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (TopCat.const 1)) z

public theorem trace_end (z : F) : trace f z 1 = 1 := by
  rw [trace_apply, show TopCat.I.homeomorph.symm 1 = 1 by apply TopCat.I.homeomorph.injective; simp]
  exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (TopCat.const 1)) z
variable {W : TopCat.{u}} (a : C(W, X)) (p : C(W, C(unitInterval, G)))
    (h₀ : ∀ w, p w 0 = f (a w)) (h₁ : ∀ w, p w 1 = 1)

private def assemble : W ⟶ F := by
  let q : W ⟶ pathObject G := ofHom ⟨fun w ↦ (p w).comp (ContinuousMap.ofClass TopCat.I.homeomorph),
    (continuous_precomp _).comp p.continuous⟩
  let star : W ⟶ TopCat.of PUnit := TopCat.const PUnit.unit
  refine pullback.lift (prod.lift (ofHom a) star) q ?_
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
    rw [← Category.assoc, prod.lift_fst]
    apply ConcreteCategory.hom_ext; intro w; change f (a w) = p w (TopCat.I.homeomorph.{u} 0)
    simp [h₀]
  · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd]
    rw [← Category.assoc, prod.lift_snd]
    apply ConcreteCategory.hom_ext; intro w; change 1 = p w (TopCat.I.homeomorph.{u} 1); simp [h₁]

public def assembleFamily : C(W, F) := (assemble f a p h₀ h₁).hom

public theorem assemble_base (w : W) : π (assembleFamily f a p h₀ h₁ w) = a w := by
  have e : assemble f a p h₀ h₁ ≫ π = ofHom a := by
    simp [assemble, homotopyFiberToTotal, homotopyPullbackLeft]
  exact ConcreteCategory.congr_hom e w

public theorem assemble_trace (w : W) : trace f (assembleFamily f a p h₀ h₁ w) = p w := by
  let q : W ⟶ pathObject G := ofHom ⟨fun w ↦ (p w).comp (ContinuousMap.ofClass TopCat.I.homeomorph),
    (continuous_precomp _).comp p.continuous⟩
  have e : assemble f a p h₀ h₁ ≫ homotopyFiberPath f 1 = q := by
    simp [assemble, q, homotopyFiberPath, homotopyPullbackPath]
  ext t; rw [trace_apply]
  have h := DFunLike.congr_fun (ConcreteCategory.congr_hom e w) (TopCat.I.homeomorph.symm t)
  change homotopyFiberPath f 1 (assembleFamily f a p h₀ h₁ w) (TopCat.I.homeomorph.symm t) =
    p w (TopCat.I.homeomorph.{u} (TopCat.I.homeomorph.symm t)) at h
  rwa [TopCat.I.homeomorph.apply_symm_apply] at h

public theorem point_ext {z v : F} (hx : π z = π v) (hp : trace f z = trace f v) : z = v := by
  apply (homeoOfIso (pullbackIsoProdSubtype _ _)).injective
  apply Subtype.ext; apply Prod.ext
  · apply (homeoOfIso (prodIsoProd X (TopCat.of PUnit))).injective
    exact Prod.ext hx (Subsingleton.elim ..)
  · apply ContinuousMap.ext; intro t; change homotopyFiberPath f 1 z t = homotopyFiberPath f 1 v t
    simpa only [trace_apply, TopCat.I.homeomorph.symm_apply_apply] using DFunLike.congr_fun hp
      (TopCat.I.homeomorph t)

/-- **Sections of the homotopy fiber are homotopies to the chosen identity point.**
The projection of the path-space homotopy fiber over the point $1$ has a strict continuous
section exactly when the defining map is homotopic to the constant map with that value.
No continuity of group operations is needed for this equivalence.

Source: The path-space model follows A. Hatcher, *Algebraic Topology*, author's online
edition, §4.3, p. 407. The section criterion is derived here for this model
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem section_iff : Nonempty Sec ↔ f.hom.Homotopic (.const X (1 : G)) := by
  constructor
  · rintro ⟨s⟩; let h := ((trace f).comp s.val).uncurry.comp ContinuousMap.prodSwap
    exact ⟨⟨h, fun x ↦ (trace_start f (s.val x)).trans (congrArg f (s.2 x)), fun x ↦ trace_end f
      (s.val x)⟩⟩
  · rintro ⟨H⟩; let p := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
    exact ⟨⟨assembleFamily f (.id X) p H.apply_zero H.apply_one, fun x ↦ assemble_base f _ _ _ _ x⟩⟩

end PathFiberSection
end
