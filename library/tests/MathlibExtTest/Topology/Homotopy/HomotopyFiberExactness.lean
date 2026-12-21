/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.HomotopyFiberExactness
import MathlibExt.Topology.Homotopy.SerreFibration
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests for exactness of the compact-open homotopy fiber
-/

open CategoryTheory TopCat ContinuousMap HomotopyGroup
open scoped Topology

namespace MathlibExtTest.HomotopyFiberExactness

private abbrev S := TopCat.of (AddCircle (1 : ℝ))
private abbrev x₀ : S := (0 : AddCircle (1 : ℝ))

private abbrev inImage (f : S ⟶ S) (a : π_ 1 S x₀) : Prop :=
  a ∈ (mapOfEqMonoidHom (N := Fin 1) (homotopyFiberToTotal f (f x₀)).hom
    (homotopyFiberBase_total f x₀)).range

-- The same winding-one class lifts over the constant circle map but not over the identity.
-- Thus the range test distinguishes maps on a specific nonidentity element.
example : ∃ a : π_ 1 S x₀, inImage (TopCat.const x₀) a ∧ ¬ inImage (𝟙 S) a := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let w := (pi1MulEquivFundamentalGroup (X := AddCircle (1 : ℝ)) (x := x₀)).trans
    (AddCircle.windingNumberIso x₀)
  let a := w.symm (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨a, ?_, ?_⟩
  · unfold inImage
    rw [homotopyFiber_range_eq_ker (TopCat.const x₀ : S ⟶ S) 0 x₀]
    change mapOfEq (N := Fin 1) (ContinuousMap.const S x₀) (x := x₀) rfl a = 1
    generalize a = b; induction b using Quotient.inductionOn with | _ p =>
      exact congrArg Quotient.mk' (GenLoop.ext _ (GenLoop.const (x := x₀)) (fun _ ↦ rfl))
  · unfold inImage
    rw [homotopyFiber_range_eq_ker (𝟙 S) 0 x₀]
    change mapOfEq (ContinuousMap.id S) (x := x₀) rfl a ≠ 1
    rw [mapOfEq_id]; intro h
    have h' : Multiplicative.ofAdd (1 : ℤ) = 1 :=
      (w.apply_symm_apply _).symm.trans ((congrArg w h).trans w.map_one)
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg (fun v : Multiplicative ℤ ↦ v.toAdd) h')

-- Even for a map that is not assumed to be a fibration, the projection of its homotopy fiber
-- passes the disk homotopy-lifting test, with an arbitrary prescribed lift at time zero.
example {X B : TopCat} (f : X ⟶ B) (b : B) :
    (homotopyFiberToTotal f b).hom.IsSerreFibration := by
  intro n k h h₀
  let g := h.comp (⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩ : C(_, _))
  let H : ((homotopyFiberToTotal f b).hom.comp k).Homotopy g :=
    { toContinuousMap := h, map_zero_left := h₀, map_one_left := fun _ ↦ rfl }
  obtain ⟨K, hK, hproj⟩ := homotopyFiberToTotal_lifts_homotopy f b k H
  exact ⟨K, hK, fun z ↦ hproj z.1 z.2⟩

-- Exactness at the fiber supplies a class of actual loops in B when a projected class dies.
example {X B : TopCat} (f : X ⟶ B) (x : X) (n : ℕ)
    (a : π_ (n + 1) (homotopyFiber f (f x)) (homotopyFiberBase f x))
    (h : mapOfEq (homotopyFiberToTotal f (f x)).hom (homotopyFiberBase_total f x) a = 1) :
    ∃ l : π_ (n + 1) (Path (f x) (f x)) (Path.refl _),
      mapOfEq (loopToHomotopyFiber f x) (loopToHomotopyFiber_refl f x) l = a := by
  change a ∈ (mapOfEqMonoidHom (N := Fin (n + 1)) (loopToHomotopyFiber f x)
    (loopToHomotopyFiber_refl f x)).range
  rw [loopToHomotopyFiber_range_eq_ker]; exact h

-- With two discrete source points and terminal target, the component over the other point
-- is genuinely absent from the image of the loop-space inclusion.
example : let f : TopCat.of Bool ⟶ TopCat.of Unit := TopCat.const ()
    ZerothHomotopy.mk (homotopyFiberBase f true) ∉
      Set.range (zerothHomotopyMap (ofHom (loopToHomotopyFiber f false))) := by
  intro f hc
  rw [loopToHomotopyFiber_range_components] at hc
  change ZerothHomotopy.mk (homotopyFiberToTotal f (f false) (homotopyFiberBase f true)) =
    ZerothHomotopy.mk false at hc
  have he := (homotopyFiberBase_total f true)
  change homotopyFiberToTotal f (f false) (homotopyFiberBase f true) = true at he
  rw [he] at hc
  obtain ⟨p⟩ := (Quotient.exact hc : Joined true false)
  have h := (isPreconnected_range p.continuous).subsingleton
    (Set.mem_range_self (f := ⇑p) 0) (Set.mem_range_self (f := ⇑p) 1)
  exact Bool.noConfusion (p.source.symm.trans (h.trans p.target))

end MathlibExtTest.HomotopyFiberExactness
