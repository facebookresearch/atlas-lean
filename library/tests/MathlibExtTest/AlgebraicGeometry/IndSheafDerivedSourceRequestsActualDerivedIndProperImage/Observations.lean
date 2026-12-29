/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Topology.Sheaves.Abelian
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Observations

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open MathlibExt.AlgebraicGeometry.IndSheafObservations

variable {k : Type} [Field k] {X : TopCat.{0}} {A : ℤ → X.Presheaf (ModuleCat.{0} k)}
  (d : ∀ i j, A i ⟶ A j) (i : ℤ) (U : Opens X)

example : invisible d (B := A) (fun _ => 0) i U = ⊤ := by
  apply top_unique
  apply le_invisible d _ (fun _ _ => ⊤)
  · intro j V s _
    exact LinearMap.mem_ker.mpr rfl
  all_goals intros; exact Submodule.mem_top

example : invisible d (fun j => 𝟙 (A j)) i U = ⊥ := by
  apply bot_unique
  intro s hs
  exact (Submodule.mem_bot k).mpr (observed d _ hs)

example (x : X) (hx : x ∈ U) (s : (A i).obj (op U))
    (h : s ∈ invisible d (B := A) (fun _ => 0) i U) (j : ℤ)
    (t : (A j).obj (op U)) (ht : (d j i).app (op U) t = s) :
    ∃ (V : Opens X) (hv : x ∈ V) (b : (A j).obj (op V)),
      b ∈ invisible d (B := A) (fun _ => 0) j V ∧
      (stalkFunctor (ModuleCat k) x).map (d j i) ((A j).germ V x hv b) =
        (A i).germ U x hx s := by
  apply stalk_primitive d _ x hx h ((A j).germ U x hx t)
  rw [stalkFunctor_map_germ_apply, ht]
