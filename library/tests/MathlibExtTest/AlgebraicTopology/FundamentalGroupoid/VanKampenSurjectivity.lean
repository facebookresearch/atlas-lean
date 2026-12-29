/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open FundamentalGroup Set TopologicalSpace

variable {X ι : Type*} [TopologicalSpace X] (U : ι → Opens X) {x : X} (hx : ∀ i, x ∈ U i)
  (hcover : IsOpenCover U) (hinter : ∀ i j, IsPathConnected ((U i : Set X) ∩ U j))

-- Agreement on each member determines a homomorphism out of the global fundamental group.
example {G : Type*} [Group G] (f g : FundamentalGroup X x →* G)
    (h : ∀ i, f.comp (map (ContinuousMap.subtypeVal (U i : Set X)) ⟨x, hx i⟩) =
      g.comp (map (ContinuousMap.subtypeVal (U i : Set X)) ⟨x, hx i⟩)) : f = g := by
  apply (MonoidHom.cancel_right (vanKampen_surjective U hx hcover fun i j _ ↦ hinter i j)).mp
  apply Monoid.CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro a
  exact DFunLike.congr_fun (h i) a

-- The loop decomposition forces the global group to be trivial if all local groups are trivial.
example [∀ i, SimplyConnectedSpace (U i)] (p : Path x x) : fromPath (.mk p) = 1 := by
  obtain ⟨w, hw⟩ := exists_prod_loops_of_openCover U hx hcover (fun i j _ ↦ hinter i j) p
  rw [← hw]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨⟨i, q⟩, _, rfl⟩ := List.mem_map.mp ha
  change map (ContinuousMap.subtypeVal (U i : Set X)) (⟨x, hx i⟩ : U i) (fromPath (.mk q)) = 1
  exact (congrArg _ (Subsingleton.elim (fromPath (.mk q)) 1)).trans (map_one _)
