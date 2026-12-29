/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.NullAspherical
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

noncomputable section
open NullifyingCover
open ContinuousMap Function Topology

-- Without any local condition on the source, a homotopy cannot turn a map that does not
-- lift into one that does: this uses a homotopy rather than equality of induced groups.
example {A E Y : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
    [ContractibleSpace E] (p : C(E, Y)) (hp : IsCoveringMap p) (f g : C(A, Y)) (a : A)
    (e : p ⁻¹' {f a}) (eg : p ⁻¹' {g a}) (h : f.Homotopic g) :
    (∃ l : C(A, E), p.comp l = f) ↔ ∃ l : C(A, E), p.comp l = g := by
  rw [← null_iff_lift p hp f a e, ← null_iff_lift p hp g a eg]
  exact ⟨fun hn ↦ hn.of_homotopic h, fun hn ↦ hn.of_homotopic h.symm⟩

-- With abelian target group, a connected CW source with trivial abelianization gives null maps.
example {A E Y G : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
    [CommGroup G] [T2Space A] [ConnectedSpace A] [CWComplex (Set.univ : Set A)]
    [PathConnectedSpace Y] [ContractibleSpace E] (p : C(E, Y)) (hp : IsCoveringMap p) (f : C(A, Y))
    (a : A) (y : Y) (e : FundamentalGroup Y y ≃* G)
    [Subsingleton (Group.Abelianization (FundamentalGroup A a))] : f.Nullhomotopic := by
  apply cw_null p hp f a y e
  intro k; apply MonoidHom.ext; intro g
  have h := congrArg (Group.Abelianization.lift k)
    (Subsingleton.elim (Group.Abelianization.of g)
      (1 : Group.Abelianization (FundamentalGroup A a)))
  exact h.trans (map_one _)

end
