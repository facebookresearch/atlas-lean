/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CurveCommensurableFrames

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CurveFrameBoundary

universe u

-- On the puncture the two modified chart sections have the same restriction.
example {X : Scheme.{u}} [IsLocallyNoetherian X] {L : X.Modules}
    (D : Cover X) (x : D.Point) {a : Γ(L, D.U)} {b : Γ(L, D.V x)}
    (ha : IsFrameOn a D.U) (hb : IsFrameOn b (D.V x)) :
    ∃ c e : Γ(X, D.V x), (∀ r, c * r = 0 ↔ e * r = 0) ∧
      ∀ (W : X.Opens) (h : W ≤ D.V x) (k : W ≤ D.U),
        X.presheaf.map (homOfLE h).op c • res L k a = res L h (e • b) := by
  obtain ⟨c, e, _, _, he, h⟩ := exists_multipliers D x ha hb
  refine ⟨c, e, he, fun W hw hk ↦ ?_⟩
  have hi : W ≤ X.basicOpen (D.s x) := by rw [D.basic]; exact le_inf hw hk
  have heq := congrArg (res L hi) h
  rw [res_smul, res_res, res_res, ← CategoryTheory.comp_apply, ← Functor.map_comp] at heq
  exact heq

-- The identity comparison, including the case of an empty boundary.
example {X : Scheme.{u}} {L : X.Modules} (D : Cover X)
    {a : Γ(L, D.U)} (ha : IsFrameOn a D.U) {v : ∀ x, Γ(L, D.V x)}
    (hv : ∀ x, IsFrameOn (v x) (D.V x)) :
    ∃ (K : X.Modules) (i : K ⟶ L), Modification D i (fun _ ↦ 1) v := by
  have h (x : D.Point) : ∃ z : Γ(X, X.basicOpen (D.s x)),
      res L (X.basicOpen_le (D.s x)) ((1 : Γ(X, D.V x)) • v x) =
        z • res L (D.inside x) a := by
    rw [one_smul]
    obtain ⟨z, hz⟩ := (ha.bijective (D.inside x) (D.inside x)).surjective
      (res L (X.basicOpen_le (D.s x)) (v x))
    exact ⟨z, hz.symm⟩
  obtain ⟨K, i, _, hi, _⟩ := common_subsheaf D ha ha hv hv
    (c := fun _ ↦ 1) (e := fun _ ↦ 1) (fun _ _ ↦ Iff.rfl) (fun x ↦ by
      obtain ⟨z, hz⟩ := h x
      exact ⟨z, hz, hz⟩)
  exact ⟨K, i, hi⟩
