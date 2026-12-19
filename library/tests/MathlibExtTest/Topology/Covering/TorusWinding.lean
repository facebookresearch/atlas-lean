/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.TorusWinding

open Set FundamentalGroup UnitAddTorus unitInterval

-- One formula works for positive, negative, and infinitely many nonzero coordinates.
-- Start at an arbitrary real lift, not necessarily the origin.
example {ι : Type*} (a : ι → ℝ) (n : ι → ℤ) :
    let x : UnitAddTorus ι := fun i ↦ (a i : UnitAddCircle)
    let c : Path x x := Path.pi (fun i ↦ AddCircle.zsmulLoop 1 (a i) (n i))
    (windingEquiv x (fromPath (.mk c))).toAdd = n := by
  dsimp only
  let Γ : C(I, ι → ℝ) := ⟨fun t i ↦ n i • (t.val * 1) + a i, by fun_prop⟩
  funext i
  have h := windingEquiv_of_lift (Path.pi (fun j ↦ AddCircle.zsmulLoop 1 (a j) (n j))) Γ rfl i
  change (↑_ : ℝ) = n i • ((1 : I).val * 1) + a i - (n i • ((0 : I).val * 1) + a i) at h
  exact Int.cast_inj.mp (by simpa using h : (_ : ℝ) = (n i : ℝ))

-- Distinct starting lifts over the same point undergo the same displacement, never its negative.
example {ι : Type*} [Finite ι] (x : UnitAddTorus ι) (g : FundamentalGroup (UnitAddTorus ι) x) :
    let p (v : ι → ℝ) : UnitAddTorus ι := fun i ↦ (v i : UnitAddCircle)
    ∃ hp : IsCoveringMap p, ∀ (e : p ⁻¹' {x}) (i : ι),
      (hp.monodromy g.asHom e).val i - e.val i = ((windingEquiv x g).toAdd i : ℝ) := by
  obtain ⟨_, _, hp, D, hD, he⟩ := exists_universalCover_deckEquiv (ι := ι)
  refine ⟨hp, fun e i ↦ ?_⟩
  rw [he]
  exact (congrArg (· - e.val i) (hD (windingEquiv x g).toAdd e.val i)).trans
    (add_sub_cancel_right ..)

-- Every deck transformation is a translation, with a unique integer vector.
example {ι : Type*} [Finite ι]
    (h : deck (fun v : ι → ℝ ↦ (fun i ↦ (v i : UnitAddCircle)))) :
    ∃! n : ι → ℤ, ∀ (v : ι → ℝ) (i : ι), (h • v) i = (n i : ℝ) + v i := by
  obtain ⟨_, _, _, D, hD, _⟩ := exists_universalCover_deckEquiv (ι := ι)
  obtain ⟨m, rfl⟩ := D.surjective h
  refine ⟨m.toAdd, hD m.toAdd, fun n hn ↦ ?_⟩
  funext i
  have he := (hn 0 i).symm.trans (hD m.toAdd 0 i)
  exact Int.cast_inj.mp (add_right_cancel he)
