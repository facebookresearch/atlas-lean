/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SphereLowerHomotopy

/-! # Tests for homotopy groups below the dimension of a sphere -/

open Metric ContinuousMap Set Topology SphereLowerHomotopy
open scoped unitInterval Topology.Homotopy

namespace MathlibExtTest.SphereLowerHomotopy

private noncomputable abbrev S (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

-- Prepending zero embeds the two-sphere as the equator of the three-sphere.
private noncomputable def equator : C(S 2, S 3) := by
  let e (x : S 2) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Fin.cons 0 x.val.ofLp)
  have he : Continuous e := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    Fin.cases continuous_const
      (fun j ↦ (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val) i)
  refine ⟨fun x ↦ ⟨e x, mem_sphere_zero_iff_norm.mpr ?_⟩, he.subtype_mk _⟩
  have h : ‖e x‖ ^ 2 = ‖x.val‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, e, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [norm_eq_of_mem_sphere x] at h; nlinarith [norm_nonneg (e x)]

-- Although injective, this particular map is null; its contraction fixes a prescribed pole.
example (a : S 2) :
    Function.Injective equator ∧ equator.HomotopicRel (.const _ (equator a)) {a} := by
  refine ⟨?_, homotopicRel_const_of_sphere_dim_lt (by decide : 2 < 3) equator a⟩
  intro x y h; apply Subtype.ext; ext i
  exact congrArg (fun z : S 3 ↦ z.val i.succ) h

-- In positive degree the unique class is the group identity, and the nullhomotopy can
-- be chosen stationary on the whole boundary, not just at one vertex of the cube.
example (b : S 3) (p : Ω^ (Fin 2) (S 3) b) :
    (⟦p⟧ : π_ 2 (S 3) b) = (1 : π_ 2 (S 3) b) ∧
    ∃ H : (p.1).HomotopyRel (GenLoop.const (x := b)).1
      (Cube.boundary (Fin 2)), ∀ t x, x ∈ Cube.boundary (Fin 2) → H (t, x) = b := by
  have sub := subsingleton_homotopyGroup_sphere (by decide : 2 < 3) b
  obtain ⟨H⟩ := genLoop_null_of_lt_finrank (by simp : 2 + 1 < Module.finrank ℝ
    (EuclideanSpace ℝ (Fin (3 + 1)))) p
  exact ⟨sub.elim _ _, H, fun t x hx ↦ (H.prop' t x hx).trans (GenLoop.boundary p x hx)⟩

-- The lower endpoint includes degree zero: any two points of the circle give the same
-- component, without interpreting degree zero as a group.
example (x y : S 1) : Joined x y := by
  have h := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton_congr.mp
    (subsingleton_homotopyGroup_sphere (by decide : 0 < 1) x)
  exact Quotient.exact (h.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))

end MathlibExtTest.SphereLowerHomotopy
