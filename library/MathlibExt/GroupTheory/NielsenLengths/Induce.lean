/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Category.Grp.Injective
import MathlibExt.NumberTheory.ModularForms.CoeffHecke

/-!
# Inducing a real character from a finite-index subgroup

Positive ℤ-rank of the abelianization supplies a copy of the integers.
Extend the inclusion of this copy into the reals by divisibility. The induced
affine action on real functions on the left cosets has no fixed point, as one
sees by restricting to the stabilizer of a single coordinate.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths

variable {G : Type} [Group G]

/-- If the abelianization of a group has positive ℤ-rank, an additive
real character on the group takes the value one somewhere. The extension
from an infinite cyclic group uses `Module.Baer.of_divisible`. -/
theorem character_of_rank (pos : 0 < Module.rank ℤ (Additive (Group.Abelianization G))) :
    ∃ χ : G → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧ ∃ g, χ g = 1 := by
  have h := mt rank_eq_zero_iff.mpr pos.ne'
  push Not at h
  obtain ⟨x,hx⟩ := h
  let i := LinearMap.toSpanSingleton ℤ _ x
  have inj : Function.Injective i := by
    intro a b eq
    by_contra ne
    exact hx (a - b) (sub_ne_zero.mpr ne) (by rw [sub_smul]; exact sub_eq_zero.mpr eq)
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible ℝ).injective.out i inj
    (LinearMap.toSpanSingleton ℤ ℝ 1)
  refine ⟨fun g => f (Additive.ofMul (Group.Abelianization.of g)), fun a b => ?_, ?_⟩
  · simp only [map_mul, ofMul_mul, map_add]
  · obtain ⟨g,hg⟩ := Group.Abelianization.surjective_of G x.toMul
    refine ⟨g, ?_⟩
    simp only [hg, ofMul_toMul]
    simpa [i] using hf 1

/-- A real orthogonal representation together with a vector-valued cocycle. -/
structure Displacement (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Linear action of the group. -/
  act : G →* (E ≃ₗᵢ[ℝ] E)
  /-- Translation part at the origin. -/
  vec : G → E
  /-- Compatibility of translation with multiplication. -/
  mul : ∀ g h, vec (g * h) = vec g + act g (vec h)

private def cosetAction (H : Subgroup G) [Fintype (G ⧸ H)] :
    G →* (EuclideanSpace ℝ (G ⧸ H) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (G ⧸ H)) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (MulAction.toPerm g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro x
    change v ((1 : G)⁻¹ • x) = v x
    simp
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro x
    change v ((g * h)⁻¹ • x) = v (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

/-- A finite-index subgroup with abelianization of positive ℤ-rank gives
a real orthogonal action on a finite Euclidean coordinate space and a
cocycle whose affine action has no common fixed point. The construction
uses left cosets as coordinates and `HeckeEis.transferAux_mul` for the
cocycle law. -/
theorem induce (H : Subgroup G) [H.FiniteIndex]
    (pos : 0 < Module.rank ℤ (Additive (Group.Abelianization H))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (d : Displacement G (EuclideanSpace ℝ Ω)),
      ∀ v, ∃ g, d.vec g + d.act g v ≠ v := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨χ,mul,h,hh⟩ := character_of_rank pos
  let transfer (g : G) (x : G ⧸ H) := HeckeEis.transferAux H g (g⁻¹ • x)
  let d : Displacement G (EuclideanSpace ℝ (G ⧸ H)) :=
    { act := cosetAction H
      vec := fun g => WithLp.toLp 2 (fun x => χ (transfer g x))
      mul := by
        intro g k
        apply PiLp.ext
        intro x
        change χ (transfer (g * k) x) = χ (transfer g x) + χ (transfer k (g⁻¹ • x))
        unfold transfer
        rw [HeckeEis.transferAux_mul, mul, mul_inv_rev, mul_smul, smul_inv_smul] }
  refine ⟨G ⧸ H, inferInstance, d, fun v => ?_⟩
  let x : G ⧸ H := ↑(1 : G)
  let g := x.out * h.val * x.out⁻¹
  have fix : g⁻¹ • x = x := by
    have e : g⁻¹ * x.out = x.out * h.val⁻¹ := by simp [g, mul_assoc]
    calc
      _ = (↑(g⁻¹ * x.out) : G ⧸ H) := by
        change g⁻¹ • x = g⁻¹ • (↑x.out : G ⧸ H)
        rw [QuotientGroup.out_eq']
      _ = x := by
        rw [e, QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property)]
        exact Quotient.out_eq _
  have eval : transfer g x = h := by
    apply Subtype.ext
    rw [show (transfer g x : G) = _ from HeckeEis.coe_transferAux H g (g⁻¹ • x),
      smul_inv_smul, fix]
    simp [g, mul_assoc]
  refine ⟨g, fun eq => ?_⟩
  have e := congrArg (fun z : EuclideanSpace ℝ (G ⧸ H) => z x) eq
  change χ (transfer g x) + v (g⁻¹ • x) = v x at e
  rw [eval, hh, fix] at e
  exact one_ne_zero (add_eq_right.mp e)

end MathlibExt.NielsenLengths
