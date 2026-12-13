/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.FiberBundle.QuaternionicSpan.Charts

/-! # The unit-sphere quotient underlying the quaternionic span bundle -/

public noncomputable section
open Function Set Metric Topology
open scoped LinearAlgebra.Projectivization Quaternion

namespace Projectivization.QuaternionicSpan

variable {ι : Type} [Fintype ι]
local notation "line" => CellAttachment.attaching (EuclideanSpace ℂ (ι × Fin 2))

private lemma sum_normSq (v : EuclideanSpace ℂ (ι × Fin 2)) :
    ∑ i, Quaternion.normSq (block v i) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.sum_univ_two]; exact normSq_quaternion _

private lemma sphere_line_eq (u v : sphere (0 : EuclideanSpace ℂ (ι × Fin 2)) 1) : line u = line v ↔
    ∃ c : Circle, (c : ℂ) • v.val = u.val := by
  change mk ℂ _ _ = mk ℂ _ _ ↔ _
  rw [mk_eq_mk_iff']; constructor
  · rintro ⟨c,h⟩; have hn := congrArg norm h
    rw [norm_smul, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one] at hn
    exact ⟨⟨c,mem_sphere_zero_iff_norm.mpr hn⟩,h⟩
  · rintro ⟨c,h⟩; exact ⟨c,h⟩

/-- **The quaternionic span projection factors the Hopf projection by unit complex scalars.**
On the unit sphere in $\mathbb C^{2(n+1)}$, sending a vector to its complex line is a
quotient map whose fibres are precisely the unit complex scalar orbits. Composing with
quaternionic span sends the same vector, in paired coordinates, to its right quaternionic
line. Two unit vectors have the same image under the composite exactly when they differ by
a single unit quaternion multiplying every coordinate on the right.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.2, Exercise 35, printed p. 392. Examples 4.44 and 4.46, pp. 377–378, describe the
complex and quaternionic sphere projections; the formula above uses right quaternionic lines. -/
theorem sphere_quotient : IsQuotientMap line ∧
    (∀ u v : sphere (0 : EuclideanSpace ℂ (ι × Fin 2)) 1,
      line u = line v ↔ ∃ c : Circle, (c : ℂ) • v.val = u.val) ∧
    (∀ u : sphere (0 : EuclideanSpace ℂ (ι × Fin 2)) 1, projection (line u) = mk ℍᵐᵒᵖ (block u.val)
      (block_ne_zero (ne_zero_of_mem_unit_sphere u))) ∧
    (∀ u v : sphere (0 : EuclideanSpace ℂ (ι × Fin 2)) 1,
      projection (line u) = projection (line v) ↔
      ∃ c : sphere (0 : ℍ) 1, ∀ i, block v.val i * c.val = block u.val i) := by
  have compactSphere : CompactSpace (sphere (0 : EuclideanSpace ℂ (ι × Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc := (CellAttachment.attaching (EuclideanSpace ℂ (ι × Fin 2))).continuous
  refine ⟨hc.isClosedMap.isQuotientMap hc (fun p => exists_mk_sphere_eq p),
    sphere_line_eq, fun u => projection_mk u.val _, fun u v => ?_⟩
  simp only [CellAttachment.attaching, ContinuousMap.coe_mk, projection_mk, mk_eq_mk_iff']
  constructor
  · rintro ⟨a,ha⟩
    have e (i : ι) : block v.val i * a.unop = block u.val i := congrFun ha i
    have hu := sum_normSq u.val; have hv := sum_normSq v.val
    simp only [norm_eq_of_mem_sphere, one_pow] at hu hv
    simp_rw [← e, map_mul] at hu
    rw [← Finset.sum_mul, hv, one_mul, Quaternion.normSq_eq_norm_mul_self] at hu
    exact ⟨⟨a.unop, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg a.unop])⟩,e⟩
  · rintro ⟨a,h⟩; exact ⟨MulOpposite.op a.val, funext h⟩

end Projectivization.QuaternionicSpan
