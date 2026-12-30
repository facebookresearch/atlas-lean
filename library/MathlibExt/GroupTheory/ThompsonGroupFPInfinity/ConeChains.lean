/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InverseCone

/-!
# Integral chains in the inverse cone

Flatten the coefficients of a free group-ring chain to integer coefficients
indexed by a cube and a vertex. Under this identification the inverse cone
is the image of the basis injection sending `u` to the vertex `u⁻¹`.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical

open ThompsonPL ThompsonPositive

/-- Index of an inverse-supported cube, with the positive coordinate of its base vertex. -/
abbrev ConeCell (n : ℕ) := Label n × PositiveMonoid

/-- Integral chains of inverse-supported cubes. -/
abbrev ConeChains (n : ℕ) := ConeCell n →₀ ℤ

/-- The underlying integral basis of the free group-ring chains. -/
def flatten (n : ℕ) : Chains n ≃ₗ[ℤ] ((Label n × splitGroup) →₀ ℤ) :=
  (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ)).trans
    (Finsupp.curryLinearEquiv ℤ).symm

/-- The basis injection into the translated cubes. -/
def coneEmb (n : ℕ) : ConeCell n ↪ Label n × splitGroup where
  toFun p := (p.1, (ofPositive p.2)⁻¹)
  inj' := by
    rintro ⟨σ, u⟩ ⟨τ, v⟩ h
    change (σ, (ofPositive u)⁻¹) = (τ, (ofPositive v)⁻¹) at h
    exact Prod.ext (Prod.mk.inj h).1 (ofPositive_injective (inv_injective (Prod.mk.inj h).2))

/-- Include the integral inverse-cone chains into the group-ring complex. -/
def includeCone (n : ℕ) : ConeChains n →ₗ[ℤ] Chains n :=
  (flatten n).symm.toLinearMap.comp (Finsupp.lmapDomain ℤ ℤ (coneEmb n))

/-- The inverse-cone inclusion has no kernel. -/
theorem includeCone_injective (n : ℕ) : Function.Injective (includeCone n) :=
  (flatten n).symm.injective.comp (Finsupp.mapDomain_injective (coneEmb n).injective)

/-- Every chain supported on the inverse monoid has a unique integral coordinate lift. -/
theorem exists_coneLift {n : ℕ} {x : Chains n} (h : InInverseCone x) :
    ∃! c, includeCone n c = x := by
  have e : flatten n x ∈ Set.range (Finsupp.embDomain (coneEmb n)) := by
    apply (Finsupp.mem_range_embDomain_iff ..).mpr
    rintro ⟨σ, g⟩ hg
    have hv : flatten n x (σ, g) ≠ 0 := Finsupp.mem_support_iff.mp hg
    obtain ⟨u, hu⟩ := h σ g hv
    exact ⟨(σ, u), Prod.ext rfl hu.symm⟩
  obtain ⟨c, hc⟩ := e
  have he : includeCone n c = x := by
    apply (flatten n).injective
    change flatten n ((flatten n).symm _) = _
    rw [LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply, ← Finsupp.embDomain_eq_mapDomain]
    exact hc
  exact ⟨c, he, fun d hd ↦ includeCone_injective n (hd.trans he.symm)⟩

/-- One coordinate of an inverse-cone chain represents one monomial in the group ring. -/
theorem includeCone_single {n : ℕ} (c : ConeCell n) (r : ℤ) :
    includeCone n (Finsupp.single c r) = Finsupp.single c.1 (MonoidAlgebra.single
      (ofPositive c.2)⁻¹ r) := by
  apply (flatten n).injective
  change flatten n ((flatten n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  ext ⟨σ, g⟩
  classical
  change Finsupp.single (c.1, (ofPositive c.2)⁻¹) r (σ, g) =
    ((Finsupp.single c.1 (MonoidAlgebra.single (ofPositive c.2)⁻¹ r)) σ).coeff g
  rcases c with ⟨τ, u⟩
  by_cases h : τ = σ <;> by_cases k : (ofPositive u)⁻¹ = g <;>
    simp [MonoidAlgebra.coeff_single, h, k]

/-- A one face moves the positive base by left multiplication; a zero face leaves it alone. -/
def coneFace {n : ℕ} (k : Fin (n + 1)) (a : Bool) (c : ConeCell (n + 1)) : ConeCell n :=
  (faceLabel c.1 k a, if a then gen (c.1 k + k.val) * c.2 else c.2)

/-- The boundary with integer coefficients before embedding the cone. -/
def coneBoundary (n : ℕ) : ConeChains (n + 1) →ₗ[ℤ] ConeChains n :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • (Finsupp.lmapDomain ℤ ℤ (coneFace i true) -
    Finsupp.lmapDomain ℤ ℤ (coneFace i false))

private theorem includeCone_face {n : ℕ} (k : Fin (n + 1)) (a : Bool) (c : ConeCell (n + 1))
    (r : ℤ) : includeCone n (Finsupp.single (coneFace k a c) r) =
      faceMap k a (includeCone (n + 1) (Finsupp.single c r)) := by
  rw [includeCone_single, includeCone_single]
  simp only [faceMap, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]
  cases a <;> simp [coneFace, faceCoeff, map_mul, mul_inv_rev]

/-- Taking the cone boundary and then including agrees with taking the group-ring boundary. -/
theorem includeCone_boundary {n : ℕ} (x : ConeChains (n + 1)) :
    includeCone n (coneBoundary n x) = boundary n (includeCone (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c r =>
    simp only [coneBoundary, boundary, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum,
      map_zsmul, map_sub,
      includeCone_face, diffFace]

/-- Consecutive cone boundaries vanish. -/
theorem coneBoundary_squared {n : ℕ} (x : ConeChains (n + 2)) :
    coneBoundary n (coneBoundary (n + 1) x) = 0 := by
  apply includeCone_injective n
  rw [includeCone_boundary, includeCone_boundary, map_zero]
  exact DFunLike.congr_fun (boundary_squared n) _

end ThompsonCubical
