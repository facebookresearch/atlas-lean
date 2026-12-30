/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedScalarTermSources.Retraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Base change of the exterior annihilator

For a finite projective `R`-module `M`, the exterior-algebra base-change equivalence carries
`S ⊗[R] determinantModule R M` onto the determinant of `S ⊗[R] M`. The projection onto the
common kernel of wedge multiplication remains a projection onto that kernel after tensoring.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

open scoped TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The exterior annihilator of a finite projective module is itself finite projective. -/
public theorem determinantModule_finite_projective [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R (determinantModule R M) ∧ Module.Projective R (determinantModule R M) := by
  obtain ⟨p, hp, _⟩ := exists_determinantRetraction R M R
  obtain ⟨n, q, j, _, _, hq⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let b := (Pi.basisFun R (Fin n)).ExteriorAlgebra
  have hfin := Module.Finite.of_basis b
  have hfree := Module.Free.of_basis b
  let i := (ExteriorAlgebra.map j).toLinearMap.comp (determinantSubmodule R M).subtype
  let s := p.comp (ExteriorAlgebra.map q).toLinearMap
  have hs : Function.LeftInverse s i := fun x ↦
    (congrArg p (ExteriorAlgebra.leftInverse_map_iff.mpr (DFunLike.congr_fun hq) x.val)).trans
      (LinearMap.congr_fun hp x)
  exact ⟨Module.Finite.of_surjective s hs.surjective,
    Module.Projective.of_split i s (LinearMap.ext hs)⟩

variable (S : Type*) [CommRing S] [Algebra R S]

private lemma baseChange_wedge (v : M) (x : S ⊗[R] ExteriorAlgebra R M) :
    ExteriorAlgebra.baseChangeEquiv R M S ((wedge v).baseChange S x) =
      ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] v) * ExteriorAlgebra.baseChangeEquiv R M S x := by
  rw [← ExteriorAlgebra.baseChangeEquiv_apply, ← map_mul]
  apply congrArg
  induction x using TensorProduct.inductionOn with
  | tmul => simp [wedge, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => rw [map_add, mul_add, hx, hy]

variable {S} in
private lemma baseChange_mem_iff {x : S ⊗[R] ExteriorAlgebra R M} :
    ExteriorAlgebra.baseChangeEquiv R M S x ∈ determinantSubmodule S (S ⊗[R] M) ↔
      ∀ v : M, (wedge v).baseChange S x = 0 := by
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply]
  constructor
  · intro h v
    apply (ExteriorAlgebra.baseChangeEquiv R M S).injective
    rw [baseChange_wedge, h, map_zero]
  · intro h y
    induction y using TensorProduct.inductionOn with
    | tmul s v =>
      have hv := baseChange_wedge S v x
      rw [h, map_zero] at hv
      have hs : s ⊗ₜ[R] v = s • ((1 : S) ⊗ₜ[R] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, map_smul, smul_mul_assoc, ← hv, smul_zero]
    | add y z hy hz => rw [map_add, add_mul, hy, hz, add_zero]

private def exteriorRestriction : S ⊗[R] determinantModule R M →ₗ[S]
    determinantModule S (S ⊗[R] M) :=
  let j := (determinantSubmodule R M).subtype
  ((ExteriorAlgebra.baseChangeEquiv R M S).toLinearMap.comp (j.baseChange S)).codRestrict _ (by
    intro x
    apply baseChange_mem_iff.2
    intro v
    have hv : (wedge v).comp j = 0 := by
      ext y
      have hy := y.property
      simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hy
      exact hy v
    change ((wedge v).baseChange S).comp (j.baseChange S) x = 0
    rw [← LinearMap.baseChange_comp, hv, LinearMap.baseChange_zero, LinearMap.zero_apply])

/-- For a finite projective `R`-module `M` and a commutative `R`-algebra `S`, exterior-algebra
base change restricts to an equivalence from the scalar extension of the determinant of `M`
to the determinant of `S ⊗[R] M`. -/
public def determinantBaseChangeEquiv [Module.Finite R M] [Module.Projective R M] :
    S ⊗[R] determinantModule R M ≃ₗ[S] determinantModule S (S ⊗[R] M) := by
  let e := ExteriorAlgebra.baseChangeEquiv R M S
  let j := (determinantSubmodule R M).subtype
  apply LinearEquiv.ofBijective (exteriorRestriction S)
  obtain ⟨p, hp, hfix⟩ := exists_determinantRetraction R M S
  constructor
  · intro x y h
    have hxy : j.baseChange S x = j.baseChange S y := e.injective (congrArg Subtype.val h)
    have hinv : (p.baseChange S).comp (j.baseChange S) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
    exact LinearMap.injective_of_comp_eq_id _ _ hinv hxy
  · intro y
    let x := e.symm y.val
    have hx := (baseChange_mem_iff (x := x)).1 (by change e (e.symm y.val) ∈ _; simp)
    have h := hfix x hx
    rw [LinearMap.baseChange_comp] at h
    refine ⟨p.baseChange S x, Subtype.ext ?_⟩
    exact (congrArg e h).trans (e.apply_symm_apply y.val)

/-- For a finite projective `R`-module `M`, including the base-changed determinant into the
exterior algebra gives the exterior-algebra base change of the included tensor. -/
public theorem determinantBaseChangeEquiv_val [Module.Finite R M] [Module.Projective R M]
    (x : S ⊗[R] determinantModule R M) :
    (determinantBaseChangeEquiv S x).val = ExteriorAlgebra.baseChangeEquiv R M S
      ((determinantSubmodule R M).subtype.baseChange S x) := by
  unfold determinantBaseChangeEquiv
  rfl

end MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
