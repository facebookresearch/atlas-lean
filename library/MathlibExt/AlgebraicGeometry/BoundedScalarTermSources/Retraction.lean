/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Finiteness.Projective

/-!
# A split model for the exterior annihilator

For a finite projective module over a commutative ring, the common annihilator of the
degree-one vectors is a direct summand of its exterior algebra. After arbitrary scalar
extension, the induced projection fixes the common kernel of the extended wedge maps.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

open scoped TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left multiplication by the degree-one image of `v` in the exterior algebra. -/
public abbrev wedge (v : M) : Module.End R (ExteriorAlgebra R M) :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R v)

private def operator : List (M × Module.Dual R M) → Module.End R (ExteriorAlgebra R M)
  | [] => .id
  | (v, f) :: t => operator t - (CliffordAlgebra.contractLeft f).comp ((operator t).comp (wedge v))

private def remainder (t : List (M × Module.Dual R M)) (m : M) : M :=
  m - (t.map fun p ↦ p.2 m • p.1).sum

private lemma intertwines (t : List (M × Module.Dual R M)) (m : M) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R m * operator t x =
      operator t (ExteriorAlgebra.ι R (remainder t m) * x) := by
  induction t generalizing x with
  | nil => simp [operator, remainder]
  | cons p t ih =>
    obtain ⟨v, f⟩ := p
    let a := remainder t m
    have hrem : remainder ((v, f) :: t) m = a - f m • v := by
      simp [remainder, a, sub_sub, add_comm]
    have hswap := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := (0 : QuadraticForm R M))
      (a := a) (b := v) (by simp [QuadraticMap.IsOrtho])
    have hcontract (y : ExteriorAlgebra R M) :
        ExteriorAlgebra.ι R m * CliffordAlgebra.contractLeft f y =
          f m • y - CliffordAlgebra.contractLeft f (ExteriorAlgebra.ι R m * y) := by
      rw [CliffordAlgebra.contractLeft_ι_mul, sub_sub_cancel]
    simp only [operator, LinearMap.sub_apply, LinearMap.comp_apply, wedge,
      LinearMap.mulLeft_apply, mul_sub, hcontract, ih, hrem, map_sub, map_smul, sub_mul,
      smul_mul_assoc]
    change _ = operator t (ExteriorAlgebra.ι R a * x) - _ - _
    rw [← mul_assoc, hswap, neg_mul, map_neg, map_neg]
    simp only [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, map_zero, sub_zero,
      sub_neg_eq_add, sub_add_eq_sub_sub]
    exact sub_right_comm ..

private lemma exists_frame [Module.Finite R M] [Module.Projective R M] :
    ∃ t : List (M × Module.Dual R M), ∀ m, remainder t m = 0 := by
  obtain ⟨n, p, j, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let b := Pi.basisFun R (Fin n)
  refine ⟨List.ofFn (fun i ↦ (p (b i), (b.coord i).comp j)), fun m ↦ ?_⟩
  rw [remainder, sub_eq_zero, List.map_ofFn, List.sum_ofFn]
  exact (LinearMap.congr_fun h m).symm.trans <| (congrArg p (b.sum_repr (j m))).symm.trans
    (by simp only [map_sum, map_smul]; rfl)

private lemma fixes_baseChange (S : Type*) [CommRing S] [Algebra R S]
    (t : List (M × Module.Dual R M)) (x : S ⊗[R] ExteriorAlgebra R M)
    (hx : ∀ v : M, (wedge v).baseChange S x = 0) : (operator t).baseChange S x = x := by
  induction t with
  | nil => simp [operator]
  | cons p t ih =>
    obtain ⟨v, f⟩ := p
    simp only [operator, LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, hx, map_zero, sub_zero, ih]

private lemma fixes (t : List (M × Module.Dual R M)) (x : determinantModule R M) :
    operator t x.val = x.val := by
  have hx := x.property
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  have h := fixes_baseChange R t ((1 : R) ⊗ₜ[R] x.val) (fun v ↦ by
    rw [LinearMap.baseChange_tmul, show wedge v x.val = 0 from hx v, TensorProduct.tmul_zero])
  simpa only [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, one_smul] using
    congrArg (TensorProduct.lid R (ExteriorAlgebra R M)) h

/-- The exterior annihilator of a finite projective module is a direct summand. After arbitrary
base change, the induced projection still fixes every tensor annihilated by the original vectors. -/
public theorem exists_determinantRetraction (R M S : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] [CommRing S] [Algebra R S] :
    ∃ p : ExteriorAlgebra R M →ₗ[R] determinantModule R M,
      p.comp (determinantSubmodule R M).subtype = LinearMap.id ∧
      ∀ x : S ⊗[R] ExteriorAlgebra R M,
        (∀ v : M, (LinearMap.mulLeft R (ExteriorAlgebra.ι R v)).baseChange S x = 0) →
        ((determinantSubmodule R M).subtype.comp p).baseChange S x = x := by
  obtain ⟨t, ht⟩ := exists_frame (R := R) (M := M)
  have mem (x : ExteriorAlgebra R M) : operator t x ∈ determinantSubmodule R M := by
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply]
    intro v
    rw [intertwines, ht, map_zero, zero_mul, map_zero]
  exact ⟨(operator t).codRestrict _ mem, LinearMap.ext (fun x ↦ Subtype.ext (fixes t x)),
    fixes_baseChange S t⟩

end MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
