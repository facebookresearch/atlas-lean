/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductInteriorProjection

/-!
# Extreme weights and the interior exterior readout

The two extreme product weights are the exterior images of the two factor inclusions.
The interior readout kills them. Degree-zero factor elements are scalar multiples of the
empty wedge, so the same descriptions apply to arbitrary extreme tensor elements.

\(P_n\Lambda^n(\mathrm{inl})=0,\qquad P_n\Lambda^n(\mathrm{inr})=0\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uN

namespace exteriorPower.ProductInterior

open scoped TensorProduct DirectSum

variable (R : Type uR) [CommRing R]
variable (M : Type uM) (N : Type uN)
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The empty wedge is the distinguished unit of degree zero.

\(u_0=\iota_0(\varnothing)\).

Source: derived here. -/
def zeroDegreeUnit (X : Type*) [AddCommGroup X] [Module R X] : ⋀[R]^0 X :=
  _root_.exteriorPower.ιMulti R 0 (fun i => Fin.elim0 i)

/-- The empty wedge is one in the exterior algebra.

\(u_0=1\in\Lambda_R(X)\).

Source: derived here. -/
theorem zeroDegreeUnit_coe (X : Type*) [AddCommGroup X] [Module R X] :
    (zeroDegreeUnit R X : ExteriorAlgebra R X) = 1 := by
  change ExteriorAlgebra.ιMulti R 0 (fun i => Fin.elim0 i) = 1
  exact ExteriorAlgebra.ιMulti_zero_apply _

/-- Every degree-zero exterior element is its scalar coordinate times the empty wedge.

\(x=\epsilon_0(x)u_0\).

Source: derived here. -/
theorem zeroDegree_eq_smul_unit (X : Type*) [AddCommGroup X] [Module R X] (x : ⋀[R]^0 X) :
    x = (_root_.exteriorPower.zeroEquiv R X x) • zeroDegreeUnit R X := by
  apply (_root_.exteriorPower.zeroEquiv R X).injective
  simp only [map_smul, zeroDegreeUnit, _root_.exteriorPower.zeroEquiv_ιMulti,
    smul_eq_mul, mul_one]

/-- The top first-factor weight is the exterior first inclusion when its degree-zero factor
is the empty wedge.

\(\iota_{n,0}(x\otimes u_0)=\Lambda^n(\mathrm{inl})(x)\).

Source: derived here. -/
theorem extremeLeft_injection (n : ℕ) (x : ⋀[R]^n M) :
    ProductFiltration.injection R M N n ⟨(n, 0), by simp⟩
      (x ⊗ₜ[R] zeroDegreeUnit R N) = _root_.exteriorPower.map n (LinearMap.inl R M N) x := by
  apply Subtype.ext
  change ((productEquiv R M N n).symm
    (DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n)
      ⟨(n, 0), by simp⟩ (x ⊗ₜ[R] zeroDegreeUnit R N)) : ExteriorAlgebra R (M × N)) = _
  rw [DirectSum.lof_eq_of, productEquiv_symm_mixed, zeroDegreeUnit_coe,
    map_one, mul_one, _root_.exteriorPower.coe_map]

/-- The top second-factor weight is the exterior second inclusion when its degree-zero factor
is the empty wedge.

\(\iota_{0,n}(u_0\otimes y)=\Lambda^n(\mathrm{inr})(y)\).

Source: derived here. -/
theorem extremeRight_injection (n : ℕ) (y : ⋀[R]^n N) :
    ProductFiltration.injection R M N n ⟨(0, n), by simp⟩
      (zeroDegreeUnit R M ⊗ₜ[R] y) = _root_.exteriorPower.map n (LinearMap.inr R M N) y := by
  apply Subtype.ext
  change ((productEquiv R M N n).symm
    (DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n)
      ⟨(0, n), by simp⟩ (zeroDegreeUnit R M ⊗ₜ[R] y)) : ExteriorAlgebra R (M × N)) = _
  rw [DirectSum.lof_eq_of, productEquiv_symm_mixed, zeroDegreeUnit_coe,
    map_one, one_mul, _root_.exteriorPower.coe_map]

/-- An arbitrary degree-zero second factor acts through its scalar coordinate in the first
extreme weight.

\(\iota_{n,0}(x\otimes y)=\Lambda^n(\mathrm{inl})(\epsilon_0(y)x)\).

Source: derived here. -/
theorem extremeLeft_factor (n : ℕ) (x : ⋀[R]^n M) (y : ⋀[R]^0 N) :
    ProductFiltration.injection R M N n ⟨(n, 0), by simp⟩ (x ⊗ₜ[R] y) =
      _root_.exteriorPower.map n (LinearMap.inl R M N)
        ((_root_.exteriorPower.zeroEquiv R N y) • x) := by
  calc
    _ = ProductFiltration.injection R M N n ⟨(n, 0), by simp⟩
        (x ⊗ₜ[R] ((_root_.exteriorPower.zeroEquiv R N y) • zeroDegreeUnit R N)) :=
          congrArg (fun t => ProductFiltration.injection R M N n ⟨(n, 0), by simp⟩
            (x ⊗ₜ[R] t)) (zeroDegree_eq_smul_unit R N y)
    _ = ProductFiltration.injection R M N n ⟨(n, 0), by simp⟩
        (((_root_.exteriorPower.zeroEquiv R N y) • x) ⊗ₜ[R] zeroDegreeUnit R N) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = _ := extremeLeft_injection R M N n _

/-- An arbitrary degree-zero first factor acts through its scalar coordinate in the second
extreme weight.

\(\iota_{0,n}(x\otimes y)=\Lambda^n(\mathrm{inr})(\epsilon_0(x)y)\).

Source: derived here. -/
theorem extremeRight_factor (n : ℕ) (x : ⋀[R]^0 M) (y : ⋀[R]^n N) :
    ProductFiltration.injection R M N n ⟨(0, n), by simp⟩ (x ⊗ₜ[R] y) =
      _root_.exteriorPower.map n (LinearMap.inr R M N)
        ((_root_.exteriorPower.zeroEquiv R M x) • y) := by
  calc
    _ = ProductFiltration.injection R M N n ⟨(0, n), by simp⟩
        (((_root_.exteriorPower.zeroEquiv R M x) • zeroDegreeUnit R M) ⊗ₜ[R] y) :=
          congrArg (fun t => ProductFiltration.injection R M N n ⟨(0, n), by simp⟩
            (t ⊗ₜ[R] y)) (zeroDegree_eq_smul_unit R M x)
    _ = ProductFiltration.injection R M N n ⟨(0, n), by simp⟩
        (zeroDegreeUnit R M ⊗ₜ[R] ((_root_.exteriorPower.zeroEquiv R M x) • y)) := by
          rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
    _ = _ := extremeRight_injection R M N n _

/-- The interior readout of a full product injection is the direct-sum interior projection.

\(P_n\iota_p=P\iota_p\).

Source: derived here. -/
theorem exteriorReadout_productInjection (n : ℕ) (p : ProductFiltration.Index n)
    (z : ProductFiltration.Piece R M N n p) :
    exteriorReadout R M N n (ProductFiltration.injection R M N n p z) =
      projection R M N n
        (DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n) p z) := by
  simp only [exteriorReadout, ProductFiltration.injection, LinearMap.comp_apply,
    LinearEquiv.apply_symm_apply]

/-- The interior readout kills the first exterior inclusion.

\(P_n\circ\Lambda^n(\mathrm{inl})=0\).

Source: derived here. -/
theorem exteriorReadout_inl (n : ℕ) :
    (exteriorReadout R M N n).comp (_root_.exteriorPower.map n (LinearMap.inl R M N)) = 0 := by
  ext x
  change exteriorReadout R M N n (_root_.exteriorPower.map n (LinearMap.inl R M N) x) = 0
  rw [← extremeLeft_injection R M N n x, exteriorReadout_productInjection]
  simp only [projection, DirectSum.toModule_lof, Nat.lt_irrefl, and_false, dif_neg]

/-- The interior readout kills the second exterior inclusion.

\(P_n\circ\Lambda^n(\mathrm{inr})=0\).

Source: derived here. -/
theorem exteriorReadout_inr (n : ℕ) :
    (exteriorReadout R M N n).comp (_root_.exteriorPower.map n (LinearMap.inr R M N)) = 0 := by
  ext y
  change exteriorReadout R M N n (_root_.exteriorPower.map n (LinearMap.inr R M N) y) = 0
  rw [← extremeRight_injection R M N n y, exteriorReadout_productInjection]
  simp only [projection, DirectSum.toModule_lof, Nat.lt_irrefl, false_and, dif_neg]

end exteriorPower.ProductInterior
