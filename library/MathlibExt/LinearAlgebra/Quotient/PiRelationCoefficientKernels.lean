/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationQuotientChart
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Actual indexed quotient coefficient kernels

Native submodule equality and restriction equivalences transport the earned quotient chart to the original operator kernels and ordinary power kernels. Their coordinate readers retain actual original quotient classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual kernel of a dependent block-diagonal End map.**

Let R be a ring, I an index type, N_i R-modules and b_i∈End_R(N_i).

ker(Π_i b_i)≃_RΠ_i ker b_i by the original coordinate maps, with their actual subtype witnesses.

Source: derived here.
-/
def piEndKernelChart (b : ∀ i, Module.End R (N i)) :
    (LinearMap.piMap b).ker ≃ₗ[R] ∀ i, (b i).ker where
  toFun q i := ⟨q.1 i, congrFun q.2 i⟩
  invFun q := ⟨(fun i => (q i).1), funext (fun i => (q i).2)⟩
  map_add' q q' := by funext i; apply Subtype.ext; rfl
  map_smul' a q := by funext i; apply Subtype.ext; rfl
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by funext i; apply Subtype.ext; rfl

/-- **Actual coupled quotient kernel is the comap of the component kernel.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i. Let x_i∈relationEndPairs(A_i), c_Π=piRelationQuotientChart A,
b_Π=relationQuotientEnd(Φ(x)) and b_i=relationQuotientEnd(x_i).

ker b_Π=(ker(Π_i b_i)).comap(c_Π). This follows from the original action square and injectivity of
the earned quotient chart.

Source: derived here.
-/
theorem piRelationKernel_comap (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (relationQuotientEnd (piRelationPair A x)).ker =
      (LinearMap.piMap (fun i => relationQuotientEnd (x i))).ker.comap
        (piRelationQuotientChart A).toLinearMap := by
  apply Submodule.ext
  intro q
  change relationQuotientEnd (piRelationPair A x) q = 0 ↔
    LinearMap.piMap (fun i => relationQuotientEnd (x i)) (piRelationQuotientChart A q) = 0
  have h := LinearMap.congr_fun (piRelationQuotientChart_action A x) q
  constructor
  · intro hq
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, map_zero] using h.symm
  · intro hq
    apply (piRelationQuotientChart A).injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, map_zero] using h

/-- **Earned indexed chart of the original quotient-action kernel.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i. Let x_i∈relationEndPairs(A_i), c_Π=piRelationQuotientChart A,
b_Π=relationQuotientEnd(Φ(x)) and b_i=relationQuotientEnd(x_i).

κ_Π:ker b_Π≃_RΠ_i ker b_i is the native restriction of c_Π followed by the original dependent
kernel-coordinate chart.

Source: derived here.
-/
def piRelationKernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (relationQuotientEnd (piRelationPair A x)).ker ≃ₗ[R]
      ∀ i, (relationQuotientEnd (x i)).ker :=
  Submodule.ofEq _ _ (piRelationKernel_comap A x) ≪≫ₗ
    (piRelationQuotientChart A).ofSubmodule'
      (LinearMap.piMap (fun i => relationQuotientEnd (x i))).ker ≪≫ₗ
    piEndKernelChart (fun i => relationQuotientEnd (x i))

/-- **Original quotient-kernel chart preserves its component class.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i. Let x_i∈relationEndPairs(A_i), c_Π=piRelationQuotientChart A,
b_Π=relationQuotientEnd(Φ(x)) and b_i=relationQuotientEnd(x_i). Let q∈ker b_Π and i∈I.

The underlying i-th quotient class of κ_Π(q) is c_Π(q)_i.

Source: derived here.
-/
@[simp]
theorem piRelationKernelChart_apply (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : (relationQuotientEnd (piRelationPair A x)).ker) (i : I) :
    (piRelationKernelChart A x q i : N i ⧸ LinearMap.range (A i)) =
      piRelationQuotientChart A q i := by
  simp only [piRelationKernelChart, LinearEquiv.trans_apply, piEndKernelChart,
    Submodule.coe_ofEq_apply, LinearEquiv.ofSubmodule'_apply]

/-- **Original indexed quotient-action power kernels.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i. Let x_i∈relationEndPairs(A_i), c_Π=piRelationQuotientChart A,
b_Π=relationQuotientEnd(Φ(x)) and b_i=relationQuotientEnd(x_i). Fix k∈ℕ.

ker(b_Π^k)≃_RΠ_i ker(b_i^k), using the actual ordinary End powers, not a replacement support model.

Source: derived here.
-/
def piRelationPowerKernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (k : ℕ) :
    ((relationQuotientEnd (piRelationPair A x)) ^ k).ker ≃ₗ[R]
      ∀ i, ((relationQuotientEnd (x i)) ^ k).ker := by
  simpa only [piRelationPair_pow, relationQuotientEnd_pow] using
    piRelationKernelChart A (fun i => x i ^ k)

end MathlibExt.PiRelationCoefficient
