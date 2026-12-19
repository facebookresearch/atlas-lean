/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialChosenLimitNormComposition
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# A nonzero composition boundary for the actual scalar-two norms over ZMod6

The identity endomorphism has scalar-two finite norms. Over ZMod6 their
composition boundary takes the kernel coefficient 3 to its nonzero class
in the actual cokernel of multiplication by 2. The same coefficient gives
a nonzero tensor killed by the tensor of the injective integer double map.
Every kernel, cokernel, norm, and tensor map is the native one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement
open scoped TensorProduct

namespace MathlibExtTest.NormCompositionModSixAndIntegerControls

/-- **The actual zero-divisor coefficient ring for the norm control.**
The ring is \(R=\mathbb Z/6\), with its native integer module structure.

Source: derived here.
-/
abbrev R := ZMod 6

/-- **The original rank-one coefficient module.**
For \(R=\mathbb Z/6\), let \(M=R\) as an actual object of \(\mathrm{ModuleCat}(R)\).

Source: derived here.
-/
abbrev M := ModuleCat.of R R

/-- **The actual scalar-two factor on the original rank-one ZMod6 module.**
Let \(R=\mathbb Z/6\), \(M=R\) as an actual \(R\)-module. Define
\[a:M\to M,\qquad a(x)=2x.\]
This is the native module-category morphism of the scalar multiple of the
original identity linear map; no kernel or cokernel model is assumed.

Source: derived here.
-/
def double : M ⟶ M := ModuleCat.ofHom ((2 : R) • (LinearMap.id : R →ₗ[R] R))

/-- **The actual kernel representative is the original scalar-three map.**
For \(R=\mathbb Z/6\), \(M=R\), and \(a(x)=2x\), define \(b(x)=3x\).
Since \(2\cdot3=0\) in the original ring, the native lift
\[u:M\to\ker a\]
has inclusion \(u;\iota_a=b\). Its value at \(1\) has original coefficient \(3\).

Source: derived here.
-/
def triplePoint : M ⟶ kernel double :=
  kernel.lift double (ModuleCat.ofHom ((3 : R) • (LinearMap.id : R →ₗ[R] R))) (by
    ext x
    change (2 : R) * ((3 : R) * x) = 0
    rw [← mul_assoc, show (2 : R) * (3 : R) = 0 from by decide, zero_mul])

/-- **The actual residue 3 does not lie in the original double-map range.**
For \(R=\mathbb Z/6\) and \(a(x)=2x\),
\[3\notin\operatorname{range}(a).\]
The actual six residues are the finite domain of the calculation, so this
is a concrete original coefficient statement rather than an assumed failure.

Source: derived here.
-/
theorem three_not_mem_double_range : (3 : R) ∉ double.hom.range := by
  rintro ⟨x, hx⟩
  change (2 : R) * x = 3 at hx
  exact (show ∀ y : R, (2 : R) * y ≠ 3 from by decide) x hx

/-- **The actual cokernel retains the nonzero original residue 3.**
For \(R=\mathbb Z/6\), \(M=R\), and \(a(x)=2x\),
\[\pi_a(3)\ne0\quad\text{in the native }\operatorname{coker}a.\]
The existing native range-quotient isomorphism reads that projection as the
original class of 3, and original range membership gives the nonzero result.

Source: derived here.
-/
theorem three_cokernel_nonzero : cokernel.π double (3 : R) ≠ 0 := by
  intro h
  have hc := ConcreteCategory.congr_hom
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f := double)) (3 : R)
  change (ModuleCat.cokernelIsoRangeQuotient double).hom (cokernel.π double (3 : R)) =
    (Submodule.Quotient.mk (3 : R) : R ⧸ double.hom.range) at hc
  apply three_not_mem_double_range
  apply (Submodule.Quotient.eq_zero_iff_mem).mp
  calc
    (Submodule.Quotient.mk (3 : R) : R ⧸ double.hom.range) =
        (ModuleCat.cokernelIsoRangeQuotient double).hom (cokernel.π double (3 : R)) := hc.symm
    _ = (ModuleCat.cokernelIsoRangeQuotient double).hom 0 := congrArg _ h
    _ = 0 := map_zero _

/-- **The actual positive composition boundary retains its scalar-three representative.**
For \(R=\mathbb Z/6\), \(a(x)=2x\), and the actual lift \(u(x)=3x\),
\[u;\partial_{a,a}=[3];\pi_a.\]
The native kernel-lift characteristic and the existing positive boundary
\(\partial_{a,a}=\iota_a;\pi_a\) prove the equality with its original sign.

Source: derived here.
-/
theorem triplePoint_boundary :
    triplePoint ≫ normCompositeBoundary double double =
      ModuleCat.ofHom ((3 : R) • (LinearMap.id : R →ₗ[R] R)) ≫ cokernel.π double := by
  calc
    triplePoint ≫ normCompositeBoundary double double =
        (triplePoint ≫ kernel.ι double) ≫ cokernel.π double := by
          rw [normCompositeBoundary, Category.assoc]
    _ = ModuleCat.ofHom ((3 : R) • (LinearMap.id : R →ₗ[R] R)) ≫ cokernel.π double := by
      rw [triplePoint, kernel.lift_ι]

/-- **The actual scalar-two composition has a nonzero native connecting obstruction.**
For the original rank-one \(R=\mathbb Z/6\) module and \(a(x)=2x\),
\[\partial_{a,a}:\ker a\to\operatorname{coker}a\quad\text{is nonzero}.\]
Its composite with the actual lift \(u\) is nonzero at \(1\), where it equals
\(\pi_a(3)\). No nonzero boundary or output map is a hypothesis.

Source: derived here.
-/
theorem double_boundary_nonzero : normCompositeBoundary double double ≠ 0 := by
  intro h
  have hz : triplePoint ≫ normCompositeBoundary double double = 0 := by
    rw [h, comp_zero]
  have hx := ConcreteCategory.congr_hom (triplePoint_boundary.symm.trans hz) (1 : R)
  change cokernel.π double ((3 : R) * 1) = 0 at hx
  exact three_cokernel_nonzero (by simpa only [mul_one] using hx)

/-- **The actual scalar-two factor fails monicity on the original module.**
For \(R=\mathbb Z/6\) and \(a(x)=2x\), the original residues satisfy
\(a(3)=a(0)\) while \(3\ne0\). Thus \(a:M\to M\) is not a monomorphism.
This uses the existing native module-category injectivity criterion.

Source: derived here.
-/
theorem double_not_mono : ¬ Mono double := by
  intro h
  letI : Mono double := h
  have hi := (ModuleCat.mono_iff_injective double).mp inferInstance
  have he : double (3 : R) = double 0 := by
    change (2 : R) * 3 = (2 : R) * 0
    decide
  exact (show (3 : R) ≠ 0 from by decide) (hi he)

/-- **Both scalar-two factors are actual finite identity norms.**
For \(R=\mathbb Z/6\), \(M=R\), and every \(d\in\mathbb N\),
\[N_d^2(1_M)=a,\qquad a(x)=2x.\]
The general finite identity-norm formula and the original module scalar
structure prove this equality; no special norm model is assumed.

Source: derived here.
-/
theorem double_is_identity_norm (d : ℕ) : normMap (𝟙 M) d 2 = double := by
  rw [normMap_identity]
  ext x
  change (2 : ℕ) • x = (2 : R) * x
  rw [two_nsmul, two_mul]

/-- **The actual two-factor composite is the original four-term norm.**
On the original \(R=\mathbb Z/6\) module, put \(a(x)=2x\).
The actual norm factorization gives
\[a;a=N_1^4(1_M).\]
Both factors are the original two-term identity norms, at periods 1 and 2.
The preceding nonzero connecting class therefore belongs to this actual norm factorization.

Source: derived here.
-/
theorem double_squared_four_norm : double ≫ double = normMap (𝟙 M) 1 4 := by
  calc
    double ≫ double = normMap (𝟙 M) 1 2 ≫ normMap (𝟙 M) 2 2 := by
      rw [double_is_identity_norm, double_is_identity_norm]
    _ = normMap (𝟙 M) 1 (2 * 2) := (normMap_comp (𝟙 M) 1 2 2).symm

/-- **The original integer double coefficient is injective.**
Let \(b:\mathbb Z\to\mathbb Z\), \(b(n)=2n\), be the actual scalar multiple
of the native identity linear map. Then \(b\) is injective.
The proof uses the original integral domain equation \(2(x-y)=0\).

Source: derived here.
-/
theorem integer_double_injective :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro x y h
  change (2 : ℤ) * x = (2 : ℤ) * y at h
  have hd : (2 : ℤ) * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by decide))

/-- **The same original residue 3 gives a nonzero integral tensor coefficient.**
Let \(R=\mathbb Z/6\) be an actual \(\mathbb Z\)-module. Then
\[3\otimes1\ne0\quad\text{in }R\otimes_{\mathbb Z}\mathbb Z.\]
The native tensor right-unit equivalence reads this original tensor as 3.
It is the same residue used by the nonzero composition boundary.

Source: derived here.
-/
theorem triple_tensor_nonzero : (3 : R) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := by
  intro h
  have hh := congrArg (TensorProduct.rid ℤ R) h
  have hz : (3 : R) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hh
  exact (show (3 : R) ≠ 0 from by decide) hz

/-- **Tensoring the injective integer double map kills that actual nonzero coefficient.**
For \(R=\mathbb Z/6\), the original integer double \(b(n)=2n\), and
\(w=3\otimes1\ne0\),
\[(1_R\otimes b)(w)=0.\]
The native tensor map reads \(3\otimes2=(2\cdot3)\otimes1=0\), while
\(b\) remains injective. No flatness or tensor-preservation conclusion is assumed.

Source: derived here.
-/
theorem integer_double_tensor_kills_triple :
    (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor R)
      ((3 : R) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
  rw [LinearMap.lTensor_tmul]
  change (3 : R) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) = 0
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    show (2 : ℤ) • (3 : R) = 0 from by decide, TensorProduct.zero_tmul]

/-- **The actual norm boundary and integral nonflatness controls retain one coefficient.**
For \(R=\mathbb Z/6\), the original scalar-two norm factor \(a\), and
the injective integer double \(b\), the actual assertions are
\[\partial_{a,a}\ne0,\quad\pi_a(3)\ne0,\quad
 3\otimes1\ne0,\quad(1_R\otimes b)(3\otimes1)=0.\]
The native composition boundary and tensor monicity failure use the same
original residue, with no factory or assumed output isomorphism.

Source: derived here.
-/
theorem actual_norm_boundary_and_integral_nonflat_control :
    normCompositeBoundary double double ≠ 0 ∧
      cokernel.π double (3 : R) ≠ 0 ∧
      (3 : R) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 ∧
      (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor R)
          ((3 : R) ⊗ₜ[ℤ] (1 : ℤ)) = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  exact ⟨double_boundary_nonzero, three_cokernel_nonzero, triple_tensor_nonzero,
    integer_double_tensor_kills_triple, integer_double_injective⟩

end MathlibExtTest.NormCompositionModSixAndIntegerControls
