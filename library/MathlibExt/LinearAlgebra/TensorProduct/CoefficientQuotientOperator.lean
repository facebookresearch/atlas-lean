/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Actual tensor End action on the original coefficient-range quotient

For a module M, a coefficient module N and an actual submodule K of N,
the tensor coefficient inclusion has its original image in M tensor N.
Every original R-linear End value on M preserves this actual image, by
the native interchange square. Native mapQ therefore gives the induced
End action on the quotient by this original image.

The base ring is an arbitrary commutative ring and all three universes are
independent. Neither flatness nor injectivity of the tensored inclusion is
assumed. The native tensor quotient equivalence is reused in the next module.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vN

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **The original coefficient inclusion image inside the tensor module.**
For \(K\le N\), the submodule is
\(J_K=\operatorname{range}(1_M\otimes\iota_K)\subseteq M\otimes_R N\).

**Context.** The range is the actual native linear-map range. No
monicity of the tensor inclusion or flatness of \(M\) is assumed.

Source: derived here. -/
def coefficientRange (M : Type vM) [AddCommGroup M] [Module R M] (K : Submodule R N) :
    Submodule R (M ⊗[R] N) :=
  LinearMap.range (K.subtype.lTensor M)

/-- **The actual tensor End action commutes with the coefficient inclusion.**
For \(e\in\operatorname{End}_R(M)\), one has
\(e_N\circ(1\otimes\iota_K)=(1\otimes\iota_K)\circ e_K\).

**Context.** Both maps are native tensor linear maps of the original
End value \(e\) and original coefficient inclusion; their interchange square is canonical.

Source: derived here. -/
theorem tensorEnd_coefficientInclusion_square (e : Module.End R M) (K : Submodule R N) :
    (e.rTensor N).comp (K.subtype.lTensor M) =
      (K.subtype.lTensor M).comp (e.rTensor K) := by
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- **The original tensor End preserves the actual coefficient image.**
One has \(J_K\le e_N^{-1}(J_K)\).

**Context.** An actual image witness is sent to the witness obtained
by tensoring the original End with \(K\). No desired invariance or quotient End is an input.

Source: derived here. -/
theorem tensorEnd_preserves_coefficientRange (e : Module.End R M) (K : Submodule R N) :
    coefficientRange M K ≤ (coefficientRange M K).comap (e.rTensor N) := by
  rintro y ⟨x, rfl⟩
  refine ⟨e.rTensor K x, ?_⟩
  exact (LinearMap.congr_fun (tensorEnd_coefficientInclusion_square e K) x).symm

/-- **The induced original quotient End action is defined by native mapQ.**
For \(Q_K=(M\otimes_R N)/J_K\), the map sends \([x]\) to \([e_N(x)]\).

**Context.** The actual coefficient range is proved invariant above.
The original quotient denominator and the original End action are retained.

Source: derived here. -/
def quotientEnd (e : Module.End R M) (K : Submodule R N) :
    Module.End R ((M ⊗[R] N) ⧸ coefficientRange M K) :=
  (coefficientRange M K).mapQ (coefficientRange M K) (e.rTensor N)
    (tensorEnd_preserves_coefficientRange e K)

/-- **The actual quotient End retains the original tensor representative.**
The native value is \(\bar e_K([x])=[e_N(x)]\) for every \(x\in M\otimes_R N\).

**Context.** The quotient is by the actual coefficient inclusion image,
and the formula uses its native quotient projection.

Source: derived here. -/
@[simp] theorem quotientEnd_mk (e : Module.End R M) (K : Submodule R N) (x : M ⊗[R] N) :
    quotientEnd e K (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e.rTensor N x) := rfl

/-- **The original tensor projection intertwines the induced quotient End.**
One has \(\bar e_K\circ\pi_K=\pi_K\circ e_N\).

**Context.** This is the actual native mapQ projection square for
the proved invariant original coefficient range \(J_K\).

Source: derived here. -/
theorem quotientEnd_projection_square (e : Module.End R M) (K : Submodule R N) :
    (quotientEnd e K).comp (coefficientRange M K).mkQ =
      (coefficientRange M K).mkQ.comp (e.rTensor N) := by
  apply LinearMap.ext
  intro x
  rfl

end MathlibExt.TensorCoefficientQuotient
