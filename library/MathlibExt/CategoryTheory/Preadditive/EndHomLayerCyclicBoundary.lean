/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryCoordinates
public import Mathlib.Algebra.Module.ZMod

/-!
# Actual cyclic scalar structure of graded-layer boundaries

For a natural scalar m, the right scalar kernel is killed by m and the left
range quotient is killed by m. Their native cyclic-module structures therefore
make the actual coordinate connecting map a linear map over ZMod m.

The cyclic scalar map is the native conversion of the existing integer-linear
boundary. No scalar-linear functor, expected boundary, or positivity restriction
on m is introduced, so the zero-scalar case retains its native meaning.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual right scalar-kernel module is killed by its natural scalar.**
For \(m\in\mathbb N\) and an actual right kernel element \(y\), one has \(my=0\).

**Context.** Its defining native kernel equation is multiplication by
\((m:\mathbb Z)\). The canonical natural/integer scalar identification
retains the original right range module and kernel subtype.

Source: derived here. -/
private theorem rightKernel_nsmul_zero (e : End Y) (k m : ℕ)
    (y : (layerScalarEndomorphism X e k (m : ℤ)).τ₃.hom.ker) : m • y = 0 := by
  apply Subtype.ext
  have hy := y.property
  change (m : ℤ) • (y : (kernelLayerRangeSequence X e k).X₃) = 0 at hy
  simpa only [Nat.cast_smul_eq_nsmul ℤ m] using hy

/-- **The actual left scalar-range quotient is killed by the same natural scalar.**
Every native quotient class \(q\) satisfies \(mq=0\).

**Context.** For a retained representative \(a\), the value \(ma\)
is the actual image of the left scalar endomorphism, proving quotient zero.

Source: derived here. -/
private theorem leftQuotient_nsmul_zero (e : End Y) (k m : ℕ)
    (q : (kernelLayerRangeSequence X e k).X₁ ⧸
      (layerScalarEndomorphism X e k (m : ℤ)).τ₁.hom.range) : m • q = 0 := by
  obtain ⟨a, rfl⟩ := (layerScalarEndomorphism X e k (m : ℤ)).τ₁.hom.range.mkQ_surjective q
  rw [← map_nsmul]
  apply Submodule.Quotient.mk_eq_zero.mpr
  refine ⟨a, ?_⟩
  change (m : ℤ) • a = m • a
  exact Nat.cast_smul_eq_nsmul ℤ m a

/-- **The actual coordinate boundary is linear over the native cyclic ring.**
For \(m\in\mathbb N\), its source and target have their actual
\(\mathbb Z/m\)-module structures, and the map is the original coordinate boundary.

**Context.** Both annihilation identities are proved from actual kernel
and quotient definitions. The native additive-homomorphism cyclic conversion
is reused; no expected cyclic-linear boundary is a premise.

Source: derived here. -/
def connectingCyclicLinearMap (X : E) (e : End Y) (k m : ℕ) :
    letI := AddCommGroup.zmodModule (rightKernel_nsmul_zero (X := X) e k m)
    letI := AddCommGroup.zmodModule (leftQuotient_nsmul_zero (X := X) e k m)
    (layerScalarEndomorphism X e k (m : ℤ)).τ₃.hom.ker →ₗ[ZMod m]
      ((kernelLayerRangeSequence X e k).X₁ ⧸
        (layerScalarEndomorphism X e k (m : ℤ)).τ₁.hom.range) := by
  letI := AddCommGroup.zmodModule (rightKernel_nsmul_zero (X := X) e k m)
  letI := AddCommGroup.zmodModule (leftQuotient_nsmul_zero (X := X) e k m)
  exact (connectingCoordinates X e k (m : ℤ)).hom.toAddMonoidHom.toZModLinearMap m

/-- **The native cyclic boundary retains the original integer-coordinate map.**
Its value at any actual right scalar-kernel element is exactly the
original coordinate boundary value.

**Context.** The same two proved native cyclic-module instances are
used on the original source and target groups.

Source: derived here. -/
theorem connectingCyclicLinearMap_apply (e : End Y) (k m : ℕ)
    (y : (layerScalarEndomorphism X e k (m : ℤ)).τ₃.hom.ker) :
    letI := AddCommGroup.zmodModule (rightKernel_nsmul_zero (X := X) e k m)
    letI := AddCommGroup.zmodModule (leftQuotient_nsmul_zero (X := X) e k m)
    connectingCyclicLinearMap X e k m y = connectingCoordinates X e k (m : ℤ) y := rfl

end MathlibExt.EndHomLayerBockstein
