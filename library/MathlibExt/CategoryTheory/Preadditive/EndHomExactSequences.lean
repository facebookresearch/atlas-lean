/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomCokernelTransport
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual kernel, range and cokernel exact sequences of end-Hom operators

For the native integer-linear postcomposition operator Pₑ, its actual kernel
subtype and actual range restriction form a short exact sequence. The actual
range subtype and native cokernel quotient projection form the second short
exact sequence. Their middle maps factor the original operator itself.

The kernel-to-Hom-to-Hom and Hom-to-Hom-to-cokernel triples are exact as well.
All objects are native integer modules in the original Hom carrier universe;
no exactness or splitting of the original preadditive category is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual native Hom group as an integer-module object.**
The object is \(A_{X,Y}=\operatorname{Hom}(X,Y)\) with its canonical
integer action and original Hom carrier universe.

Source: derived here. -/
def homObject (X Y : E) : ModuleCat.{vE} ℤ := ModuleCat.of ℤ (X ⟶ Y)

/-- **The actual operator kernel as an integer-module object.**
The object is \(K_{X,e}=\ker(P_e)\), where \(P_e(f)=f\gg e.asHom\).

Source: derived here. -/
def kernelObject (X : E) (e : End Y) : ModuleCat.{vE} ℤ :=
  ModuleCat.of ℤ (postOperator X e).ker

/-- **The actual operator range as an integer-module object.**
The object is \(I_{X,e}=\operatorname{range}(P_e)\), with actual Hom-map witnesses.

Source: derived here. -/
def rangeObject (X : E) (e : End Y) : ModuleCat.{vE} ℤ :=
  ModuleCat.of ℤ (postOperator X e).range

/-- **The actual kernel inclusion.**
The native integer-linear subtype map gives \(\iota_K:K_{X,e}\to A_{X,Y}\).

Source: derived here. -/
def kernelInclusion (X : E) (e : End Y) : kernelObject X e ⟶ homObject X Y :=
  ModuleCat.ofHom (postOperator X e).ker.subtype

/-- **The actual operator range projection.**
The native range restriction gives \(\pi_I:A_{X,Y}\to I_{X,e}\), \(f\mapsto P_e(f)\).

Source: derived here. -/
def rangeProjection (X : E) (e : End Y) : homObject X Y ⟶ rangeObject X e :=
  ModuleCat.ofHom (postOperator X e).rangeRestrict

/-- **The actual range inclusion.**
The native subtype map gives \(\iota_I:I_{X,e}\to A_{X,Y}\).

Source: derived here. -/
def rangeInclusion (X : E) (e : End Y) : rangeObject X e ⟶ homObject X Y :=
  ModuleCat.ofHom (postOperator X e).range.subtype

/-- **The original Hom-operator cokernel projection.**
The native quotient map gives \(\pi_C:A_{X,Y}\to C_{X,e}=A_{X,Y}/I_{X,e}\).

Source: derived here. -/
def cokernelProjection (X : E) (e : End Y) : homObject X Y ⟶ cokernelObject X e :=
  ModuleCat.ofHom (postOperator X e).range.mkQ

/-- **The actual operator factors through its own range object.**
The equation is \(\pi_I\gg\iota_I=P_e\), interpreted as a native module morphism.

**Context.** The factorization retains the original endomorphism and
its actual range witness; no comparison isomorphism is a premise.

Source: derived here. -/
theorem rangeProjection_comp_inclusion (e : End Y) :
    rangeProjection X e ≫ rangeInclusion X e = ModuleCat.ofHom (postOperator X e) := rfl

/-- **The actual kernel-range sequence.**
The displayed native short complex is \(K_{X,e}\xrightarrow{\iota_K}A_{X,Y}
\xrightarrow{\pi_I}I_{X,e}\).

**Context.** Kernel membership proves the original composite is zero;
the objects and maps use the original Hom carrier universe.

Source: derived here. -/
def kernelRangeSequence (X : E) (e : End Y) : ShortComplex (ModuleCat.{vE} ℤ) :=
  ShortComplex.mk (kernelInclusion X e) (rangeProjection X e) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    apply Subtype.ext
    exact k.property)

/-- **The actual kernel-range sequence is short exact.**
The sequence \(0\to K_{X,e}\to A_{X,Y}\to I_{X,e}\to0\) is short exact.

**Context.** Actual zero of the range restriction supplies the kernel
witness, native subtype injectivity supplies the mono, and native range
restriction surjectivity supplies the epi. No original-category exactness is required.

Source: derived here. -/
theorem kernelRangeSequence_shortExact (e : End Y) : (kernelRangeSequence X e).ShortExact where
  exact := (kernelRangeSequence X e).moduleCat_exact_iff.mpr (by
    intro f hf
    have hk : postOperator X e f = 0 := congrArg Subtype.val hf
    exact ⟨⟨f, hk⟩, rfl⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (postOperator X e).ker.injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (postOperator X e).surjective_rangeRestrict

/-- **The actual range-cokernel sequence.**
The native short complex is \(I_{X,e}\xrightarrow{\iota_I}A_{X,Y}
\xrightarrow{\pi_C}C_{X,e}\).

**Context.** Every actual range element is zero in the native quotient;
no model-changing cokernel chart is substituted for the original quotient.

Source: derived here. -/
def rangeCokernelSequence (X : E) (e : End Y) : ShortComplex (ModuleCat.{vE} ℤ) :=
  ShortComplex.mk (rangeInclusion X e) (cokernelProjection X e) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro i
    exact Submodule.Quotient.mk_eq_zero.mpr i.property)

/-- **The actual range-cokernel sequence is short exact.**
The sequence \(0\to I_{X,e}\to A_{X,Y}\to C_{X,e}\to0\) is short exact.

**Context.** Native quotient zero is actual range membership, subtype
injectivity supplies the mono, and the original quotient projection is surjective.

Source: derived here. -/
theorem rangeCokernelSequence_shortExact (e : End Y) :
    (rangeCokernelSequence X e).ShortExact where
  exact := (rangeCokernelSequence X e).moduleCat_exact_iff.mpr (by
    intro f hf
    exact ⟨⟨f, Submodule.Quotient.mk_eq_zero.mp hf⟩, rfl⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (postOperator X e).range.injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (postOperator X e).range.mkQ_surjective

/-- **The original kernel-to-Hom-to-operator triple.**
The native short complex is \(K_{X,e}\to A_{X,Y}\xrightarrow{P_e}A_{X,Y}\).

**Context.** Its actual maps are the original kernel inclusion and
operator, not a surjective substitute for the original operator.

Source: derived here. -/
def kernelOperatorSequence (X : E) (e : End Y) : ShortComplex (ModuleCat.{vE} ℤ) :=
  (postOperator X e).shortComplexKer

/-- **The original kernel-operator triple is exact.**
Exactness holds at the Hom object even when \(P_e\) is not surjective.

**Context.** A Hom element killed by the actual operator is itself the
original kernel-subtype witness. No short-exact or epi outcome is assumed.

Source: derived here. -/
theorem kernelOperatorSequence_exact (e : End Y) : (kernelOperatorSequence X e).Exact := by
  apply (kernelOperatorSequence X e).moduleCat_exact_iff.mpr
  intro f hf
  exact ⟨⟨f, hf⟩, rfl⟩

end MathlibExt.EndHom
