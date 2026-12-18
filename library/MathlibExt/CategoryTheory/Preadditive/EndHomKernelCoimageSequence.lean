/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomExactSequences

/-!
# Actual kernel-to-Hom-to-coimage sequences and native range charts

The original operator kernel and its native quotient projection form the
short exact sequence Kₑ → Hom → Coimageₑ. The native first-isomorphism range
chart gives a literal morphism from this sequence to the actual kernel-range
sequence, with identity on the kernel and Hom objects.

The original kernel and quotient models are retained. No expected chart,
splitting or exactness of the original preadditive category is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual operator coimage projection.**
The native integer-module map is \(q_K:A_{X,Y}\to A_{X,Y}/K_{X,e}\), \(f\mapsto[f]\).

Source: derived here. -/
def coimageProjection (X : E) (e : End Y) : homObject X Y ⟶ coimageObject X e :=
  ModuleCat.ofHom (postOperator X e).ker.mkQ

/-- **The original kernel-coimage short complex.**
The maps are \(K_{X,e}\xrightarrow{\iota_K}A_{X,Y}\xrightarrow{q_K}O_{X,e}\).

**Context.** The native quotient kills the actual kernel subtype,
retaining the original operator and Hom universe.

Source: derived here. -/
def kernelCoimageSequence (X : E) (e : End Y) : ShortComplex (ModuleCat.{vE} ℤ) :=
  ShortComplex.mk (kernelInclusion X e) (coimageProjection X e) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact Submodule.Quotient.mk_eq_zero.mpr f.property)

/-- **The original kernel-coimage sequence is short exact.**
The sequence \(0\to K_{X,e}\to A_{X,Y}\to O_{X,e}\to0\) is short exact.

**Context.** Actual quotient zero is actual kernel membership, the
original subtype is injective, and the native quotient projection is surjective.

Source: derived here. -/
theorem kernelCoimageSequence_shortExact (e : End Y) :
    (kernelCoimageSequence X e).ShortExact where
  exact := (kernelCoimageSequence X e).moduleCat_exact_iff.mpr (by
    intro f hf
    exact ⟨⟨f, Submodule.Quotient.mk_eq_zero.mp hf⟩, rfl⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (postOperator X e).ker.injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (postOperator X e).ker.mkQ_surjective

/-- **The native coimage-range chart is an actual morphism of exact sequences.**
The maps are identity on \(K_{X,e}\) and \(A_{X,Y}\), and the native
first-isomorphism chart \(O_{X,e}\to I_{X,e}\) on the third object.

**Context.** Its value on \([f]\) is the actual range element \(P_e(f)\);
no separate expected comparison isomorphism is supplied.

Source: derived here. -/
def kernelCoimageToRange (X : E) (e : End Y) :
    kernelCoimageSequence X e ⟶ kernelRangeSequence X e where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := ModuleCat.ofHom (postOperator X e).quotKerEquivRange.toLinearMap
  comm₁₂ := by rw [Category.id_comp, Category.comp_id]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    rfl

end MathlibExt.EndHom
