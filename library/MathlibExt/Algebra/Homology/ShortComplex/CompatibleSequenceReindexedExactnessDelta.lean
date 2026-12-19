/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceReindexedCoefficients

/-!
# Genuine compatible exactness and native boundary under source reindexing

Source-category pullback evaluates original sequence and structural submodule
conditions at F(X). It does not transport an arbitrary kernel through a target
functor. Genuine original exactness and the same actual preimage/image equalities
earn the reindexed kernel and quotient SES values, whose native singleδ
naturality uses original F.map u and keeps the positive shift and original modules.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uD vD uR v t

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (F : D ⥤ C)
  (hL : ∀ X, (L.obj X).ShortExact)
  (hp : ∀ X, (K.K₂ X).comap (L.obj X).f.hom = K.K₁ X)
  (hi : ∀ X, (K.K₂ X).map (L.obj X).g.hom = K.K₃ X)

include hL hp hi

/-- **Source pullback earns the actual reindexed kernel SES values.**
For X∈D, the original L(FX) is genuinely short exact. The original
preimage/image equalities at F(X) apply to the unchanged Kᵢ(FX), so the
native reindexed kernel row is short exact. No objectwise kernel-row conclusion
is stored in the compatible data or source functor.

Source: derived here.
-/
theorem reindex_kernelRowFunctor_shortExact (X : D) :
    ((K.reindex F).kernelRowFunctor.obj X).ShortExact :=
  K.kernelRowFunctor_shortExact hL hp hi (F.obj X)

/-- **Source pullback earns the actual reindexed quotient SES values.**
For X∈D, the same genuine original sequence and structural conditions
make the original quotient row at F(X) short exact. Its quotient carriers
and original mapQ arrows remain unchanged; no exact target coefficient functor
or desired quotient isomorphism is assumed.

Source: derived here.
-/
theorem reindex_quotientRowFunctor_shortExact (X : D) :
    ((K.reindex F).quotientRowFunctor.obj X).ShortExact :=
  K.quotientRowFunctor_shortExact hL hp hi (F.obj X)

section NativeDelta

variable [HasDerivedCategory.{t} (ModuleCat.{v} R)]

/-- **The reindexed kernel boundary is natural on every original reindexed source arrow.**
For u:X→Y in D, native singleδ of the actual kernel row at F(X)
commutes with original restricted first/third maps of F.map u. This is the
same original source naturality evaluated on the actual arrow in C, retaining
all module worlds, original kernel carriers and shift +1.

Source: derived here.
-/
theorem reindex_kernelRowFunctor_singleDelta {X Y : D} (u : X ⟶ Y) :
    (K.reindex_kernelRowFunctor_shortExact F hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          ((K.reindex F).kernelRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          ((K.reindex F).kernelRowFunctor.map u).τ₃ ≫
        (K.reindex_kernelRowFunctor_shortExact F hL hp hi Y).singleδ :=
  K.kernelRowFunctor_singleDelta_naturality hL hp hi (F.map u)

/-- **The reindexed quotient boundary is natural on every original reindexed source arrow.**
For u:X→Y, use the actual quotient first/third maps of L.map(F.map u).
Their native single-triangle square commutes on the original quotient objects;
no finiteness, faithfulness or target kernel-preservation assumption is needed
for this source reindexing statement.

Source: derived here.
-/
theorem reindex_quotientRowFunctor_singleDelta {X Y : D} (u : X ⟶ Y) :
    (K.reindex_quotientRowFunctor_shortExact F hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          ((K.reindex F).quotientRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          ((K.reindex F).quotientRowFunctor.map u).τ₃ ≫
        (K.reindex_quotientRowFunctor_shortExact F hL hp hi Y).singleδ :=
  K.quotientRowFunctor_singleDelta_naturality hL hp hi (F.map u)

end NativeDelta

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
