/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientIsomorphisms
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceCoefficientDeltaExchange

/-!
# Pulling actual compatible sequence data back along an arbitrary source functor

For an original sequence functor L:C→ShortComplex(ModuleCat R), actual
compatible submodules K and a source reindexing F:D→C, evaluate the original
data at F(X). The original F.map followed by L.map supplies the source
containments. This earns native kernel and quotient sequence functors on D,
with original module carriers and no replacement kernel, expected functor or
ShortExact field. Neither C nor D needs finite or nonempty indexing assumptions.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uD vD uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (F : D ⥤ C)

/-- **Actual compatible submodules pull back along the original source functor.**
For F:D→C, the three submodules at X∈D are Kᵢ(FX), with the same
original row containment proofs. The source containments are K.mapᵢ(F.map u)
for u:X→Y. This structural data retains actual original modules and requires
no exactness, kernel isomorphism or naturality conclusion as a premise.

Source: derived here.
-/
def reindex : CompatibleSequenceSubmodules (F ⋙ L) where
  K₁ X := K.K₁ (F.obj X)
  K₂ X := K.K₂ (F.obj X)
  K₃ X := K.K₃ (F.obj X)
  row_f X := K.row_f (F.obj X)
  row_g X := K.row_g (F.obj X)
  map₁ u := K.map₁ (F.map u)
  map₂ u := K.map₂ (F.map u)
  map₃ u := K.map₃ (F.map u)

/-- **The reindexed kernel row map is the original map on the reindexed source arrow.**
For u:X→Y in D, the actual reindexed restricted component is obtained
by restricting L.map(F.map u). This gives exactly K.kernelRowMap(F.map u)
on the unchanged original submodule endpoints Kᵢ(FX),Kᵢ(FY), with no
expected source-coordinate comparison map.

Source: derived here.
-/
theorem reindex_kernelRowMap {X Y : D} (u : X ⟶ Y) :
    (K.reindex F).kernelRowMap u = K.kernelRowMap (F.map u) := rfl

/-- **The reindexed quotient row map is the original quotient map on F.map u.**
For u:X→Y, native mapQ acts by [x]↦[L.map(F.map u)(x)] on the same
original quotient objects. The reindexed data therefore give exactly the
original K.quotientRowMap(F.map u), with no target-model or quotient isomorphism premise.

Source: derived here.
-/
theorem reindex_quotientRowMap {X Y : D} (u : X ⟶ Y) :
    (K.reindex F).quotientRowMap u = K.quotientRowMap (F.map u) := rfl

/-- **Native source pullback identifies the actual kernel sequence functors.**
For F and K, objectwise identity on K.kernelRow(FX) defines a natural
isomorphism from the reindexed kernel functor to F followed by the original
kernel functor. Its naturality is the original map identity above; no kernel
preservation by an additive target functor or expected isomorphism is assumed.

Source: derived here.
-/
def reindexKernelFunctorIso : (K.reindex F).kernelRowFunctor ≅ F ⋙ K.kernelRowFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y u; simp only [Category.comp_id, Category.id_comp]; rfl)

/-- **Native source pullback identifies the actual quotient sequence functors.**
For F and K, each original quotient row K.quotientRow(FX) is unchanged.
Its identity components give the natural isomorphism between the reindexed
quotient functor and F⋙K.quotientRowFunctor, using only actual source functor
composition and native mapQ, with no exactness or quotient-model hypothesis.

Source: derived here.
-/
def reindexQuotientFunctorIso :
    (K.reindex F).quotientRowFunctor ≅ F ⋙ K.quotientRowFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y u; simp only [Category.comp_id, Category.id_comp]; rfl)

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
