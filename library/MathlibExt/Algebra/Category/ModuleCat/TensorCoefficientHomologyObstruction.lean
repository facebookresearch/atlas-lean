/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Actual native homology obstruction caused by nonflat coefficient tensoring

An original coefficient short complex with first map zero and second map
monic has zero native homology. If tensoring its second map produces zero
but its tensor middle object is nonzero, the actual mapped short complex
has nonzero native homology. This is an explicit obstruction to preserving
the original homology vanishing and original exactness.

The native actual short-complex map and native zero-map homology data are
reused. No homology factory, exact-tensor premise, or desired nonflat outcome
is supplied. The concrete client proves its tensor map and middle value.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe uR vM

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable (M : ModuleCat.{max uR vM} R) (S : ShortComplex (ModuleCat.{max uR vM} R))

/-- **An original zero-first-map monic coefficient complex has zero native homology.**
If \(S.f=0\) and \(S.g\) is monic, then \(H(S)=0\).

**Context.** Native exactness with first map zero is equivalent to
monicity of the actual second map. No tensor functor or exactness assumption is involved.

Source: derived here. -/
theorem originalCoefficientHomology_isZero (hf : S.f = 0) [Mono S.g] : IsZero S.homology :=
  (S.exact_iff_isZero_homology).mp ((S.exact_iff_mono hf).mpr inferInstance)

/-- **An actual zero tensor map and nonzero tensor middle object obstruct native homology zero.**
If \(S.f=0\), \((1_M\otimes S.g)=0\) and \(M\otimes S.X_2\ne0\),
then \(H(M\otimes S)\ne0\), where tensoring acts on coefficient objects on the right.

**Context.** The mapped short complex is native \(S.map(\operatorname{tensorLeft}M)\).
The two actual zero maps force its homology to identify with its original
middle object; the nonzero-object premise is proved by the concrete tensor probe.

Source: derived here. -/
theorem tensorCoefficientHomology_not_isZero (hf : S.f = 0)
    (hg : (tensorLeft M).map S.g = 0) (hmid : ¬ IsZero ((tensorLeft M).obj S.X₂)) :
    ¬ IsZero (S.map (tensorLeft M)).homology := by
  intro hz
  have hex := ((S.map (tensorLeft M)).exact_iff_isZero_homology).mpr hz
  have hfirst : (S.map (tensorLeft M)).f = 0 := by
    change (tensorLeft M).map S.f = 0
    rw [hf, Functor.map_zero]
  exact hmid (hex.isZero_of_both_zeros hfirst hg)

/-- **Actual nonflat tensoring can destroy original coefficient exactness.**
Under \(S.f=0\), \((1_M\otimes S.g)=0\), \(M\otimes S.X_2\ne0\),
the original mapped coefficient complex is not exact.

**Context.** The native homology nonzero result is just proved from
the actual maps and middle object, and native exactness detects native homology zero.

Source: derived here. -/
theorem tensorCoefficientComplex_not_exact (hf : S.f = 0)
    (hg : (tensorLeft M).map S.g = 0) (hmid : ¬ IsZero ((tensorLeft M).obj S.X₂)) :
    ¬ (S.map (tensorLeft M)).Exact := by
  intro hex
  exact tensorCoefficientHomology_not_isZero M S hf hg hmid
    (((S.map (tensorLeft M)).exact_iff_isZero_homology).mp hex)

/-- **The actual tensor coefficient data give an original homology-vanishing counterexample.**
If \(S.f=0\), \(S.g\) is monic, \((1_M\otimes S.g)=0\),
and \(M\otimes S.X_2\ne0\), then \(H(S)=0\) but \(H(S.map(\operatorname{tensorLeft}M))\ne0\).

**Context.** Original monicity earns the original vanishing, while
the actual tensor map and nonzero probe earn its failure after tensoring.
No assumed exact-tensor or desired homology comparison is used.

Source: derived here. -/
theorem original_vanishing_tensor_homology_obstruction (hf : S.f = 0) [Mono S.g]
    (hg : (tensorLeft M).map S.g = 0) (hmid : ¬ IsZero ((tensorLeft M).obj S.X₂)) :
    IsZero S.homology ∧ ¬ IsZero (S.map (tensorLeft M)).homology :=
  ⟨originalCoefficientHomology_isZero S hf, tensorCoefficientHomology_not_isZero M S hf hg hmid⟩

end MathlibExt.TensorCoefficientQuotient
