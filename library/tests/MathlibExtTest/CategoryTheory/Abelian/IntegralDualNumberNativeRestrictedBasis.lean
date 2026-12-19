/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeFreeUnitRetraction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The original integral restriction of the regular dual-number ring has its native basis

The actual restricted module has the two original integer coordinates. Their
explicit inverse is the original ring pair, so native Basis.ofEquivFun earns a
rank-two basis and native projective_of_free gives projectivity. No projectivity
of an arbitrary mapped module is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeRestrictedBasis

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction

/-- **The actual restricted regular module has its original rank-two integer coordinates.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and native integer restriction $F$.
The actual integer-linear equivalence $FP\simeq_{\mathbb Z}(\operatorname{Fin}2\to
\mathbb Z)$ sends $(a,b)$ to $(a,b)$ and has inverse $v\mapsto(v(0),v(1))$.
The original restricted integer action multiplies both coordinates, which proves
the scalar law; no module comparison or basis is supplied as a premise.

Source: derived here. -/
def restrictedRegularCoordinates : F.obj P ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.fst, x.snd]
  invFun x := (⟨x 0, x 1⟩ : R)
  left_inv x := by apply TrivSqZeroExt.ext <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' n x := by
    funext i
    fin_cases i
    · change (algebraMap ℤ R n * x).fst = n * x.fst
      rfl
    · change (algebraMap ℤ R n * x).snd = n * x.snd
      change n * x.snd + 0 * x.fst = n * x.snd
      simp

/-- **The actual rank-two coordinates earn the native restricted regular basis.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native integer restriction $F$
and the proved actual integer-linear coordinate equivalence.
Native $\mathrm{Basis.ofEquivFun}$ gives $b:\mathrm{Basis}(\operatorname{Fin}2,\mathbb Z,FP)$.
Its coordinate vectors correspond to the original ring elements one and epsilon;
the basis is constructed from the explicit original inverse.

Source: derived here. -/
def restrictedRegularBasis : Basis (Fin 2) ℤ (F.obj P) :=
  Basis.ofEquivFun restrictedRegularCoordinates

/-- **The actual native restricted regular module is projective.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and native integer restriction $F$.
The actual $FP$ is projective in $\operatorname{ModuleCat}^{0}(\mathbb Z)$.
Its proved native rank-two basis applies native projective_of_free. This is an
earned property of this fixed original ring module, not a hypothesis about
images of arbitrary original projective modules.

Source: derived here. -/
lemma restrictedRegular_projective : Projective (F.obj P) :=
  ModuleCat.projective_of_free restrictedRegularBasis

end MathlibExtTest.IntegralDualNumberNativeRestrictedBasis
