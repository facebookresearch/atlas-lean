/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveZeroCoefficients
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Detecting zero coefficient objects on finite projective modules

For an additive functor \(F:R\text{-Mod}\to E\), the native identity-zero
criterion \(\operatorname{IsZero}(X)\leftrightarrow 1_X=0\) converts the
finite-projective coefficient theorem into object vanishing. This uses the
identity transformation of \(F\), rather than constructing a replacement
zero functor or assuming a desired object isomorphism.

The target is any preadditive category, with no global zero-object or
abelian hypothesis. Ring, carrier and target universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uR vM uE vE

namespace CategoryTheory.Functor

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **A zero generator object gives zero finite-projective objects.** If
\(F(\operatorname{Shrink}R)\) is zero, then \(F(M)\) is zero for every
finitely generated projective \(R\)-module \(M\).

**Hypotheses.** \(F\) is additive, \(E\) is preadditive, and \(R\) is small
in the carrier universe. No exactness or scalar linearity over \(R\) is
assumed; the identity component is the actual native identity on \(F(M)\).

Source: derived here. -/
theorem isZero_obj_of_finite_projective
    (F : ModuleCat.{vM} R ⥤ E) [F.Additive]
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : IsZero (F.obj (ModuleCat.of R (Shrink.{vM} R)))) : IsZero (F.obj M) := by
  have hgen : (𝟙 F).app (ModuleCat.of R (Shrink.{vM} R)) = 0 :=
    (IsZero.iff_id_eq_zero _).mp hR
  have h := NatTrans.zero_app_of_finite_projective F F (𝟙 F) M hgen
  exact (IsZero.iff_id_eq_zero _).mpr h

/-- **Finite-projective object vanishing is generator vanishing.** The
equivalence is
\(\forall M\text{ finite projective},\operatorname{IsZero}(F(M))\)
\(\leftrightarrow\operatorname{IsZero}(F(\operatorname{Shrink}R))\).

**Hypotheses.** \(R\) is an arbitrary ring small in the carrier universe,
and \(F\) is additive with preadditive target. The zero module remains in
the quantifier and is not substituted for a nonzero witness.

Source: derived here. -/
theorem isZero_obj_on_finite_projectives_iff
    (F : ModuleCat.{vM} R ⥤ E) [F.Additive] :
    (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
      IsZero (F.obj M)) ↔ IsZero (F.obj (ModuleCat.of R (Shrink.{vM} R))) := by
  have h := NatTrans.zero_app_on_finite_projectives_iff F F (𝟙 F)
  change (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
    𝟙 (F.obj M) = 0) ↔ 𝟙 (F.obj (ModuleCat.of R (Shrink.{vM} R))) = 0 at h
  simpa only [← IsZero.iff_id_eq_zero] using h

/-- **An actual nonzero finite-projective coefficient object is detected.**
Some finite projective \(M\) has nonzero \(F(M)\) if and only if the small
regular-generator object is nonzero.

**Hypotheses.** \(F\) is additive, \(E\) is preadditive, and \(R\) is small
in the carrier universe. Nonzero means failure of the native \(\operatorname{IsZero}\)
predicate, so an actual object is retained in the existential conclusion.

Source: derived here. -/
theorem exists_finite_projective_nonzero_obj_iff
    (F : ModuleCat.{vM} R ⥤ E) [F.Additive] :
    (∃ M : ModuleCat.{vM} R,
      Module.Finite R M ∧ Module.Projective R M ∧ ¬ IsZero (F.obj M)) ↔
      ¬ IsZero (F.obj (ModuleCat.of R (Shrink.{vM} R))) := by
  classical
  have h := isZero_obj_on_finite_projectives_iff F
  simpa only [not_forall, not_imp] using not_congr h

end CategoryTheory.Functor
