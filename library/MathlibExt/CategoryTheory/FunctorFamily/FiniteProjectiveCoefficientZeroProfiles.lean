/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveZeroCoefficients
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveFailureProfiles

/-!
# Nonzero coefficient support on finite projective modules

For a family of natural coefficient maps, support means that an actual
finite projective module has a nonzero component. Under additivity this is
the existing objectwise Arrow failure support for the zero property at the
small regular generator. Thus upper bounds and exact boundary degrees use
the original full coefficient diagrams and the original component maps.

An empty support has no exact degree, even at zero. The statements retain
all finite projective modules, including the zero module, without requiring
any bound or failure witness as an outcome hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uI uR vM uE vE

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {R : Type uR} [Ring R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **Actual nonzero coefficient support.** The index \(i\) lies in support
when some finite projective \(M\) has \(\alpha_{i,M}\ne0\).

**Hypotheses.** \(R\) is a ring, \(E\) is preadditive, and \(\alpha_i\) are
natural transformations between the displayed functors. The definition
requires no additive functor, small-generator, or boundedness assumption.

Source: derived here. -/
def finiteProjectiveCoefficientNonzeroSupport
    (F G : I → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i) : Set I :=
  finiteProjectiveFailureSupport (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α

section Detection

variable [Small.{vM} R]

local instance eqZeroRetracts :
    (fun {X Y : E} (f : X ⟶ Y) => f = 0).IsStableUnderRetracts :=
  zeroMorphisms_isStableUnderRetracts (D := E)

/-- **The full coefficient support is the generator Arrow support.** The
actual finite-projective support equals the canonical objectwise support
of \(\alpha_i\)'s Arrow diagram at \(\operatorname{Shrink}R\).

**Hypotheses.** \(R\) is small in the carrier universe and every \(F_i,G_i\)
is additive. The zero property has the proved finite stability and the
existing arrow-retract stability; the index universe remains independent.

Source: derived here. -/
theorem finiteProjectiveCoefficientNonzeroSupport_eq_objectSupport
    (F G : I → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive] :
    finiteProjectiveCoefficientNonzeroSupport F G α =
      ArrowFailure.objectSupport (fun {X Y : E} (f : X ⟶ Y) => f = 0)
        (fun i => (α i).coefficientArrowDiagram) (ModuleCat.of R (Shrink.{vM} R)) := by
  exact finiteProjectiveFailureSupport_eq_objectSupport
    (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α

/-- **Membership is a nonzero generator component.** An index is in
finite-projective coefficient support exactly when
\(\alpha_{i,\operatorname{Shrink}R}\ne0\).

**Hypotheses.** Both coefficient families are additive, the target is
preadditive, and \(R\) is small in the carrier universe. The left side still
contains an actual finite-projective witness rather than an assumed type.

Source: derived here. -/
theorem mem_finiteProjectiveCoefficientNonzeroSupport_iff
    (F G : I → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive] (i : I) :
    i ∈ finiteProjectiveCoefficientNonzeroSupport F G α ↔
      (α i).app (ModuleCat.of R (Shrink.{vM} R)) ≠ 0 := by
  exact Set.ext_iff.mp
    (finiteProjectiveCoefficientNonzeroSupport_eq_objectSupport F G α) i

/-- **Strict coefficient bounds are generator bounds.** Vanishing
\(\alpha_{n,M}=0\) for every finite projective \(M\) and every \(n>d\)
is the canonical objectwise Arrow upper bound at the small generator.

**Hypotheses.** \(R\) is small in the carrier universe, all coefficient
functors are additive, and \(d\) is a natural number. No bound is assumed
in advance and the strict inequality \(n>d\) is retained.

Source: derived here. -/
theorem finiteProjectiveCoefficient_holdsAbove_iff
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    (∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → (α n).app M = 0) ↔
      ArrowFailure.HoldsAboveAt (fun {X Y : E} (f : X ⟶ Y) => f = 0)
        (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d := by
  exact finiteProjective_holdsAbove_iff
    (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α d

/-- **A coefficient exact degree has an actual nonzero boundary.** A strict
bound \(d\) and a nonzero finite-projective component in degree \(d\) are
equivalent to the existing exact Arrow degree at the generator.

**Hypotheses.** \(R\) is small in the carrier universe and the coefficient
functors are additive. The bound and witness appear in the conclusion; no
desired exact-degree premise replaces their construction.

Source: derived here. -/
theorem finiteProjectiveCoefficient_hasDimension_iff
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → (α n).app M = 0) ∧
      d ∈ finiteProjectiveCoefficientNonzeroSupport F G α) ↔
      ArrowFailure.HasDimensionAt (fun {X Y : E} (f : X ⟶ Y) => f = 0)
        (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d := by
  exact finiteProjective_hasDimension_iff
    (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α d

/-- **Empty coefficient support has no exact degree.** An everywhere-zero
finite-projective coefficient family has no exact Arrow degree at its
generator, including degree zero.

**Hypotheses.** \(R\) is small in the carrier universe, all coefficient
functors are additive, and the actual support is empty. This distinguishes
absence of a boundary from an upper bound of zero.

Source: derived here. -/
theorem not_hasDimensionAt_of_finiteProjectiveCoefficientSupport_eq_empty
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive]
    (h : finiteProjectiveCoefficientNonzeroSupport F G α = ∅) (d : ℕ) :
    ¬ ArrowFailure.HasDimensionAt (fun {X Y : E} (f : X ⟶ Y) => f = 0)
      (fun n => (α n).coefficientArrowDiagram)
      (ModuleCat.of R (Shrink.{vM} R)) d := by
  exact not_hasDimensionAt_of_finiteProjectiveFailureSupport_eq_empty
    (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α h d

end Detection

end CategoryTheory.FunctorFamily
