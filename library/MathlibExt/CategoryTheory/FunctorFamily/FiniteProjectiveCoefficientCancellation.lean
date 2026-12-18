/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientZeroProfiles

/-!
# Cancellation and support of finite-projective coefficient composites

An actual nonzero composite coefficient has two nonzero factors on the same
finite projective module. Its support is therefore contained in the
intersection of the two supports; equality is not claimed from unrelated
witnesses. A monomorphism postfactor on the generator, propagated through
finite products, gives equality with the first support. An epimorphism
prefactor, propagated through finite coproducts, gives equality with the
second support.

The original composition order is retained. No exact functor or desired
comparison isomorphism is assumed, and the target is only preadditive.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uI uR vM uE vE

namespace CategoryTheory.NatTrans

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **A generator monomorphism postfactor detects zero composites.** On a
finite projective \(M\), \(\alpha_M\gg\beta_M=0\) precisely when \(\alpha_M=0\).

**Hypotheses.** \(G,H\) are additive and \(\beta_{\operatorname{Shrink}R}\)
is a monomorphism. The actual \(\beta_M\) is obtained by the existing
finite-product criterion. No additivity of \(F\) is needed for cancellation.

Source: derived here. -/
theorem comp_app_eq_zero_iff_of_generator_mono
    (F G H : ModuleCat.{vM} R ⥤ E) [G.Additive] [H.Additive]
    (α : F ⟶ G) (β : G ⟶ H) (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M]
    [Mono (β.app (ModuleCat.of R (Shrink.{vM} R)))] :
    (α ≫ β).app M = 0 ↔ α.app M = 0 := by
  letI : Mono (β.app M) := mono_app_of_finite_projective G H β M
  change α.app M ≫ β.app M = 0 ↔ α.app M = 0
  constructor
  · intro h
    apply (cancel_mono (β.app M)).mp
    rw [h, zero_comp]
  · intro h
    rw [h, zero_comp]

/-- **A generator epimorphism prefactor detects zero composites.** On a
finite projective \(M\), \(\alpha_M\gg\beta_M=0\) precisely when \(\beta_M=0\).

**Hypotheses.** \(F,G\) are additive and \(\alpha_{\operatorname{Shrink}R}\)
is an epimorphism. The finite-coproduct criterion supplies the actual
\(\alpha_M\); no additivity of the last functor is needed.

Source: derived here. -/
theorem comp_app_eq_zero_iff_of_generator_epi
    (F G H : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive]
    (α : F ⟶ G) (β : G ⟶ H) (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M]
    [Epi (α.app (ModuleCat.of R (Shrink.{vM} R)))] :
    (α ≫ β).app M = 0 ↔ β.app M = 0 := by
  letI : Epi (α.app M) := epi_app_of_finite_projective F G α M
  change α.app M ≫ β.app M = 0 ↔ β.app M = 0
  constructor
  · intro h
    apply (cancel_epi (α.app M)).mp
    rw [h, comp_zero]
  · intro h
    rw [h, comp_zero]

end CategoryTheory.NatTrans

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {R : Type uR} [Ring R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **A nonzero composite supplies a common nonzero witness.** Composite
support is contained in the intersection of the two actual factor supports.

**Hypotheses.** The coefficient transformations have the displayed
composition order. The same finite projective module witnesses both
nonzero factors; no claim combines unrelated witnesses into an equality.

Source: derived here. -/
theorem finiteProjectiveCoefficientSupport_comp_subset
    (F G H : I → ModuleCat.{vM} R ⥤ E)
    (α : ∀ i, F i ⟶ G i) (β : ∀ i, G i ⟶ H i) :
    finiteProjectiveCoefficientNonzeroSupport F H (fun i => α i ≫ β i) ⊆
      finiteProjectiveCoefficientNonzeroSupport F G α ∩
        finiteProjectiveCoefficientNonzeroSupport G H β := by
  rintro i ⟨M, hfin, hproj, hne⟩
  change (α i).app M ≫ (β i).app M ≠ 0 at hne
  constructor
  · refine ⟨M, hfin, hproj, ?_⟩
    intro h
    apply hne
    rw [h, zero_comp]
  · refine ⟨M, hfin, hproj, ?_⟩
    intro h
    apply hne
    rw [h, comp_zero]

section Detection

variable [Small.{vM} R]

/-- **A generator-mono postfactor preserves the first actual support.**
The composite support equals the support of \(\alpha\).

**Hypotheses.** Every \(G_i,H_i\) is additive and every generator
component \(\beta_i\) is mono. Finite-product detection supplies the actual
mono on each finite projective witness, retaining its source module.

Source: derived here. -/
theorem finiteProjectiveCoefficientSupport_comp_eq_of_generator_mono
    (F G H : I → ModuleCat.{vM} R ⥤ E)
    (α : ∀ i, F i ⟶ G i) (β : ∀ i, G i ⟶ H i)
    [instG : ∀ i, (G i).Additive] [instH : ∀ i, (H i).Additive]
    [instβ : ∀ i, Mono ((β i).app (ModuleCat.of R (Shrink.{vM} R)))] :
    finiteProjectiveCoefficientNonzeroSupport F H (fun i => α i ≫ β i) =
      finiteProjectiveCoefficientNonzeroSupport F G α := by
  apply Set.ext
  intro i
  letI : (G i).Additive := instG i
  letI : (H i).Additive := instH i
  letI : Mono ((β i).app (ModuleCat.of R (Shrink.{vM} R))) := instβ i
  constructor
  · intro h
    exact (finiteProjectiveCoefficientSupport_comp_subset F G H α β h).1
  · rintro ⟨M, hfin, hproj, hne⟩
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    refine ⟨M, hfin, hproj, ?_⟩
    intro h
    exact hne ((NatTrans.comp_app_eq_zero_iff_of_generator_mono
      (F i) (G i) (H i) (α i) (β i) M).mp h)

/-- **A generator-epi prefactor preserves the second actual support.**
The composite support equals the support of \(\beta\).

**Hypotheses.** Every \(F_i,G_i\) is additive and every generator
component of \(\alpha_i\) is epi. The finite-coproduct criterion supplies
actual epis on the retained finite projective witnesses.

Source: derived here. -/
theorem finiteProjectiveCoefficientSupport_comp_eq_of_generator_epi
    (F G H : I → ModuleCat.{vM} R ⥤ E)
    (α : ∀ i, F i ⟶ G i) (β : ∀ i, G i ⟶ H i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive]
    [instα : ∀ i, Epi ((α i).app (ModuleCat.of R (Shrink.{vM} R)))] :
    finiteProjectiveCoefficientNonzeroSupport F H (fun i => α i ≫ β i) =
      finiteProjectiveCoefficientNonzeroSupport G H β := by
  apply Set.ext
  intro i
  letI : (F i).Additive := instF i
  letI : (G i).Additive := instG i
  letI : Epi ((α i).app (ModuleCat.of R (Shrink.{vM} R))) := instα i
  constructor
  · intro h
    exact (finiteProjectiveCoefficientSupport_comp_subset F G H α β h).2
  · rintro ⟨M, hfin, hproj, hne⟩
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    refine ⟨M, hfin, hproj, ?_⟩
    intro h
    exact hne ((NatTrans.comp_app_eq_zero_iff_of_generator_epi
      (F i) (G i) (H i) (α i) (β i) M).mp h)

end Detection

end CategoryTheory.FunctorFamily
