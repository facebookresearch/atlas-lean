/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonTargetReflection

/-!
# Native comparison reflection with local original target-arrow data

The global target preservation/reflection classes can be stronger than needed.
For original mono f and actual Ff, a single equivalence Mono(E(Ff))↔Mono(Ff)
identifies native comparison Iso after F⋙E and before E. The epi/cokernel
dual similarly uses only the actual original arrow. To avoid supplied outcome
maps, the useful structural forms use explicit target split retractions/sections
and local cancellation implications on original map equalities, not a comparison
Iso or kernel-model conclusion premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD uK vK

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} [Category.{vK} K] [Abelian K]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (E : D ⥤ K) [E.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

/-- **Local injectivity of target mapping on original precomposition equalities reflects mono.**
For h=F(f), suppose every original a,b:Z→F(X) with E(a)=E(b) is
already equal. If E(h) is mono, equality a;h=b;h maps to equal E
composites, cancels E(h), then the original local condition reflects a=b.
This is structural map cancellation, not an expected comparison/model outcome premise.

Source: derived here.
-/
theorem mono_map_of_local_target_injective
    (he : ∀ {Z : D} (a b : Z ⟶ F.obj X), E.map a = E.map b → a = b)
    [Mono (E.map (F.map f))] : Mono (F.map f) := by
  constructor
  intro Z a b hab
  apply he a b
  apply (cancel_mono (E.map (F.map f))).mp
  simpa only [← E.map_comp] using congrArg E.map hab

/-- **Local injectivity of target mapping on original postcomposition equalities reflects epi.**
For h=F(f), suppose E(a)=E(b) implies a=b for original arrows from F(Y).
Equality h;a=h;b maps to equal target composites, cancels epi E(h), then
local original map injectivity proves a=b. No full E faithfulness, quotient
comparison or expected coefficient preservation outcome is assumed.

Source: derived here.
-/
theorem epi_map_of_local_target_injective
    (he : ∀ {Z : D} (a b : F.obj Y ⟶ Z), E.map a = E.map b → a = b)
    [Epi (E.map (F.map f))] : Epi (F.map f) := by
  constructor
  intro Z a b hab
  apply he a b
  apply (cancel_epi (E.map (F.map f))).mp
  simpa only [← E.map_comp] using congrArg E.map hab

/-- **An actual original-mono comparison failure survives local target map injectivity.**
For original mono f and F(f) nonmono, the local original E-map injectivity
above rules out mono E(Ff). The native original-mono criterion therefore
makes κ_(F⋙E) non-epi, without full target faithfulness or assumed comparison
failure/preservation outcomes as data.

Source: derived here.
-/
theorem kernelComparison_not_epi_of_local_target_injective [Mono f] [HasKernel f]
    (he : ∀ {Z : D} (a b : Z ⟶ F.obj X), E.map a = E.map b → a = b)
    (hF : ¬ Mono (F.map f)) : ¬ Epi (kernelComparison f (F ⋙ E)) := by
  apply not_epi_kernelComparison_of_not_mono_map (F ⋙ E) f
  intro h
  letI := h
  exact hF (mono_map_of_local_target_injective F E f he)

/-- **An actual original-epi comparison failure survives local target map injectivity.**
For original epi f and F(f) non-epi, local postcomposition target-map
injectivity reflects epi E(Ff) to epi Ff. Hence native κ_(F⋙E) cannot
be mono, with no global target faithfulness or expected cokernel-model result
premise and the original comparison direction retained.

Source: derived here.
-/
theorem cokernelComparison_not_mono_of_local_target_injective [Epi f] [HasCokernel f]
    (he : ∀ {Z : D} (a b : F.obj Y ⟶ Z), E.map a = E.map b → a = b)
    (hF : ¬ Epi (F.map f)) : ¬ Mono (cokernelComparison f (F ⋙ E)) := by
  apply not_mono_cokernelComparison_of_not_epi_map (F ⋙ E) f
  intro h
  letI := h
  exact hF (epi_map_of_local_target_injective F E f he)

end CategoryTheory.Limits
