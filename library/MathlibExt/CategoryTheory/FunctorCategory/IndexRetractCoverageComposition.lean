/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FunctorCategory.IndexRetractCoverageCoefficientReflection

/-!
# Actual composition of index-object retract coverage

A category index functor L:K→J covers j when j is an actual retract of
some L(k). If M:T→K has the same property, apply L to the second
index retract and compose the actual inclusions/projections. This earns
coverage by M⋙L without equality or surjectivity of its object map.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory

universe uT vT uK vK uJ vJ

variable {T : Type uT} [Category.{vT} T]
  {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  (M : T ⥤ K) (L : K ⥤ J)

/-- **Two actual index-object retract covers compose through native functor mapping.**
For M:T→K,L:K→J, assume every k is a retract of some M(t) and every
j is a retract of some L(k). Map the first retract under L, then compose
its inclusion/projection with the second retract. Their split identities
earn an actual j◁L(M(t)) witness, with no expected coverage outcome premise.

Source: derived here.
-/
theorem indexRetractCoverage_comp
    (hM : ∀ k : K, ∃ t : T, Nonempty (Retract k (M.obj t)))
    (hL : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k))) :
    ∀ j : J, ∃ t : T, Nonempty (Retract j ((M ⋙ L).obj t)) := by
  intro j
  obtain ⟨k, ⟨r⟩⟩ := hL j
  obtain ⟨t, ⟨s⟩⟩ := hM k
  exact ⟨t, ⟨r.trans (s.map L)⟩⟩

/-- **Actual surjective object coverage supplies structural retract coverage.**
For L:K→J with a surjective object function and j:J, choose k with
L(k)=j. The identity native retract supplies j◁L(k). Thus ordinary
surjective coverage is a special case of the structural index condition.

Source: derived here.
-/
theorem indexRetractCoverage_of_surjective
    (hL : Function.Surjective L.obj) :
    ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)) := by
  intro j
  obtain ⟨k, rfl⟩ := hL j
  exact ⟨k, ⟨Retract.refl _⟩⟩

end CategoryTheory
