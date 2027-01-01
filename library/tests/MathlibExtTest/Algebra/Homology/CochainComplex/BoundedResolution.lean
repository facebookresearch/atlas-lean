/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CochainComplex.BoundedResolution

/-!
# Tests: bounded resolutions of complexes with bounded homology

Throughout, `P` is a class of projective objects of an abelian category that is closed under finite
products, and `K` is a cochain complex.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace MathlibExtTest.Algebra.Homology.CochainComplex.BoundedResolution

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
  [P.IsClosedUnderFiniteProducts] (hP : P ≤ isProjective C) (K : CochainComplex C ℤ)

include hP

/-- Suppose that the homology of `K` is concentrated in degree zero and has a `P`-resolution of
length `d`. Then there is a quasi-isomorphism to `K` from a complex with terms in `P` in the degrees
`[-d, 0]`. -/
example [K.IsGE 0] [K.IsLE 0] {d : ℕ} (hK : P.hasFiniteResolutionOfLength d (K.homology 0)) :
    ∃ (L : CochainComplex C ℤ) (f : L ⟶ K), QuasiIso f ∧ L.IsStrictlyGE (-d) ∧
      L.IsStrictlyLE 0 ∧ ∀ i, P (L.X i) := by
  simpa using K.exists_quasiIso_of_hasFiniteResolutionOfLength P hP 0 0 d fun i h₀ h₁ ↦
    le_antisymm h₁ h₀ ▸ hK

/-- If the homology of `K` vanishes outside the degrees `[a, b]` and lies in `P`, there is a
quasi-isomorphism to `K` from a complex with terms in `P` in the same degrees. -/
example (a b : ℤ) [K.IsGE a] [K.IsLE b] (hK : ∀ i, P (K.homology i)) :
    ∃ (L : CochainComplex C ℤ) (f : L ⟶ K), QuasiIso f ∧ L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
      ∀ i, P (L.X i) := by
  simpa using K.exists_quasiIso_of_hasFiniteResolutionOfLength P hP a b 0 fun i _ _ ↦
    .zero _ (hK i)

/-- If `K` is acyclic, it has no homology outside the empty interval `[1, 0]`, and there is a
quasi-isomorphism to `K` from a complex all of whose terms are zero. -/
example (hK : K.Acyclic) :
    ∃ (L : CochainComplex C ℤ) (f : L ⟶ K), QuasiIso f ∧ ∀ i, IsZero (L.X i) := by
  have : K.IsGE 1 := (K.isGE_iff 1).2 fun i _ ↦ hK i
  have : K.IsLE 0 := (K.isLE_iff 0).2 fun i _ ↦ hK i
  obtain ⟨L, f, hf, h₁, h₀, -⟩ :=
    K.exists_quasiIso_of_hasFiniteResolutionOfLength P hP 1 0 0 fun i h₀ h₁ ↦ by omega
  exact ⟨L, f, hf, fun i ↦ (le_or_gt i 0).elim (fun hi ↦ L.isZero_of_isStrictlyGE (1 - (0 : ℕ)) i)
    fun hi ↦ L.isZero_of_isStrictlyLE 0 i⟩

end MathlibExtTest.Algebra.Homology.CochainComplex.BoundedResolution
