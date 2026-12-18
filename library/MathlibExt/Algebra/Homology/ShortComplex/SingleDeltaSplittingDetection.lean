/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaEndpointCharts

/-!
# Intrinsic connecting maps detect actual splittings

For a genuine short exact sequence in an abelian category, its native
single connecting map vanishes exactly when the original sequence splits.
The forward implication uses the native distinguished triangle and fullness
of the native single embedding; its section is read back into the original
category. Endpoint charts preserve this criterion.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **A splitting of the original sequence annihilates its native connecting map.**
For abelian C, genuine hS:S.ShortExact and actual s:S.Splitting,
map the section s.s of S.g into the native single category. It makes
single(S.g) split epic, so the distinguished triangle has third map zero.
The conclusion is hS.singleδ=0 for the same original S.

Source: derived here.
-/
theorem singleDelta_eq_zero_of_splitting (s : S.Splitting) : hS.singleδ = 0 := by
  haveI : IsSplitEpi ((singleFunctor C 0).map S.g) :=
    ⟨⟨(singleFunctor C 0).map s.s, by rw [← Functor.map_comp, s.s_g,
      Functor.map_id]⟩⟩
  exact hS.singleTriangle.mor₃_eq_zero_of_epi₂ hS.singleTriangle_distinguished
    inferInstance

/-- **Zero native connecting map gives an actual section of the original epimorphism.**
For abelian C and genuine hS, assume only hS.singleδ=0. Native triangle
exactness factors the identity of single(S.X₃) through single(S.g).
Fullness of singleFunctor reads this factor as an actual s:S.X₃→S.X₂,
and faithfulness gives s;S.g=id, in the original category C.

Source: derived here.
-/
theorem exists_section_of_singleDelta_eq_zero (hz : hS.singleδ = 0) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  obtain ⟨s, hs⟩ := hS.singleTriangle.coyoneda_exact₃
    hS.singleTriangle_distinguished (𝟙 ((singleFunctor C 0).obj S.X₃))
    (by change (𝟙 _) ≫ hS.singleδ = 0; rw [Category.id_comp, hz])
  obtain ⟨s₀, hs₀⟩ := (singleFunctor C 0).map_surjective s
  refine ⟨s₀, (singleFunctor C 0).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_id, hs₀]
  exact hs.symm

/-- **The native connecting map vanishes exactly for splittings of the original sequence.**
For abelian C and actual hS:S.ShortExact, hS.singleδ=0 iff
Nonempty S.Splitting. A zero map supplies the original section, and native
Splitting.ofExactOfSection earns the original retraction and total identity.
No splitting or derived comparison is assumed as an extra hypothesis.

Source: derived here.
-/
theorem singleDelta_eq_zero_iff_splitting :
    hS.singleδ = 0 ↔ Nonempty S.Splitting := by
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := exists_section_of_singleDelta_eq_zero hS hz
    exact ⟨Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩
  · rintro ⟨s⟩
    exact singleDelta_eq_zero_of_splitting hS s

/-- **Non-splitting of the original sequence forces its intrinsic connecting map nonzero.**
For actual hS in abelian C, ¬Nonempty S.Splitting implies hS.singleδ≠0.
This uses the earned native zero/splitting equivalence and retains S itself.

Source: derived here.
-/
theorem singleDelta_ne_zero_of_nonsplit (hn : ¬ Nonempty S.Splitting) :
    hS.singleδ ≠ 0 := by
  intro hz
  exact hn ((singleDelta_eq_zero_iff_splitting hS).mp hz)

/-- **Actual endpoint coordinates detect splitting of the same original sequence.**
For genuine hS, b₁:S.X₁≅K and b₃:S.X₃≅Q, the charted map is zero
iff S has a splitting. The criterion cancels actual charts and uses the
native intrinsic zero/splitting theorem, without a chart-dependent premise.

Source: derived here.
-/
theorem singleDeltaInCharts_eq_zero_iff_splitting {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts hS b₁ b₃ = 0 ↔ Nonempty S.Splitting := by
  rw [singleDeltaInCharts_eq_zero_iff, singleDelta_eq_zero_iff_splitting]

/-- **Every actual endpoint presentation retains a nonsplit connecting map.**
For genuine hS and ¬Nonempty S.Splitting, any b₁:S.X₁≅K,b₃:S.X₃≅Q
gives nonzero singleDeltaInCharts hS b₁ b₃. Neither kernel nor cokernel
coordinates can erase the same original extension obstruction.

Source: derived here.
-/
theorem singleDeltaInCharts_ne_zero_of_nonsplit {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) (hn : ¬ Nonempty S.Splitting) :
    singleDeltaInCharts hS b₁ b₃ ≠ 0 := by
  intro hz
  exact hn ((singleDeltaInCharts_eq_zero_iff_splitting hS b₁ b₃).mp hz)

end CategoryTheory.ShortComplex
