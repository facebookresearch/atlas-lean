/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaEndpointCharts

/-!
# Intrinsic connecting maps detect splittings

For a short exact sequence in an abelian category, its single connecting map vanishes exactly
when the sequence splits.
The forward implication uses the distinguished triangle and fullness
of the single embedding; its section is read back into the category. Endpoint charts preserve
this criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **A splitting of the sequence annihilates its connecting map.**
For abelian C, hS:S.ShortExact and s:S.Splitting,
map the section s.s of S.g into the single category. It makes
single(S.g) split epic, so the distinguished triangle has third map zero.
The conclusion is hS.singleδ=0 for the same S.
-/
theorem singleDelta_eq_zero_of_splitting (s : S.Splitting) : hS.singleδ = 0 := by
  haveI : IsSplitEpi ((DerivedCategory.singleFunctor C 0).map S.g) :=
    ⟨⟨(DerivedCategory.singleFunctor C 0).map s.s, by rw [← Functor.map_comp, s.s_g,
      Functor.map_id]⟩⟩
  exact hS.singleTriangle.mor₃_eq_zero_of_epi₂ hS.singleTriangle_distinguished
    (inferInstance : Epi ((DerivedCategory.singleFunctor C 0).map S.g))

/-- **Zero connecting map gives a section of the epimorphism.**
For abelian C and hS, assume only hS.singleδ=0. Triangle
exactness factors the identity of single(S.X₃) through single(S.g).
Fullness of DerivedCategory.singleFunctor reads this factor as an s:S.X₃→S.X₂,
and faithfulness gives s;S.g=id, in the category C.
-/
theorem exists_section_of_singleDelta_eq_zero (hz : hS.singleδ = 0) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  obtain ⟨s, hs⟩ := hS.singleTriangle.coyoneda_exact₃
    hS.singleTriangle_distinguished (𝟙 ((DerivedCategory.singleFunctor C 0).obj S.X₃))
    (by change (𝟙 _) ≫ hS.singleδ = 0; rw [Category.id_comp, hz])
  obtain ⟨s₀, hs₀⟩ := (DerivedCategory.singleFunctor C 0).map_surjective s
  refine ⟨s₀, (DerivedCategory.singleFunctor C 0).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_id, hs₀]
  exact hs.symm

/-- **The connecting map vanishes exactly for splittings of the sequence.**
For abelian C and hS:S.ShortExact, hS.singleδ=0 iff
Nonempty S.Splitting. A zero map supplies the section, and Splitting.ofExactOfSection gives the
retraction and total identity.
-/
theorem singleDelta_eq_zero_iff_splitting :
    hS.singleδ = 0 ↔ Nonempty S.Splitting := by
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := exists_section_of_singleDelta_eq_zero hS hz
    exact ⟨Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩
  · rintro ⟨s⟩
    exact singleDelta_eq_zero_of_splitting hS s

/-- **A nonsplit short exact sequence has a nonzero connecting map.**
For hS in an abelian category, ¬Nonempty S.Splitting implies hS.singleδ ≠ 0.
-/
theorem singleDelta_ne_zero_of_nonsplit (hn : ¬ Nonempty S.Splitting) :
    hS.singleδ ≠ 0 := by
  intro hz
  exact hn ((singleDelta_eq_zero_iff_splitting hS).mp hz)

/-- **endpoint coordinates detect splitting of the same sequence.**
For hS, b₁:S.X₁≅K and b₃:S.X₃≅Q, the charted map is zero
iff S has a splitting. The criterion cancels charts and uses the
intrinsic zero/splitting theorem, without a chart-dependent premise.
-/
theorem singleDeltaInCharts_eq_zero_iff_splitting {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts hS b₁ b₃ = 0 ↔ Nonempty S.Splitting := by
  rw [singleDeltaInCharts_eq_zero_iff, singleDelta_eq_zero_iff_splitting]

/-- **Every endpoint presentation retains a nonsplit connecting map.**
For hS and ¬Nonempty S.Splitting, any b₁:S.X₁≅K,b₃:S.X₃≅Q
gives nonzero singleDeltaInCharts hS b₁ b₃. Neither kernel nor cokernel
coordinates can erase the same extension obstruction.
-/
theorem singleDeltaInCharts_ne_zero_of_nonsplit {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) (hn : ¬ Nonempty S.Splitting) :
    singleDeltaInCharts hS b₁ b₃ ≠ 0 := by
  intro hz
  exact hn ((singleDeltaInCharts_eq_zero_iff_splitting hS b₁ b₃).mp hz)

end CategoryTheory.ShortComplex
