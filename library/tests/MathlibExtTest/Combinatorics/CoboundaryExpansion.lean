/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CoboundaryExpansion

namespace CoboundaryExpansionTest

open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.BinaryCochain
open MathlibExt.Combinatorics.CoboundaryExpansion

section CompleteTwoVertices

private abbrev K1 := completeComplexFaces 2 1
private noncomputable abbrev X1 : PureWeightedComplex K1 1 := completeComplex 2 1 (by omega)

private theorem K1_faces_card_1 :
    facesOfCard K1 1 = ({{0}, {1}} : Finset (Finset ℕ)) := by
  rw [facesOfCard_completeComplexFaces (by omega)]
  decide

private theorem K1_faces_card_2 :
    facesOfCard K1 2 = ({{0, 1}} : Finset (Finset ℕ)) := by
  rw [facesOfCard_completeComplexFaces (by omega)]
  decide

example : coboundary K1 1 (coboundary K1 0 (1 : BinaryCochain K1 0)) = 0 :=
  coboundary_coboundary (completeComplexFaces_isSimplicialComplex 2 1) 0 1

example : (1 : BinaryCochain K1 1) ∈ coboundaries K1 0 := by
  rw [SetLike.mem_coe.symm, coboundaries_zero_eq K1
    (completeComplexFaces_isSimplicialComplex 2 1)]
  simp

example : (coboundaries (∅ : Finset (Finset ℕ)) 0 : Set (BinaryCochain ∅ 1)) = {0, 1} :=
  coboundaries_zero_eq ∅ (fun _ h _ _ => by simp at h)

example : (1 : BinaryCochain (∅ : Finset (Finset ℕ)) 1) ∈ coboundaries ∅ 0 := by
  rw [SetLike.mem_coe.symm, coboundaries_zero_eq ∅ (fun _ h _ _ => by simp at h)]
  simp

example : coboundaryDist X1 (by omega : 0 ≤ 1) (1 : BinaryCochain K1 1) = 0 := by
  rw [coboundaryDist_eq_zero_iff]
  rw [SetLike.mem_coe.symm, coboundaries_zero_eq K1
    (completeComplexFaces_isSimplicialComplex 2 1)]
  simp

private theorem X1_expansion_pos : 0 < coboundaryExpansion X1 (by omega : 0 < 1) := by
  rw [coboundaryExpansion_pos_iff_subsingleton_reducedCohomology]
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨f, hf⟩ _
  simp only [Submodule.mem_comap, Submodule.coe_subtype]
  rw [← SetLike.mem_coe, coboundaries_zero_eq K1
    (completeComplexFaces_isSimplicialComplex 2 1)]
  have hmem : ∀ v : facesOfCard K1 1, v.1 = {0} ∨ v.1 = {1} := by
    intro ⟨v, hv⟩
    rw [K1_faces_card_1] at hv
    simpa using hv
  let v0 : facesOfCard K1 1 := ⟨{0}, by rw [K1_faces_card_1]; simp⟩
  let v1 : facesOfCard K1 1 := ⟨{1}, by rw [K1_faces_card_1]; simp⟩
  let e01 : facesOfCard K1 2 := ⟨{0, 1}, by rw [K1_faces_card_2]; simp⟩
  have hcob0 : coboundary K1 1 f e01 = 0 := by
    change coboundary K1 1 f = 0 at hf
    simp [hf]
  have hsum : coboundary K1 1 f e01 = f v0 + f v1 := by
    change ((boundaryMatrix K1 1).transpose.map
      fun a => if a = 0 then (0 : ZMod 2) else 1).mulVecLin f e01 = f v0 + f v1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply,
      dotProduct]
    have huniv : (Finset.univ : Finset (facesOfCard K1 1)) = {v0, v1} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      exact hmem v
    have hv01 : v0 ≠ v1 := by decide
    have hpair01 : ({0, 1} : Finset ℕ).erase 0 = {1} ∧ ({0, 1} : Finset ℕ).erase 1 = {0} := by
      decide
    have hm0 : boundaryMatrix K1 1 v0 e01 ≠ 0 := by
      unfold boundaryMatrix
      dsimp [v0, e01]
      rw [Finset.sum_pair (by decide), hpair01.1, hpair01.2]
      simp [show ({1} : Finset ℕ) ≠ {0} from by decide]
    have hm1 : boundaryMatrix K1 1 v1 e01 ≠ 0 := by
      unfold boundaryMatrix
      dsimp [v1, e01]
      rw [Finset.sum_pair (by decide), hpair01.1, hpair01.2]
      simp only [↓reduceIte, show ({0} : Finset ℕ) ≠ {1} from by decide, add_zero]
      exact pow_ne_zero _ (by norm_num)
    rw [huniv, Finset.sum_pair hv01]
    simp [hm0, hm1]
  rw [hsum] at hcob0
  have hf_eq : f v0 = f v1 := by
    generalize hf0 : f v0 = a at hcob0
    generalize hf1 : f v1 = b at hcob0
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hcob0 (by decide)
  have hval : f v0 = 0 ∨ f v0 = 1 := by
    generalize f v0 = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hval with h0 | h1
  · left
    ext v
    rcases hmem v with hv | hv
    · have : v = v0 := Subtype.ext hv
      rw [this, h0]; rfl
    · have : v = v1 := Subtype.ext hv
      rw [this, ← hf_eq, h0]; rfl
  · right
    ext v
    rcases hmem v with hv | hv
    · have : v = v0 := Subtype.ext hv
      rw [this, h1]; rfl
    · have : v = v1 := Subtype.ext hv
      rw [this, ← hf_eq, h1]; rfl

example : 0 < coboundaryExpansion X1 (by omega : 0 < 1) := X1_expansion_pos

example : ∀ μ : ℝ, IsCosystolicExpander X1 (coboundaryExpansion X1 (by omega : 0 < 1)) μ := by
  intro μ
  have hexp : IsCoboundaryExpander X1 (coboundaryExpansion X1 (by omega : 0 < 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  exact hexp.isCosystolicExpander X1_expansion_pos μ

example : ∀ μ : ℝ,
    IsCosystolicExpanderAt X1 (by omega : 0 < 1)
      (coboundaryExpansion X1 (by omega : 0 < 1)) μ := by
  intro μ
  have hexp : IsCoboundaryExpander X1 (coboundaryExpansion X1 (by omega : 0 < 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  exact hexp.isCosystolicExpander X1_expansion_pos μ 0 (by omega)

example : ∀ f : BinaryCochain K1 1,
    coboundaryExpansion X1 (by omega : 0 < 1) * cocycleDist X1 (by omega : 0 ≤ 1) f ≤
      weightedNorm X1 (by omega : 0 < 1) (coboundary K1 1 f) := by
  intro f
  have hexp : IsCoboundaryExpander X1 (coboundaryExpansion X1 (by omega : 0 < 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  have hAt : IsCosystolicExpanderAt X1 (by omega : 0 < 1)
      (coboundaryExpansion X1 (by omega : 0 < 1)) 1 :=
    hexp.isCosystolicExpander X1_expansion_pos 1 0 (by omega)
  exact (isCosystolicExpanderAt_iff X1 (by omega : 0 < 1)
    (coboundaryExpansion X1 (by omega : 0 < 1)) 1).mp hAt |>.1 f

end CompleteTwoVertices

section DisconnectedCosystolicVsCoboundary

-- Two disjoint edges `{0, 1}` and `{2, 3}` form a `1`-complex with nontrivial `H^0`,
-- so it fails coboundary expansion (`h^0 = 0`) while being a `(ε, μ)`-cosystolic expander.
private def K2 : Finset (Finset ℕ) := {∅, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}}

private theorem K2_simplicial : IsSimplicialComplex K2 := by
  intro σ hσ τ hτ
  have hp : τ ∈ σ.powerset := Finset.mem_powerset.mpr hτ
  simp only [K2, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (∅ : Finset ℕ).powerset = {∅} from by decide, Finset.mem_singleton] at hp
    simp [K2, hp]
  · rw [show ({0} : Finset ℕ).powerset = {∅, {0}} from by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [K2]
  · rw [show ({1} : Finset ℕ).powerset = {∅, {1}} from by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [K2]
  · rw [show ({2} : Finset ℕ).powerset = {∅, {2}} from by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [K2]
  · rw [show ({3} : Finset ℕ).powerset = {∅, {3}} from by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [K2]
  · rw [show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} from by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [K2]
  · rw [show ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} from by decide] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [K2]

private theorem K2_faces_card_1 :
    facesOfCard K2 1 = ({{0}, {1}, {2}, {3}} : Finset (Finset ℕ)) := by
  decide

private theorem K2_faces_card_2 :
    facesOfCard K2 2 = ({{0, 1}, {2, 3}} : Finset (Finset ℕ)) := by
  decide

private theorem K2_covers : ∀ τ ∈ K2, ∃ σ : facesOfCard K2 2, τ ⊆ σ.1 := by
  intro τ hτ
  simp only [K2, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨{0, 1}, by rw [K2_faces_card_2]; simp⟩, by decide⟩
  · exact ⟨⟨{0, 1}, by rw [K2_faces_card_2]; simp⟩, by decide⟩
  · exact ⟨⟨{0, 1}, by rw [K2_faces_card_2]; simp⟩, by decide⟩
  · exact ⟨⟨{2, 3}, by rw [K2_faces_card_2]; simp⟩, by decide⟩
  · exact ⟨⟨{2, 3}, by rw [K2_faces_card_2]; simp⟩, by decide⟩
  · exact ⟨⟨{0, 1}, by rw [K2_faces_card_2]; simp⟩, by decide⟩
  · exact ⟨⟨{2, 3}, by rw [K2_faces_card_2]; simp⟩, by decide⟩

private theorem K2_nonempty : (facesOfCard K2 2).Nonempty := by
  rw [K2_faces_card_2]
  simp

private noncomputable abbrev X2 : PureWeightedComplex K2 1 :=
  PureWeightedComplex.uniform K2_simplicial K2_covers K2_nonempty

private def f01 : BinaryCochain K2 1 :=
  fun v => if v.1 = {0} ∨ v.1 = {1} then 1 else 0

private theorem f01_mem_cocycles : f01 ∈ cocycles K2 0 := by
  change coboundary K2 1 f01 = 0
  ext ⟨σ, hσ⟩
  change ((boundaryMatrix K2 1).transpose.map
    fun a => if a = 0 then (0 : ZMod 2) else 1).mulVecLin f01 ⟨σ, hσ⟩ = 0
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply,
    dotProduct]
  let v0 : facesOfCard K2 1 := ⟨{0}, by rw [K2_faces_card_1]; simp⟩
  let v1 : facesOfCard K2 1 := ⟨{1}, by rw [K2_faces_card_1]; simp⟩
  let v2 : facesOfCard K2 1 := ⟨{2}, by rw [K2_faces_card_1]; simp⟩
  let v3 : facesOfCard K2 1 := ⟨{3}, by rw [K2_faces_card_1]; simp⟩
  have huniv : (Finset.univ : Finset (facesOfCard K2 1)) = {v0, v1, v2, v3} := by
    ext ⟨v, hv⟩
    rw [K2_faces_card_1] at hv
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    simpa using hv
  have h0123 : v0 ∉ ({v1, v2, v3} : Finset _) := by decide
  have h123 : v1 ∉ ({v2, v3} : Finset _) := by decide
  have h23 : v2 ∉ ({v3} : Finset _) := by decide
  rw [huniv, Finset.sum_insert h0123, Finset.sum_insert h123, Finset.sum_insert h23,
    Finset.sum_singleton]
  have hmem : σ = {0, 1} ∨ σ = {2, 3} := by
    rw [K2_faces_card_2] at hσ
    simpa using hσ
  have hf0 : f01 v0 = 1 := by simp [f01, v0]
  have hf1 : f01 v1 = 1 := by simp [f01, v1]
  have hf2 : f01 v2 = 0 := by simp [f01, v2]
  have hf3 : f01 v3 = 0 := by simp [f01, v3]
  rw [hf0, hf1, hf2, hf3]
  have he01 : ({0, 1} : Finset ℕ).erase 0 = {1} ∧ ({0, 1} : Finset ℕ).erase 1 = {0} := by
    decide
  have he23 : ({2, 3} : Finset ℕ).erase 2 = {3} ∧ ({2, 3} : Finset ℕ).erase 3 = {2} := by
    decide
  rcases hmem with rfl | rfl
  · have hm0 : boundaryMatrix K2 1 v0 ⟨{0, 1}, hσ⟩ ≠ 0 := by
      unfold boundaryMatrix; dsimp [v0]
      rw [Finset.sum_pair (by decide), he01.1, he01.2]
      simp [show ({1} : Finset ℕ) ≠ {0} from by decide]
    have hm1 : boundaryMatrix K2 1 v1 ⟨{0, 1}, hσ⟩ ≠ 0 := by
      unfold boundaryMatrix; dsimp [v1]
      rw [Finset.sum_pair (by decide), he01.1, he01.2]
      simp only [↓reduceIte, show ({0} : Finset ℕ) ≠ {1} from by decide, add_zero]
      exact pow_ne_zero _ (by norm_num)
    simp [hm0, hm1]; rfl
  · have hm0 : boundaryMatrix K2 1 v0 ⟨{2, 3}, hσ⟩ = 0 := by
      unfold boundaryMatrix; dsimp [v0]
      rw [Finset.sum_pair (by decide), he23.1, he23.2]
      simp [show ({3} : Finset ℕ) ≠ {0} from by decide,
        show ({2} : Finset ℕ) ≠ {0} from by decide]
    have hm1 : boundaryMatrix K2 1 v1 ⟨{2, 3}, hσ⟩ = 0 := by
      unfold boundaryMatrix; dsimp [v1]
      rw [Finset.sum_pair (by decide), he23.1, he23.2]
      simp [show ({3} : Finset ℕ) ≠ {1} from by decide,
        show ({2} : Finset ℕ) ≠ {1} from by decide]
    simp [hm0, hm1]

private theorem f01_not_mem_coboundaries : f01 ∉ coboundaries K2 0 := by
  intro h
  rw [← SetLike.mem_coe, coboundaries_zero_eq K2 K2_simplicial] at h
  have hv0 : ({0} : Finset ℕ) ∈ facesOfCard K2 1 := by decide
  have hv2 : ({2} : Finset ℕ) ∈ facesOfCard K2 1 := by decide
  rcases h with h0 | h1
  · have := congrFun h0 ⟨{0}, hv0⟩
    simp [f01] at this
  · have := congrFun h1 ⟨{2}, hv2⟩
    simp [f01] at this

example : coboundaryExpansion X2 (by omega : 0 < 1) = 0 := by
  apply le_antisymm _ (coboundaryExpansion_nonneg X2 (by omega : 0 < 1))
  by_contra hlt
  push Not at hlt
  have hsub := (coboundaryExpansion_pos_iff_subsingleton_reducedCohomology X2 (by omega)).mp hlt
  have hcomap : (coboundaries K2 0).comap (cocycles K2 0).subtype = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp hsub
  have hzmem : (⟨f01, f01_mem_cocycles⟩ : cocycles K2 0) ∈
      (coboundaries K2 0).comap (cocycles K2 0).subtype := by
    rw [hcomap]
    trivial
  exact f01_not_mem_coboundaries (by simpa using hzmem)

example : ∃ ε μ : ℝ, 0 < ε ∧ 0 < μ ∧
    IsCosystolicExpander X2 ε μ ∧ ¬ IsCoboundaryExpander X2 ε := by
  let ε := cocycleExpansion X2 (by omega : 0 < 1)
  have hε : 0 < ε := cocycleExpansion_pos X2 (by omega : 0 < 1)
  let S := {z : BinaryCochain K2 1 // z ∈ cocycles K2 0 ∧ z ∉ coboundaries K2 0}
  have hSne : Nonempty S := ⟨⟨f01, f01_mem_cocycles, f01_not_mem_coboundaries⟩⟩
  have hSfin : Finite S := Subtype.finite
  let μ : ℝ := ⨅ z : S, weightedNorm X2 (by omega : 0 ≤ 1) z.1
  obtain ⟨⟨z₀, _, hz₀b⟩, hmin⟩ := @exists_eq_ciInf_of_finite S ℝ _ _ _
    (fun z : S => weightedNorm X2 (by omega : 0 ≤ 1) z.1)
  have hμ : 0 < μ := by
    change 0 < ⨅ z : S, weightedNorm X2 (by omega : 0 ≤ 1) z.1
    rw [← hmin]
    apply lt_of_le_of_ne (weightedNorm_nonneg X2 (by omega : 0 ≤ 1) z₀)
    intro heq
    exact hz₀b ((weightedNorm_eq_zero_iff X2 (by omega : 0 ≤ 1) z₀).mp heq.symm ▸
      Submodule.zero_mem _)
  refine ⟨ε, μ, hε, hμ, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨le_rfl, ?_⟩
    rw [le_cosystole_iff]
    intro z hzc hzb
    exact @ciInf_le ℝ S _ (fun z' : S => weightedNorm X2 (by omega : 0 ≤ 1) z'.1)
      ⟨0, Set.forall_mem_range.mpr fun _ => weightedNorm_nonneg X2 (by omega : 0 ≤ 1) _⟩
      ⟨z, hzc, hzb⟩
  · intro hcob
    have hpos := lt_of_lt_of_le hε (hcob 0 (by omega))
    have hsub := (coboundaryExpansion_pos_iff_subsingleton_reducedCohomology X2 (by omega)).mp hpos
    have hcomap : (coboundaries K2 0).comap (cocycles K2 0).subtype = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp hsub
    have hzmem : (⟨f01, f01_mem_cocycles⟩ : cocycles K2 0) ∈
        (coboundaries K2 0).comap (cocycles K2 0).subtype := by
      rw [hcomap]
      trivial
    exact f01_not_mem_coboundaries (by simpa using hzmem)

end DisconnectedCosystolicVsCoboundary

section TopologicalOverlapTrivialEdgeCase

-- For `d = 0`, `EuclideanSpace ℝ (Fin 0)` has a unique point, so `HasTopologicalOverlap`
-- holds with `c = 1` unconditionally (`d ≥ 1` is needed in Gromov's theorem).
example : HasTopologicalOverlap (completeComplex 1 0 (by omega)) 1 := by
  classical
  intro f
  refine ⟨0, ?_⟩
  have hsum : ∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
      (if (0 : EuclideanSpace ℝ (Fin 0)) ∈ f '' closedSimplex (completeComplexFaces 1 0) σ.1
        then ((completeComplex 1 0 (by omega)).topLaw σ).toReal else 0) =
      ∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
        ((completeComplex 1 0 (by omega)).topLaw σ).toReal := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmem : (0 : EuclideanSpace ℝ (Fin 0)) ∈
        f '' closedSimplex (completeComplexFaces 1 0) σ.1 := by
      have hσ_mem : σ.1 ∈ completeComplexFaces 1 0 := (Finset.mem_filter.mp σ.2).1
      have hσ_card : σ.1.card = 1 := (Finset.mem_filter.mp σ.2).2
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hσ_card
      have hvσ : v ∈ σ.1 := hv ▸ Finset.mem_singleton_self v
      have hvU : v ∈ (completeComplexFaces 1 0).biUnion id :=
        Finset.mem_biUnion.mpr ⟨σ.1, hσ_mem, hvσ⟩
      refine ⟨vertexPoint (completeComplexFaces 1 0) v hvU,
        vertexPoint_mem_closedSimplex hvU hvσ, ?_⟩
      exact Subsingleton.elim _ _
    simp [hmem]
  rw [hsum]
  have hpmf := (completeComplex 1 0 (by omega)).topLaw.tsum_coe
  have htot : (∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
      ((completeComplex 1 0 (by omega)).topLaw σ).toReal) = 1 := by
    have htsum : ∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
        (completeComplex 1 0 (by omega)).topLaw σ = 1 := by
      simpa using hpmf
    have htoReal : (∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
        ((completeComplex 1 0 (by omega)).topLaw σ).toReal) =
        (∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
          (completeComplex 1 0 (by omega)).topLaw σ).toReal :=
      (ENNReal.toReal_sum fun σ _ =>
        (completeComplex 1 0 (by omega)).topLaw.apply_ne_top σ).symm
    rw [htoReal, htsum, ENNReal.toReal_one]
  linarith

-- Verify `vertexPoint` separation across distinct simplices of `K2` and topological instances.
example : vertexPoint K2 0 (by decide) ∈ closedSimplex K2 {0, 1} ∧
    vertexPoint K2 0 (by decide) ∉ closedSimplex K2 {2, 3} := by
  refine ⟨vertexPoint_mem_closedSimplex (by decide) (by simp), ?_⟩
  intro hmem
  have hne : (vertexPoint K2 0 (by decide)).1 ⟨0, by decide⟩ ≠ 0 := by
    dsimp [vertexPoint]
    norm_num
  exact absurd (hmem ⟨0, by decide⟩ hne) (by decide)

example : CompactSpace (simplicialRealization K2) ∧ T2Space (simplicialRealization K2) :=
  ⟨inferInstance, inferInstance⟩

-- Check uniform overlap equivalence and the `d = 0`, `c = 1` uniform specialization.
example : HasUniformTopologicalOverlap (completeComplexFaces 1 0) 0 1 :=
  (hasTopologicalOverlap_uniform_iff
    (completeComplexFaces_isSimplicialComplex 1 0)
    (completeComplexFaces_covers 1 0 (by omega))
    (completeComplexFaces_nonempty 1 0 (by omega)) 1).mp (by
      simpa [completeComplex] using
        (show HasTopologicalOverlap (completeComplex 1 0 (by omega)) 1 from by
          classical
          intro f
          refine ⟨0, ?_⟩
          have hmem : ∀ σ : facesOfCard (completeComplexFaces 1 0) 1,
              (0 : EuclideanSpace ℝ (Fin 0)) ∈
                f '' closedSimplex (completeComplexFaces 1 0) σ.1 := by
            intro σ
            have hσ_mem : σ.1 ∈ completeComplexFaces 1 0 := (Finset.mem_filter.mp σ.2).1
            have hσ_card : σ.1.card = 1 := (Finset.mem_filter.mp σ.2).2
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hσ_card
            have hvσ : v ∈ σ.1 := hv ▸ Finset.mem_singleton_self v
            have hvU : v ∈ (completeComplexFaces 1 0).biUnion id :=
              Finset.mem_biUnion.mpr ⟨σ.1, hσ_mem, hvσ⟩
            exact ⟨vertexPoint (completeComplexFaces 1 0) v hvU,
              vertexPoint_mem_closedSimplex hvU hvσ, Subsingleton.elim _ _⟩
          have htot : (∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
              ((completeComplex 1 0 (by omega)).topLaw σ).toReal) = 1 := by
            have htsum : ∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
                (completeComplex 1 0 (by omega)).topLaw σ = 1 := by
              simpa using (completeComplex 1 0 (by omega)).topLaw.tsum_coe
            have htoReal : (∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
                ((completeComplex 1 0 (by omega)).topLaw σ).toReal) =
                (∑ σ : facesOfCard (completeComplexFaces 1 0) 1,
                  (completeComplex 1 0 (by omega)).topLaw σ).toReal :=
              (ENNReal.toReal_sum fun σ _ =>
                (completeComplex 1 0 (by omega)).topLaw.apply_ne_top σ).symm
            rw [htoReal, htsum, ENNReal.toReal_one]
          simp_rw [hmem, ite_true]
          exact htot.ge))

end TopologicalOverlapTrivialEdgeCase

end CoboundaryExpansionTest
