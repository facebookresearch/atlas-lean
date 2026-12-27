/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ClosedSupport
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.ZMod.Basic

/-! # A nonzero connecting map for two closed half-lines -/

open CategoryTheory Limits Set Topology AlgebraicTopology ClosedSupport

noncomputable section

private abbrev X := TopCat.of ℝ
private abbrev A : Set X := Iic 0
private abbrev B : Set X := Ici 0
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev P (K : Set X) := TopPair.ofSubset (X := X) Kᶜ

-- Each closed half-line has contractible nonempty complement, so its supported homology
-- vanishes in degrees zero and one.
private lemma vanish (K : Set X) (hs : Convex ℝ (Kᶜ : Set ℝ)) (hn : Kᶜ.Nonempty) :
    Subsingleton (group G 0 K) ∧ Subsingleton (group G 1 K) := by
  have : ContractibleSpace (P K).fst := inferInstanceAs (ContractibleSpace ℝ)
  have : ContractibleSpace (P K).snd := hs.contractibleSpace hn
  have h := isZero_relativeSingularHomologyZero_of_pathConnectedSpace _ G (P K) hn.to_subtype
  have h' := isZero_reducedSingularHomology_of_contractible AddCommGrpCat G 0 (P K).snd
  exact ⟨AddCommGrpCat.subsingleton_of_isZero (h.of_iso
    ((relativeSingularHomologyNatToIntIso _ G 0).app (P K))),
    AddCommGrpCat.subsingleton_of_isZero (h'.of_iso
      (((relativeSingularHomologyNatToIntIso _ G 1).app (P K)) ≪≫
        relativeSingularHomologyReducedIsoOfContractibleAmbient _ G (P K) 0))⟩

private def totalCoordinate : group G 0 (A ∪ B) ≅ G := by
  have : IsEmpty (P (A ∪ B)).snd := ⟨fun z => z.property (le_total z.val 0)⟩
  exact ((relativeSingularHomologyNatToIntIso _ G 0).app _) ≪≫
    (singularHomologyEmptyPairObjIso _ G _ 0).symm ≪≫
    singularHomologyZeroIso_of_contractible _ G ℝ

-- The overlap is {0}, the union is the whole line. The actual boundary carries a unique
-- nonzero class to the ordinary H₀ generator with coefficient one modulo four.
example :
    let δ := boundary A B G isClosed_Iic isClosed_Ici 1
    Function.Bijective δ ∧ ∃! z, z ≠ 0 ∧ totalCoordinate.hom (δ z) = 1 := by
  intro δ
  obtain ⟨ha₀, ha₁⟩ := vanish A (by change Convex ℝ (Iic (0 : ℝ))ᶜ; simpa using convex_Ioi 0)
    ⟨1, by norm_num [A]⟩
  obtain ⟨hb₀, hb₁⟩ := vanish B (by change Convex ℝ (Ici (0 : ℝ))ᶜ; simpa using convex_Iio 0)
    ⟨-1, by norm_num [B]⟩
  obtain ⟨_, before, after⟩ := exact_sequence A B G isClosed_Iic isClosed_Ici 1
  have bij : Function.Bijective δ := by
    constructor
    · apply (injective_iff_map_eq_zero δ.hom).mpr
      intro z hz
      obtain ⟨p, hp⟩ := (before z).mp hz
      rw [Subsingleton.elim p 0, map_zero] at hp
      exact hp.symm
    · intro y
      have : Subsingleton (group G (1 - 1) A × group G (1 - 1) B) := by
        rw [sub_self]; infer_instance
      exact (after y).mp (Subsingleton.elim _ _)
  refine ⟨bij, ?_⟩
  let f := δ ≫ totalCoordinate.hom
  have bf : Function.Bijective f :=
    (ConcreteCategory.bijective_of_isIso totalCoordinate.hom).comp bij
  obtain ⟨z, hz⟩ := bf.surjective 1
  refine ⟨z, ⟨fun he => ?_, hz⟩, fun t ht => bf.injective (ht.2.trans hz.symm)⟩
  subst z
  rw [map_zero] at hz
  exact (by decide : (0 : G) ≠ 1) hz

private abbrev K := A ∪ B

private lemma inject_full_overlap : Function.Injective
    (restrict G 0 (inter_subset_left (s := K) (t := K))) := by
  have inj {L : Set X} (h : L ⊆ K) (he : L = K) :
      Function.Injective (restrict G 0 h) := by
    subst L
    let F := relativeSingularHomologyIntFunctor AddCommGrpCat G 0
    change Function.Injective (F.map (𝟙 (P K)))
    rw [F.map_id]; exact Function.injective_id
  exact inj _ (inter_self K)

-- Test the sign on a nontrivial overlap: (1,1) glues, but (1,−1) does not modulo four.
example :
    let a := totalCoordinate.inv 1
    let b := totalCoordinate.inv (-1)
    (∃! c, toPieces K K G 0 c = (a, a)) ∧ ¬ ∃ c, toPieces K K G 0 c = (a, b) := by
  intro a b
  have hK : IsClosed K := isClosed_Iic.union isClosed_Ici
  have : Subsingleton (group G (0 + 1) (K ∩ K)) := by
    rw [inter_self]
    have : IsEmpty (P K).snd := ⟨fun z => z.property (le_total z.val 0)⟩
    have iso := ((relativeSingularHomologyNatToIntIso _ G 1).app (P K)) ≪≫
      (singularHomologyEmptyPairObjIso _ G (P K) 1).symm
    exact AddCommGrpCat.subsingleton_of_isZero
      ((isZero_singularHomology_of_contractible _ G 1 one_ne_zero ℝ).of_iso iso)
  refine ⟨(existsUnique_glue_iff K K G hK hK 0 a a).2 rfl, ?_⟩
  rintro ⟨c, hc⟩
  have eq := ((exact_sequence K K G hK hK 0).1 (a, b)).mpr ⟨c, hc⟩
  change restrict G 0 inter_subset_left a - restrict G 0 inter_subset_right b = 0 at eq
  have bad := inject_full_overlap (sub_eq_zero.mp eq)
  have := (ConcreteCategory.bijective_of_isIso totalCoordinate.inv).injective bad
  exact (by decide : (1 : G) ≠ -1) this
