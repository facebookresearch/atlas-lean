/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure.ConstantSheaves
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Pulling back a common stratification

Use the scheme fibre products with the original immersions. Their
projections are quasi-compact immersions and their images are exactly
the inverse images of the old strata, even over the empty scheme.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralArcCoverModels GeneralEtalePullbackCoherence
open GeneralEtaleCoefficientModels hiding pullback

namespace MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure

variable {X Y : QcqsScheme}

private noncomputable def strata (f : X.scheme ⟶ Y.scheme) (P : Stratification Y) :
    Stratification X where
  count := P.count
  stratum i := by
    have := P.immersion i
    have := P.quasiCompact i
    exact @QcqsScheme.mk (pullback (C := Scheme.{0}) f (P.inclusion i))
      (QuasiCompact.compactSpace_of_compactSpace (pullback.fst f (P.inclusion i)))
      (quasiSeparatedSpace_of_quasiSeparated (pullback.fst f (P.inclusion i)))
  inclusion i := pullback.fst f (P.inclusion i)
  immersion i := by
    have := P.immersion i
    exact inferInstanceAs (IsImmersion (pullback.fst f (P.inclusion i)))
  quasiCompact i := by
    have := P.quasiCompact i
    exact inferInstanceAs (QuasiCompact (pullback.fst f (P.inclusion i)))
  disjoint := by
    intro i j hij
    erw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    exact Set.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (P.disjoint hij) hi hj
  cover := by
    change (⋃ i, Set.range (pullback.fst f (P.inclusion i))) = Set.univ
    simp only [Scheme.Pullback.range_fst, ← Set.preimage_iUnion, P.cover, Set.preimage_univ]

variable (Λ : Type) [Ring Λ]
  [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)

local notation "pb" => GeneralEtaleCoefficientModels.pullback

/-- For any morphism of qcqs schemes, a complex whose cohomology is
degreewise isomorphic to that of the termwise inverse image of a bounded
constructible complex is bounded constructible. -/
public lemma bounded_inverse_image (f : X.scheme ⟶ Y.scheme)
    (K : CoefficientComplexes Λ Y.scheme) (L : CoefficientComplexes Λ X.scheme)
    (h : IsBoundedConstructible Λ S Y K)
    (e : ∀ n : ℤ, Nonempty (((complexPullback Λ (S f)).obj K).homology n ≅ L.homology n)) :
    IsBoundedConstructible Λ S X L := by
  have : PreservesFiniteLimits (pb Λ (S f)) := (S f).leftExact
  have : (pb Λ (S f)).IsLeftAdjoint := (adjunction Λ S f).isLeftAdjoint
  have hc (n : ℤ) : Nonempty (L.homology n ≅ (pb Λ (S f)).obj (K.homology n)) := by
    obtain ⟨a⟩ := e n
    exact ⟨a.symm ≪≫ (K.sc n).mapHomologyIso (pb Λ (S f))⟩
  obtain ⟨⟨a, b, hab⟩, P, hP⟩ := h
  refine ⟨⟨a, b, fun n hn ↦ ?_⟩, strata f P, fun i n ↦ ?_⟩
  · obtain ⟨u⟩ := hc n
    exact ((pb Λ (S f)).map_isZero (hab n hn)).of_iso u
  · obtain ⟨u⟩ := hc n
    let p := pullback.fst f (P.inclusion i)
    let q := pullback.snd f (P.inclusion i)
    exact finite_inverse_image Λ S q _ (hP i n) _ ((pb Λ (S p)).mapIso u ≪≫
      squareIso Λ S p f q (P.inclusion i) pullback.condition _)

end MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure
