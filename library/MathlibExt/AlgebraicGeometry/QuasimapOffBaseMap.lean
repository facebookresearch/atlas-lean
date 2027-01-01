/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.QuasimapRegularizationModels
import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry.Restriction
import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry.Descent
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The quotient map of a quasimap away from its base locus

Given a quasimap family `F`, its associated bundle `B`, an associated unstable subscheme `U`,
and a stable GIT target `Q`, `nativeOffBaseMap` gives a morphism from the complement of the
base locus to `Q.target`. Here `Q.stable_complement` identifies the stable open in `W` with
the complement of the unstable support. The restricted family torsor is equivariantly
isomorphic to the pullback of the stable torsor, compatibly with the maps to `W`.

## References

* [I. Ciocan-Fontanine, B. Kim and D. Maulik, *Stable quasimaps to GIT quotients*
  (§7.1, before Lemma 7.1.2)][CFKMStableQuasimapsV2].
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.QuasimapNativeSourcesWanted

open MathlibExt.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory CategoryTheory.MonObj
open _root_.AlgebraicGeometry GroupTorsorGeometry QuasimapAssociatedFamilies
open QuasimapBasepointDefects QuasimapInvariantAlgebras QuasimapRegularizationModels

private theorem base_of_unstable {S : Scheme} {G W V : Over S} [GrpObj G] [ModObj G W]
    [IsAffine W.left] {L : CharacterPolarization G W} {P : QuotientObject G W V}
    {B : AssociatedBundle G W P} (U : AssociatedUnstable L P B) (x : P.torsor.total.left)
    (hx : P.map.left x ∈ Set.range (unstableInclusion L)) :
    P.torsor.projection.left x ∈ Set.range (basepointInclusion L U) := by
  let j := graph G W P
  let s := snd P.torsor.total W
  have js : j ≫ s = P.map := lift_snd ..
  have hs : j.left x ∈ Set.range (pullback.snd (unstableInclusion L) s.left) := by
    rw [Scheme.Pullback.range_snd]
    change s.left (j.left x) ∈ Set.range (unstableInclusion L)
    rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, js]
  obtain ⟨v, hv⟩ := hs
  obtain ⟨u, rfl⟩ := U.quotientPullback.hom.surjective v
  have hq : j.left x ∈ Set.range (pullback.snd U.inclusion B.quotient.left) :=
    ⟨u, by rw [← U.normalized]; exact hv⟩
  rw [Scheme.Pullback.range_snd] at hq
  change P.torsor.projection.left x ∈ Set.range (pullback.snd U.inclusion B.sectionMap.left)
  rw [Scheme.Pullback.range_snd]
  change B.sectionMap.left (P.torsor.projection.left x) ∈ Set.range U.inclusion
  simpa only [← Scheme.Hom.comp_apply, ← Over.comp_left, B.section_normalized] using! hq

variable {G W : Over (Spec (.of ℂ))} [GrpObj G] [ModObj G W]
    [IsAffine G.left] [IsAffine W.left]
    {L : CharacterPolarization G W} [InvariantAlgebraModel G W L]
    {n g : ℕ}

omit [IsAffine G.left] in
private theorem stable_factor {T : Over (Spec (.of ℂ))} (F : Family G W n g T)
    (B : AssociatedFamily F) (U : AssociatedUnstable L F.quotient B) (Q : StableGITTarget G W L)
    (R : Reindex G F.quotient.torsor (nonbaseCurveMap F B U)) :
    ∃ e : R.torsor.total ⟶ Q.torsor.total, e ≫ Q.point.map = R.original G ≫ F.quotient.map := by
  let m := R.original G ≫ F.quotient.map
  have hr : Set.range m.left ⊆ Set.range Q.stable.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    apply (Q.stable_complement _).2
    intro hx
    have bad := base_of_unstable U ((R.original G).left x) hx
    have h := congrArg (fun t ↦ t.left x) (R.square G)
    change F.quotient.torsor.projection.left ((R.original G).left x) =
      ((R.torsor.projection.left x).val : F.curve.X) at h
    exact (R.torsor.projection.left x).property (h ▸ bad)
  let j : Over.mk (Q.stable.ι ≫ W.hom) ⟶ W := Over.homMk Q.stable.ι rfl
  let s : R.torsor.total ⟶ Over.mk (Q.stable.ι ≫ W.hom) :=
    Over.homMk (IsOpenImmersion.lift Q.stable.ι m.left hr) (by
      change _ ≫ Q.stable.ι ≫ W.hom = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  have sj : s ≫ j = m := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  refine ⟨s ≫ Q.total.inv, ?_⟩
  change (s ≫ Q.total.inv) ≫ Q.total.hom ≫ j = m
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using sj

private theorem quotient_pullback {S : Scheme} {G W X Y : Over S} [GrpObj G] [ModObj G W]
    (P : QuotientObject G W X) (Q : QuotientObject G W Y) [Mono Q.map]
    (e : P.torsor.total ⟶ Q.torsor.total) (he : e ≫ Q.map = P.map) :
    ∃ (d : X ⟶ Y) (R : Reindex G Q.torsor d),
      Nonempty (QuotientIso G W P (reindexObject G W Q d R)) := by
  have eqv : γ[G,P.torsor.total] ≫ e = (G ◁ e) ≫ γ[G,Q.torsor.total] := by
    apply (cancel_mono Q.map).1
    simp only [Category.assoc, he, P.equivariant, Q.equivariant, ← whiskerLeft_comp_assoc]
  have equiv : IsModHom G e := ⟨eqv⟩
  have hinv : γ[G,P.torsor.total] ≫ e ≫ Q.torsor.projection =
      snd G P.torsor.total ≫ e ≫ Q.torsor.projection := by
    rw [← Category.assoc, eqv, Category.assoc, Q.torsor.invariant, whiskerLeft_snd_assoc]
  obtain ⟨d, hd, _⟩ := P.torsor.existsUnique_desc (e ≫ Q.torsor.projection) hinv
  have sq := P.torsor.isPullback_of_equivariant Q.torsor e d hd.symm
  let R : Reindex G Q.torsor d := {
    torsor := P.torsor
    comparison := sq.isoPullback
    projection := sq.isoPullback_hom_snd
    action := by rw [sq.isoPullback_hom_fst]; exact eqv }
  refine ⟨d, R, ⟨{ iso := Iso.refl _, over := Category.id_comp _, equivariant := ?_,
                    target := ?_ }⟩⟩
  · change γ[G,P.torsor.total] ≫ 𝟙 _ = G ◁ 𝟙 _ ≫ γ[G,P.torsor.total]
    simp
  · change 𝟙 _ ≫ (sq.isoPullback.hom ≫ pullback.fst _ _) ≫ Q.map = P.map
    rwa [Category.id_comp, sq.isoPullback_hom_fst]

/-- Off its base locus a quasimap lands in the stable locus, so its torsor and
equivariant map descend to an actual map to the stable quotient
(Ciocan-Fontanine–Kim–Maulik, before Lemma 7.1.2). -/
def nativeOffBaseMap {T : Over (Spec (.of ℂ))} (F : Family G W n g T)
    (B : AssociatedFamily F) (U : AssociatedUnstable L F.quotient B)
    (Q : StableGITTarget G W L) : OffBaseMap F B U Q := Classical.choice <| by
  have incl : Mono (nonbaseCurveMap F B U) :=
    (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (nonbaseOpen F B U).ι))
  let R := F.quotient.torsor.reindexOfMono (nonbaseCurveMap F B U)
  obtain ⟨e, he⟩ := stable_factor F B U Q R
  have hm : Mono Q.point.map := by unfold StableGITTarget.point; dsimp; infer_instance
  obtain ⟨d, R', ⟨c⟩⟩ := quotient_pullback (reindexObject G W F.quotient _ R) Q.point e he
  exact ⟨⟨d, R, R', c⟩⟩

end WantedExt.AlgebraicGeometry.QuasimapNativeSourcesWanted
