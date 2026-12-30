/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The kernel-pair comparison argument is adapted from the proof of
`effective_of_isPullback_of_flat_surjective` in `MathlibExt/AlgebraicGeometry/DescentAction.lean`.
That file adapts work of Anthropic, PBC, copyright 2026, licensed under Apache 2.0
(https://www.apache.org/licenses/LICENSE-2.0); adaptations copyright Meta Platforms, Inc.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperDescent
public import MathlibExt.AlgebraicGeometry.FiniteLocallyFreeQuotient

/-!
# Recognizing a cartesian square from two kernel-pair comparisons

For a faithfully flat quasi-compact cover `q : D ⟶ Y`, the two kernel-pair comparisons
in `cartesianOfKernelPair` identify `D` with the pullback of `Y` and `V` over `B`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
universe u

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

variable {R D V B Y : Scheme.{u}}

/-- A cartesian comparison is detected on the cover by its kernel pair. -/
theorem cartesianOfKernelPair {s t : R ⟶ D} {q : D ⟶ Y} {v : D ⟶ V} {p : V ⟶ B}
    {b : Y ⟶ B} (h : q ≫ b = v ≫ p) (K : IsPullback s t q q)
    (E : IsPullback s (t ≫ v) (v ≫ p) p) [Flat q] [Surjective q] [QuasiCompact q] :
    IsPullback q v b p := by
  let i := pullback.lift q v h
  let m := t ≫ i
  have hm : m ≫ pullback.fst b p = s ≫ q := by simp [m, i, K.w]
  have hv : m ≫ pullback.snd b p = t ≫ v := by simp [m, i]
  have big : IsPullback s (m ≫ pullback.snd b p) (q ≫ b) p := by rwa [hv, h]
  have sq := big.of_bot hm.symm (IsPullback.of_hasPullback b p)
  have hmCov : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) m :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance,
      MorphismProperty.of_isPullback (P := @Flat) sq inferInstance⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance⟩
  have test : ∀ {T : Scheme.{u}} (a : T ⟶ R) (d : T ⟶ D), a ≫ m = d ≫ i → a ≫ t = d := by
    intro T a d e
    have eq₁ : (a ≫ s) ≫ q = d ≫ q := by
      simpa only [Category.assoc, hm, i, pullback.lift_fst] using
        congrArg (· ≫ pullback.fst b p) e
    have eq₂ : a ≫ t ≫ v = d ≫ v := by
      simpa only [Category.assoc, hv, i, pullback.lift_snd] using
        congrArg (· ≫ pullback.snd b p) e
    let l := K.lift (a ≫ s) d eq₁
    have h₁ : l ≫ s = a ≫ s := K.lift_fst _ _ _
    have h₂ : l ≫ t = d := K.lift_snd _ _ _
    have el : l = a := E.hom_ext h₁ (by rw [← Category.assoc, h₂, eq₂])
    exact el ▸ h₂
  have sq' : IsPullback (𝟙 R) t m i := by
    apply IsPullback.mk' (by simp [m])
    · intro T a d e₁ _
      simpa using e₁
    · intro T a d e
      exact ⟨a, Category.comp_id _, test a d e⟩
  have hiso : (MorphismProperty.isomorphisms Scheme.{u}) i :=
    MorphismProperty.of_isPullback_of_descendsAlong sq' hmCov (by exact IsIso.id _)
  exact IsPullback.of_iso_pullback ⟨h⟩ (asIso i) (pullback.lift_fst ..) (pullback.lift_snd ..)

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
