/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StronglyEndotacticPersistence

/-!
# Permanence checks for strongly endotactic and single-linkage weakly reversible networks
-/

open MathlibExt.Biology.Dynamics
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted

/-- A 1-species non-weakly-reversible network with real exponents:
`0 → X`, `(3/2) X → (1/2) X`, and `(1/2) X → X`. -/
private noncomputable def realExpNet : RealExponentNetwork Unit (Fin 3) where
  src
    | 0 => fun _ => 0
    | 1 => fun _ => 3 / 2
    | 2 => fun _ => 1 / 2
  prod
    | 0 => fun _ => 1
    | 1 => fun _ => 1 / 2
    | 2 => fun _ => 1

private theorem realExpNet_stronglyEndotactic : IsStronglyEndotactic realExpNet := by
  have hrv : ∀ w : Unit → ℝ,
      w ⬝ᵥ realExpNet.reactionVector 0 = w () ∧
      w ⬝ᵥ realExpNet.reactionVector 1 = -w () ∧
      w ⬝ᵥ realExpNet.reactionVector 2 = (1 / 2) * w () := by
    intro w
    simp only [RealExponentNetwork.reactionVector, realExpNet, dotProduct,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
    refine ⟨by ring, by ring, by ring⟩
  have hsrc : ∀ w : Unit → ℝ,
      w ⬝ᵥ realExpNet.src 0 = 0 ∧
      w ⬝ᵥ realExpNet.src 1 = (3 / 2) * w () ∧
      w ⬝ᵥ realExpNet.src 2 = (1 / 2) * w () := by
    intro w
    simp only [realExpNet, dotProduct, Finset.univ_unique, Finset.sum_singleton]
    refine ⟨by ring, by ring, by ring⟩
  refine ⟨?_, ?_⟩
  · intro w r hess hsupp
    obtain ⟨hrv0, hrv1, hrv2⟩ := hrv w
    obtain ⟨hs0, hs1, hs2⟩ := hsrc w
    have hw : w () ≠ 0 := by
      intro h0
      apply hess
      fin_cases r <;> simp [hrv0, hrv1, hrv2, h0]
    have hess0 : IsEssential realExpNet w 0 := by
      simpa [IsEssential, hrv0] using hw
    have hess1 : IsEssential realExpNet w 1 := by
      simpa [IsEssential, hrv1] using hw
    have hle0 := hsupp 0 hess0
    have hle1 := hsupp 1 hess1
    fin_cases r <;> dsimp at hle0 hle1 ⊢
    · rw [hrv0]
      rw [hs0, hs1] at hle1
      rcases lt_or_gt_of_ne hw with h | h <;> linarith
    · rw [hrv1]
      rw [hs0, hs1] at hle0
      rcases lt_or_gt_of_ne hw with h | h <;> linarith
    · rw [hs0, hs2] at hle0
      rw [hs1, hs2] at hle1
      exfalso
      apply hw
      linarith
  · intro w ⟨r₀, hr₀⟩
    obtain ⟨hrv0, hrv1, hrv2⟩ := hrv w
    obtain ⟨hs0, hs1, hs2⟩ := hsrc w
    have hw : w () ≠ 0 := by
      intro h0
      apply hr₀
      fin_cases r₀ <;> simp [hrv0, hrv1, hrv2, h0]
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · refine ⟨0, by linarith, fun r' => ?_⟩
      fin_cases r' <;> dsimp <;> linarith
    · refine ⟨1, by linarith, fun r' => ?_⟩
      fin_cases r' <;> dsimp <;> linarith

/-- Permanence of the 1-species real-exponent strongly endotactic network via Theorem 1.1. -/
example : IsPermanent realExpNet :=
  isPermanent_of_isStronglyEndotactic realExpNet realExpNet_stronglyEndotactic

/-- A 2-species directed 3-cycle `(0, 0) → (1, 0) → (0, 1) → (0, 0)`: weakly reversible with
one linkage class. -/
private def cycle2D : RealExponentNetwork (Fin 2) (Fin 3) where
  src
    | 0 => ![0, 0]
    | 1 => ![1, 0]
    | 2 => ![0, 1]
  prod
    | 0 => ![1, 0]
    | 1 => ![0, 1]
    | 2 => ![0, 0]

private theorem cycle2D_reacts_01 : cycle2D.Reacts ![0, 0] ![1, 0] := ⟨0, rfl, rfl⟩
private theorem cycle2D_reacts_12 : cycle2D.Reacts ![1, 0] ![0, 1] := ⟨1, rfl, rfl⟩
private theorem cycle2D_reacts_20 : cycle2D.Reacts ![0, 1] ![0, 0] := ⟨2, rfl, rfl⟩

private theorem cycle2D_weaklyReversible : cycle2D.IsWeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single cycle2D_reacts_12)
      (Relation.ReflTransGen.single cycle2D_reacts_20)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single cycle2D_reacts_20)
      (Relation.ReflTransGen.single cycle2D_reacts_01)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single cycle2D_reacts_01)
      (Relation.ReflTransGen.single cycle2D_reacts_12)

private theorem cycle2D_oneLinkageClass : HasOneLinkageClass cycle2D := by
  have hmem : ∀ y ∈ cycle2D.complexes,
      y = ![0, 0] ∨ y = ![1, 0] ∨ y = ![0, 1] := by
    rintro y (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> fin_cases r <;> simp [cycle2D]
  have hto0 : ∀ y ∈ cycle2D.complexes, Relation.EqvGen cycle2D.Reacts y ![0, 0] := by
    intro y hy
    rcases hmem y hy with rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ cycle2D_reacts_01)
    · exact Relation.EqvGen.rel _ _ cycle2D_reacts_20
  refine ⟨⟨![0, 0], Or.inl ⟨0, rfl⟩⟩, fun y hy y' hy' => ?_⟩
  exact Relation.EqvGen.trans _ _ _ (hto0 y hy) (Relation.EqvGen.symm _ _ (hto0 y' hy'))

/-- Strong endotacticity of the 2-species 3-cycle. -/
example : IsStronglyEndotactic cycle2D :=
  isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass
    cycle2D_weaklyReversible cycle2D_oneLinkageClass

/-- Permanence of the 2-species 3-cycle via Theorem 1.3. -/
example : IsPermanent cycle2D :=
  isPermanent_of_isWeaklyReversible_of_hasOneLinkageClass cycle2D
    cycle2D_weaklyReversible cycle2D_oneLinkageClass

/-- Explicit equilibrium trajectory `t ↦ (1, 1)` for `cycle2D` at uniform rate `1`. -/
example : IsTrajectory cycle2D (fun _ => 1) (fun _ => 1) (fun _ => 1) (Set.Ici 0) 0
    (fun _ _ => 1) := by
  refine ⟨le_rfl, le_rfl, Set.ordConnected_Ici, fun _ ht => ht, fun t _ => ?_⟩
  refine ⟨0, ⟨fun _ => zero_lt_one, by simp, fun _ => 1, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩,
    hasDerivWithinAt_const t _ _⟩
  ext i
  fin_cases i <;>
    simp [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector,
      cycle2D, Fin.sum_univ_three]

/-- info: 'WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isEndotactic_of_isWeaklyReversible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isEndotactic_of_isWeaklyReversible

/-- info: 'WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass

/-- info: 'WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isPermanent_of_isStronglyEndotactic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isPermanent_of_isStronglyEndotactic

/-- info: 'WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isPermanent_of_isWeaklyReversible_of_hasOneLinkageClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted.isPermanent_of_isWeaklyReversible_of_hasOneLinkageClass
