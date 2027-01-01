/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.UniformOnKClustering

/-! # Tests for the uniform-on-K Dirichlet clustering theorem -/

open Finset MeasureTheory
open scoped ENNReal
open WantedExt.Biology.UniformOnKClusteringWanted

private def observations : Alignment 4 1 (fun _ ↦ 1) :=
  fun i _ ↦ if i = 0 then 0 else 1

private def parameters : (j : Fin 1) → Fin ((fun _ : Fin 1 ↦ 1) j + 1) → ℝ :=
  fun _ a ↦ if a = 0 then 1 else 2

private theorem parameters_pos : ∀ j a, 0 < parameters j a := by
  intro j a
  unfold parameters
  split <;> norm_num

local notation "clustering" =>
  uniformOnK_dirichlet_clustering 4 1 3 _ observations parameters
    (by decide) (by decide) parameters_pos

example : (partitionsWith 4 2).card = 7 ∧
    (2 : ℝ)⁻¹ * ∑ i ∈ range 3, (-1 : ℝ) ^ i * (Nat.choose 2 i : ℝ) *
      ((2 - i : ℕ) : ℝ) ^ 4 = 7 := by
  obtain ⟨hcard, hformula⟩ := clustering.1 2
  have h : Nat.stirlingSecond 4 2 = 7 := by decide
  rw [h] at hcard hformula
  exact ⟨hcard, hformula.symm⟩

example (S : Partition 4) :
    (1 ≤ S.parts.card ∧ S.parts.card ≤ 4) ∧
    siteCount observations ({0, 1, 2} : Finset (Fin 4)) 0 = 3 ∧
    0 ≤ partitionPrior 3 S ∧ (∑ T : Partition 4, partitionPrior 3 T) = 1 := by
  obtain ⟨_, hbounds, hsites, hprior, _⟩ := clustering
  exact ⟨hbounds S, hsites _ _, hprior.1 S, hprior.2⟩

example (S : Partition 4) (hS : S ∈ partitionsWith 4 2) :
    (∑ T ∈ partitionsWith 4 2, partitionPrior 3 T) = (3 : ℝ)⁻¹ ∧
    partitionPrior 3 S / (3 : ℝ)⁻¹ = (7 : ℝ)⁻¹ ∧
    partitionPrior 3 S = (3 : ℝ)⁻¹ * (7 : ℝ)⁻¹ := by
  obtain ⟨_, _, _, _, hcount, hmass, _⟩ := clustering
  obtain ⟨hsum, hconditional⟩ := hcount 2 (by decide)
  have hblocks : S.parts.card = 2 := (mem_filter.mp hS).2
  have h : Nat.stirlingSecond 4 2 = 7 := by decide
  refine ⟨hsum, ?_, ?_⟩
  · simpa only [h, Nat.cast_ofNat] using hconditional S hS
  · simpa only [hblocks, h, Nat.cast_ofNat] using hmass S (by omega)

example (S : Partition 4) (θ : Frequencies (fun _ : Fin 1 ↦ 1) S) :
    sequenceLikelihood observations S θ =
      ∏ c : S.parts, ∏ j : Fin 1, ∏ a,
        ENNReal.ofReal (θ c j a) ^ variantCount observations c.val j a := by
  obtain ⟨_, _, _, _, _, _, hlik, _⟩ := clustering
  exact hlik S θ

example (S : Partition 4) :
    IsProbabilityMeasure (frequencyPrior parameters S) ∧
    marginalLikelihood observations parameters S =
      ENNReal.ofReal (gammaLikelihood observations parameters S) ∧
    0 < evidence observations parameters 3 ∧
    0 ≤ posterior observations parameters 3 S ∧
    (∑ T : Partition 4, posterior observations parameters 3 T) = 1 ∧
    posterior observations parameters 3 S =
      (evidence observations parameters 3)⁻¹ *
        (marginalLikelihood observations parameters S).toReal * partitionPrior 3 S := by
  obtain ⟨_, _, _, _, _, _, _, hfreq, hmarginal, ⟨hev, hpos, hsum, hform⟩, _⟩ := clustering
  exact ⟨hfreq S, hmarginal S, hev, hpos S, hsum, hform S⟩

example (S T : Partition 4) (hS : S.parts.card = 1) (hT : T.parts.card = 2) :
    StrictMonoOn (Nat.stirlingSecond 4) (Set.Icc 1 2) ∧
    AntitoneOn (Nat.stirlingSecond 4) (Set.Icc 2 4) ∧
    partitionPrior 3 T < partitionPrior 3 S ∧
    (Nat.stirlingSecond 4 1 = 1 ∧ Nat.stirlingSecond 4 2 = 7) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨m, hm₁, hm₄, hmax, hleast, hmono, hanti, hprior⟩,
    hsmall, _⟩ := clustering
  have h₂ : 2 ∈ Set.Icc (1 : ℕ) 4 := ⟨by decide, by decide⟩
  have hm : m = 2 := by
    have hle := hmax 2 h₂
    have hmle : m ≤ 2 := by
      interval_cases m <;> revert hle <;> decide
    interval_cases m
    · exact False.elim (by revert hle; decide)
    · exact le_antisymm (hleast 2 h₂ rfl) le_rfl
  subst m
  exact ⟨hmono, hanti, hprior S T (by omega) (by omega) (by omega), hsmall⟩

example :
    polymorphicSites observations ({1, 2} : Finset (Fin 4)) ⊆
      polymorphicSites observations univ ∧
    (polymorphicSites observations ({1, 2} : Finset (Fin 4))).card ≤
      (polymorphicSites observations univ).card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsites⟩ := clustering
  exact hsites _

example : partitionPrior 3 (⊥ : Partition 4) = 0 ∧
    posterior observations parameters 3 (⊥ : Partition 4) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, hform⟩, _⟩ := clustering
  have hprior : partitionPrior 3 (⊥ : Partition 4) = 0 := by
    simp [partitionPrior]
  exact ⟨hprior, by rw [hform, hprior, mul_zero]⟩

example :
    ∃ m : ℕ, m = 1 ∧ (∀ k ∈ Set.Icc 1 2, Nat.stirlingSecond 2 k ≤ Nat.stirlingSecond 2 m) := by
  let x : Alignment 2 1 (fun _ ↦ 1) := fun i j ↦ observations (Fin.castLE (by decide) i) j
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨m, hm₁, hm₂, hmax, hleast, _⟩, _, _⟩ :=
    uniformOnK_dirichlet_clustering 2 1 2 _ x parameters (by decide) (by decide) parameters_pos
  have htie : Nat.stirlingSecond 2 1 = Nat.stirlingSecond 2 m := by
    interval_cases m <;> decide
  exact ⟨m, le_antisymm (hleast 1 ⟨le_rfl, by decide⟩ htie) hm₁, hmax⟩
