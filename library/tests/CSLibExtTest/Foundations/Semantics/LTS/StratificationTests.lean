/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.Stratification

/-! # Tests for observational equivalence by stratification -/

namespace CSLibExtTest.Foundations.Semantics.LTS.StratificationTests

open Cslib Cslib.LTS

-- The processes `a.(b + c)` (from `p₀`) and `a.b + a.c` (from `q₀`).
private inductive St
  | p₀ | p₁ | p₂ | p₃ | q₀ | q₁ | q₂ | q₃ | q₄

private inductive Act
  | a | b | c

private def tr : St → Act → St → Prop
  | .p₀, .a, .p₁ => True
  | .p₁, .b, .p₂ => True
  | .p₁, .c, .p₃ => True
  | .q₀, .a, .q₁ => True
  | .q₀, .a, .q₂ => True
  | .q₁, .b, .q₃ => True
  | .q₂, .c, .q₄ => True
  | _, _, _ => False

private def ex : LTS St Act := ⟨tr⟩

-- Every process is related to every other at depth `0`.
example : observationApprox ex 0 .p₀ .q₀ := observationApprox_zero _ _

-- At depth `1` the two processes agree: both have only `a`-experiments.
example : observationApprox ex 1 .p₀ .q₀ := by
  rw [observationApprox_succ_iff]
  intro μ
  refine ⟨fun p' hp => ?_, fun q' hq => ?_⟩
  · cases μ <;> cases p' <;> simp [ex, tr] at hp
    exact ⟨.q₁, trivial, observationApprox_zero _ _⟩
  · cases μ <;> cases q' <;> simp [ex, tr] at hq
    · exact ⟨.p₁, trivial, observationApprox_zero _ _⟩
    · exact ⟨.p₁, trivial, observationApprox_zero _ _⟩

-- At depth `2` they differ: after `a`, the state `q₁` cannot match the `c`-experiment of `p₁`.
theorem not_observationApprox_two : ¬ observationApprox ex 2 .p₀ .q₀ := by
  intro h
  rw [observationApprox_succ_iff] at h
  obtain ⟨p', hp, h1⟩ := (h .a).2 .q₁ trivial
  cases p' <;> simp [ex, tr] at hp
  rw [observationApprox_succ_iff] at h1
  obtain ⟨q', hq, -⟩ := (h1 .c).1 .p₃ trivial
  cases q' <;> simp [ex, tr] at hq

-- So the two processes are not observationally equivalent.
example : ¬ ObservationallyEquivalent ex .p₀ .q₀ := fun h =>
  not_observationApprox_two ((observationallyEquivalent_iff.mp h) 2)

-- Observational equivalence is the stratum of bisimilarity at `ω`.
open scoped Ordinal in
example : ObservationallyEquivalent ex .p₀ .q₀ ↔ HomBisimilarityApprox ex ω .p₀ .q₀ :=
  observationallyEquivalent_iff_homBisimilarityApprox_omega

-- On the natural numbers, the relation from `0` to every number is not image-finite.
private def fan : LTS ℕ Unit := ⟨fun s _ s' => s = 0 ∧ 0 ≤ s'⟩

example : ¬ fan.ImageFiniteAt () := by
  rw [imageFiniteAt_iff]
  intro h
  have himage : fan.image 0 () = Set.univ := by
    ext s'
    simp [LTS.image, fan]
  exact Set.infinite_univ (himage ▸ h 0)

-- A labelled transition system with finitely many states is image-finite at every label.
example (μ : Act) : ex.ImageFiniteAt μ := by
  have : Finite St := by
    refine Finite.of_surjective (fun i : Fin 9 => [St.p₀, .p₁, .p₂, .p₃, .q₀, .q₁, .q₂, .q₃,
      .q₄].getD i .p₀) fun s => ?_
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
      ⟨8, rfl⟩]
  exact forall_imageFiniteAt_iff_imageFinite.mpr inferInstance μ

end CSLibExtTest.Foundations.Semantics.LTS.StratificationTests
