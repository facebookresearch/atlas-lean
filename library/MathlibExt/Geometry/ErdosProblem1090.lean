/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1090.lean` (google-deepmind/formal-conjectures, commit
4e69891d4cf600e72107fb8a41927fa323465f5d):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Monochromatic lines in the plane (Erdős Problem 1090)

Project a Hales–Jewett grid to the plane. The first coordinate is the sum of the digits,
so the parameter of any grid point on a projected combinatorial line is rational. The second
coordinate is an injective rational linear map, so the point must come from that very line.

The statement retains record `FC-ErdosProblem1090` from `OpenConjectures/Geometry/ErdosProblem1090`,
adapted from Formal Conjectures, `ErdosProblems/1090.lean`, `erdos_1090` (not read; unverified).
It omits the `answer(True)` wrapper. The proof here is independent of the external Lean proof.
-/

namespace MathlibExt.Geometry.ErdosProblem1090Wanted

/-- The assertion that for every integer $k \ge 3$ some finite set $A$ in the real plane has
this property: every two-colouring of $A$ admits a monochromatic subset $S$ of at least $k$
collinear points with no other point of $A$ on their line. -/
@[expose] public def conjecture : Prop :=
  ∀ (k : ℕ), ∀ (_ : 3 ≤ k),
    ∃ (A : Finset (Fin 2 → ℝ)), ∀ (C : A → Fin 2),
      ∃ (S : Finset (Fin 2 → ℝ)), ∃ (hSA : S ⊆ A),
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card ≥ k ∧
          (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
          ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c

variable {ι : Type} [Fintype ι]

private noncomputable def project (f : (ι → ℚ) →ₗ[ℚ] ℝ) (x : ι → ℚ) : Fin 2 → ℝ :=
  ![↑(∑ i, x i), f x]

private lemma project_smul_add (f : (ι → ℚ) →ₗ[ℚ] ℝ) (q : ℚ) (d b : ι → ℚ) :
    project f (q • d + b) = (q : ℝ) • project f d + project f b := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [project, Finset.sum_add_distrib, ← Finset.mul_sum, Rat.smul_def]

-- The first coordinate determines the rational parameter, the second recovers the word.
private lemma eq_smul_add_of_project {f : (ι → ℚ) →ₗ[ℚ] ℝ} (hf : Function.Injective f)
    {x d b : ι → ℚ} (hd : (∑ i, d i) ≠ 0) {r : ℝ}
    (h : project f x = r • project f d + project f b) : ∃ q : ℚ, x = q • d + b := by
  let q : ℚ := ((∑ i, x i) - ∑ i, b i) / ∑ i, d i
  have hq : (q : ℝ) = r := by
    have h₀ : (↑(∑ i, x i) : ℝ) = r * ↑(∑ i, d i) + ↑(∑ i, b i) := congrFun h 0
    unfold q
    rw [Rat.cast_div, Rat.cast_sub, h₀, add_sub_cancel_right,
      mul_div_cancel_right₀ _ (by exact_mod_cast hd)]
  refine ⟨q, hf ?_⟩
  rw [map_add, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, hq]
  exact congrFun h 1

/-- For every integer $k \ge 3$ there is a finite set $A \subseteq \mathbb{R}^2$ such that
for every two-colouring of $A$, some line meets $A$ in at least $k$ points and all points of
$A$ on that line have the same colour.

Sources:
- T. F. Bloom, [Erdős Problem 1090](https://www.erdosproblems.com/1090) (original access date:
  26 November 2026), crediting Graham–Selfridge for $k = 3$ and Hunter for the Hales–Jewett
  argument (not read; unverified).
- External formalisation credited in the original port:
  <https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1090.lean>
  (not read; unverified). -/
public theorem conjecture_holds : conjecture := by
  classical
  -- The construction does not require the problem's lower bound on the alphabet size.
  intro k _
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  have hrank : Module.rank ℚ (ι → ℚ) < Module.rank ℚ ℝ := by
    rw [Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ (by simp), Cardinal.mk_real]
    exact (Module.rank_lt_aleph0 ℚ (ι → ℚ)).trans Cardinal.aleph0_lt_continuum
  obtain ⟨f, hf⟩ := Module.Free.exists_linearMap_injective_of_rank_lt hrank
  let digits (x : ι → Fin k) : ι → ℚ := fun i ↦ (x i).val
  let point (x : ι → Fin k) := project f (digits x)
  let A := Finset.univ.image point
  have hA (x : ι → Fin k) : point x ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨A, fun C ↦ ?_⟩
  obtain ⟨l, c, hc⟩ := hι fun x ↦ C ⟨point x, hA x⟩
  -- Write the combinatorial line as a base word plus a multiple of its wildcard indicator.
  obtain ⟨i, hi⟩ := l.proper
  let b : ι → ℚ := fun j ↦ (l.idxFun j).elim 0 fun a ↦ a.val
  let d : ι → ℚ := fun j ↦ if l.idxFun j = none then 1 else 0
  have hd : 0 < ∑ j, d j := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, by simp [d, hi]⟩
    unfold d
    split <;> simp
  have hline (a : Fin k) : digits (l a) = (a.val : ℚ) • d + b := by
    funext j
    cases hj : l.idxFun j <;> simp [digits, b, d, hj]
  let S := Finset.univ.image fun a ↦ point (l a)
  have hSA : S ⊆ A := Finset.image_subset_iff.mpr fun a _ ↦ hA (l a)
  have hS : ∀ p ∈ S, ∃ r : ℝ, p = r • project f d + project f b := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨↑(a.val : ℚ), by simp only [point, hline, project_smul_add]⟩
  refine ⟨S, hSA, (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    ⟨project f b, project f d, hS⟩, ?_, ?_, c, ?_⟩
  · have hinj : Function.Injective fun a ↦ point (l a) := by
      intro a a' h
      have he : digits (l a) = digits (l a') := hf (congrFun h 1)
      apply Fin.ext
      simpa [digits, hi] using congrFun he i
    simp [S, Finset.card_image_of_injective _ hinj]
  · have hspan : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤
        AffineSubspace.mk' (project f b) (Submodule.span ℝ {project f d}) := by
      apply affineSpan_le_of_subset_coe
      intro p hp
      obtain ⟨r, rfl⟩ := hS p hp
      exact AffineSubspace.vadd_mem_mk' _ (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    intro p hp hmem
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (AffineSubspace.mem_mk'.mp (hspan hmem))
    obtain ⟨q, hq⟩ := eq_smul_add_of_project hf hd.ne' (eq_add_of_sub_eq hr.symm)
    -- Reading a wildcard recovers a letter of the alphabet, not just a rational number.
    have ha : ((x i).val : ℚ) = q := by simpa [digits, b, d, hi] using congrFun hq i
    refine Finset.mem_image.mpr ⟨x i, Finset.mem_univ _, ?_⟩
    simp only [point, hline, ha, hq]
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact hc a

end MathlibExt.Geometry.ErdosProblem1090Wanted
