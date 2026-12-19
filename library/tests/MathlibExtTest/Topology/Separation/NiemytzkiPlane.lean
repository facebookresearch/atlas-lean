/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Separation.NiemytzkiClosedMarks
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

open Filter Set Topology TopologicalSpace Niemytzki

namespace NiemytzkiTest

local notation "H" => ℝ × Ioi (0 : ℝ)
local notation "P" => WithTopology (ℝ ⊕ H) topology
local notation "mark" => (fun a : ℝ ↦ WithTopology.toTopology topology (Sum.inl a))
local notation "up" => (fun z : H ↦ WithTopology.toTopology topology (Sum.inr z))

private def Q := range ((↑) : ℚ → ℝ)
private noncomputable def shifted := range (fun q : ℚ ↦ (q : ℝ) + √2)
private lemma dis : Disjoint Q shifted := by
  apply disjoint_left.mpr; rintro _ ⟨q, rfl⟩ ⟨p, eq⟩
  exact (irrational_sqrt_two.ratCast_add p) ⟨q, eq.symm⟩
private lemma dq : Dense Q := Rat.denseRange_cast
private lemma ds : Dense shifted :=
  (Homeomorph.addRight (√2 : ℝ)).surjective.denseRange.comp Rat.denseRange_cast
    (Homeomorph.addRight (√2 : ℝ)).continuous

-- Two particular disjoint closed sets have open separators, but no continuous
-- function can take the values 0 and 1 there. Every ordinary open interval of
-- boundary labels contains a common closure point of any two open neighborhoods.
example : IsClosed (mark '' Q) ∧ IsClosed (mark '' shifted) ∧
    SeparatedNhds (mark '' Q) (mark '' shifted) ∧
    (¬ ∃ F : C(P, ℝ), EqOn (F ∘ mark) 0 Q ∧ EqOn (F ∘ mark) 1 shifted) ∧
    ∀ U V : Set P, IsOpen U → IsOpen V → mark '' Q ⊆ U → mark '' shifted ⊆ V →
      ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, mark t ∈ closure U ∩ closure V := by
  have c (A : Set ℝ) : IsClosed (mark '' A) := by
    apply isOpen_compl_iff.mp
    change IsOpen (up ⁻¹' (mark '' A)ᶜ) ∧ _
    have all : up ⁻¹' (mark '' A)ᶜ = univ := by ext z; simp
    refine ⟨all ▸ isOpen_univ, fun _ _ ↦ ⟨1, zero_lt_one, ?_⟩⟩
    change _ ⊆ up ⁻¹' (mark '' A)ᶜ; rw [all]; exact subset_univ _
  obtain ⟨sep, adh⟩ := dense_marks (countable_range _) (countable_range _) dis dq ds
  refine ⟨c _, c _, sep, ?_, ?_⟩
  · intro ex; obtain ⟨G, J, g, j, subG, subJ, apart⟩ := (closed_marks Q shifted).2.mp ex
    obtain ⟨x, xg, xj⟩ := ((dq.mono subG).inter_of_Gδ g j (ds.mono subJ)).nonempty
    exact disjoint_left.mp apart xg xj
  · intro U V ou ov su sv a b ab
    obtain ⟨t, hit, mem⟩ := (adh U V ou ov su sv).1.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr ab)
    exact ⟨t, hit, mem⟩

-- Marking *all* irrational points instead changes even the open-neighborhood answer.
example : ¬ SeparatedNhds (mark '' Q) (mark '' Qᶜ) := by
  intro sep; obtain ⟨G, _, g, _, sub, _, _, miss⟩ := (open_marks Q Qᶜ).1.mp sep
  have d : Dense Qᶜ := dense_irrational
  obtain ⟨x, gx, cx⟩ := ((dq.mono sub).inter_of_Gδ g (show Q.Countable from countable_range _).isGδ_compl d).nonempty
  exact disjoint_left.mp miss cx gx

-- A jump at a single marked point is allowed; no ordinary continuous real trace
-- has these same values. Check the value at every boundary point, not just at zero.
example : (∃ F : C(P, ℝ), ∀ x : ℝ, F (mark x) = if x = 0 then 1 else 0) ∧
    ¬ Continuous (fun x : ℝ ↦ if x = 0 then (1:ℝ) else 0) := by
  have g : IsGδ (({0} : Set ℝ)ᶜ) := isClosed_singleton.isOpen_compl.isGδ
  obtain ⟨F, z, o⟩ := (closed_marks (({0} : Set ℝ)ᶜ) {0}).2.mpr
    ⟨_, _, g, isClosed_singleton.isGδ, Subset.rfl, Subset.rfl, disjoint_compl_left⟩
  refine ⟨⟨F, fun x ↦ ?_⟩, ?_⟩
  · by_cases eq : x = 0
    · simpa [eq] using o (show x ∈ ({0} : Set ℝ) from eq)
    · simpa [eq] using z (show x ∈ ({0} : Set ℝ)ᶜ from eq)
  · intro cont; have op := (isOpen_Ioi (a := (1/2 : ℝ))).preimage cont
    have eq : (fun x : ℝ ↦ if x = 0 then (1:ℝ) else 0) ⁻¹' Ioi (1/2) = {0} := by
      ext x; by_cases h : x = 0 <;> simp [h]; norm_num
    exact not_isOpen_singleton (0 : ℝ) (eq ▸ op)

-- The trace theorem also applies to a specified unbounded noncontinuous function,
-- rather than merely asserting the existence of some separator.
example : ∃ F : C(P, ℝ), ∀ x : ℝ, F (mark x) = if x = 0 then 0 else x⁻¹ := by
  apply (trace_iff _).mpr
  let u (n : ℕ) (x : ℝ) := x / (x^2 + 1/((n:ℝ)+1))
  refine ⟨u, fun n ↦ continuous_id.div (by fun_prop) (fun x ↦ ?_), ?_⟩
  · have pos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) pos)
  · intro x; by_cases h : x = 0
    · simp [h, u]
    · simp only [h, ↓reduceIte]; have hi : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have pos : x^2 ≠ 0 := pow_ne_zero _ h
      have t := (tendsto_const_nhds (x := x) (f := atTop)).div
        ((tendsto_const_nhds (x := x^2)).add hi) (by simpa using pos)
      convert t using 1; simp [field]

-- Continuity here refers to the usual real coordinate, not the discrete boundary subspace.
example (F : C(P, ℝ)) : Dense {x | ContinuousAt (F ∘ mark) x} ∧
    IsGδ {x | ContinuousAt (F ∘ mark) x} :=
  ((trace_iff (F ∘ mark)).mp ⟨F, fun _ ↦ rfl⟩).dense_isGdelta_setOf_continuousAt

end NiemytzkiTest
