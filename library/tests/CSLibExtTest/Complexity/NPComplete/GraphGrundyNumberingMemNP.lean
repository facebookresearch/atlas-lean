/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingMemNP
import Mathlib.Tactic.FinCases

/-!
# GRAPH GRUNDY NUMBERING NP membership tests

The tests decide the arc `0 → 1`, which has a Grundy numbering, and the directed triangle, which
has none, and they extract the verifier that NP membership provides: it accepts a short
certificate for the arc and rejects every short certificate for the triangle.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphGrundyNumberingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

/-- A vertex whose only out-neighbour is `s` gets `1` when `s` gets `0`, and `0` otherwise. -/
private theorem isLeast_single {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → ℕ} {v s : Fin n}
    (hs : ∀ u, G.Adj v u ↔ u = s) :
    IsLeast (f '' {u | G.Adj v u})ᶜ (f v) ↔ f v = if f s = 0 then 1 else 0 := by
  have himg : f '' {u | G.Adj v u} = {f s} := by
    ext y
    simp [hs, eq_comm]
  rw [himg]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at h₁
    split_ifs with h0
    · have := h₂ (show (1 : ℕ) ∈ ({f s} : Set ℕ)ᶜ by simp [h0])
      omega
    · have := h₂ (show (0 : ℕ) ∈ ({f s} : Set ℕ)ᶜ by simpa [eq_comm] using h0)
      omega
  · intro h
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      split_ifs at h with h0 <;> omega
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      split_ifs at h with h0 <;> omega

/-- The arc `0 → 1`. -/
private abbrev arc : GraphGrundyNumberingInstance := (2, [(0, 1)])

/-- The sink `1` gets `0` and the vertex `0` gets `1`: accepted. -/
private theorem arc_accepted : graphGrundyNumberingDec (bitEncode arc) = true := by
  classical
  simp only [graphGrundyNumberingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun v => if v = 0 then 1 else 0, fun v => ?_⟩
  fin_cases v
  · rw [isLeast_single (s := 1) fun u => by fin_cases u <;> simp [Graph]]
    simp
  · have hn : {u | (Graph arc).Adj 1 u} = ∅ := by
      ext u
      fin_cases u <;> simp [Graph]
    refine ⟨by simp [hn], fun y _ => ?_⟩
    simp

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev dtri : GraphGrundyNumberingInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Going around an odd directed cycle, the values would alternate between `0` and `1`, which
cannot close up after three steps: rejected. -/
private theorem dtri_rejected : graphGrundyNumberingDec (bitEncode dtri) = false := by
  classical
  simp only [graphGrundyNumberingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, f, hf⟩
  have out : ∀ v u : Fin 3, (Graph dtri).Adj v u ↔ u = v + 1 := by
    intro v u
    simp only [Graph]
    fin_cases v <;> fin_cases u <;> decide
  have h0 := (isLeast_single (out 0)).mp (hf 0)
  have h1 := (isLeast_single (out 1)).mp (hf 1)
  have h2 := (isLeast_single (out 2)).mp (hf 2)
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
  split_ifs at h0 h1 h2 <;> omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode arc).length ∧ R (bitEncode arc, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode dtri).length →
      R (bitEncode dtri, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := graphGrundyNumbering_mem_NP
  refine ⟨p, R, hR, (h _).mp arc_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode dtri, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [dtri_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.GraphGrundyNumberingMemNP
