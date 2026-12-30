/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TopologicalBandwidthTopologicalBandwidthMemNP

/-!
# Tests for topological bandwidth in NP

A path has bandwidth one after a subdivision, while a star with three leaves cannot
achieve bandwidth one under any subdivision. The verifier separates these two instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.TopologicalBandwidthTopologicalBandwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Bandwidth (BandwidthInstance)
open MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth

private def path : BandwidthInstance :=
  (3, [(0, 1), (1, 2)], 1)

private theorem accepts_path : topologicalBandwidthDec (bitEncode path) = true := by
  simp only [topologicalBandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · simp [path, WellFormed, MetaMathlibExt.Complexity.NPComplete.Bandwidth.WellFormed]
  · refine ⟨[1, 0], rfl, [0, 3, 1, 2], ?_, ?_⟩
    · change [0, 3, 1, 2].Perm [0, 1, 2, 3]
      decide
    · intro e he
      change e ∈ [(0, 3), (3, 1), (1, 2)] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide

private def star : BandwidthInstance := (4, [(0, 1), (0, 2), (0, 3)], 1)

-- The first neighbor on each arm is its leaf or a vertex from that arm's fresh interval.
private theorem arm (leaf next m : ℕ) :
    ∃ v, (v = leaf ∨ next ≤ v ∧ v < next + m) ∧
      (0, v) ∈ List.zip (0 :: List.range' next m) (List.range' next m ++ [leaf]) := by
  cases m with
  | zero => exact ⟨leaf, Or.inl rfl, by simp⟩
  | succ m => exact ⟨next, Or.inr ⟨le_rfl, by omega⟩, by simp [List.range'_succ]⟩

private theorem rejects_star : topologicalBandwidthDec (bitEncode star) = false := by
  simp only [topologicalBandwidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, s, hs, l, hp, hd⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hs
  obtain ⟨x, hx, ex⟩ := arm 1 4 a
  obtain ⟨y, hy, ey⟩ := arm 2 (4 + a) b
  obtain ⟨z, hz, ez⟩ := arm 3 (4 + a + b) c
  change l.Perm (List.range (4 + [a, b, c].sum)) at hp
  have inj : ∀ u v, u < 4 + (a + (b + c)) → u ≠ v → l.idxOf u ≠ l.idxOf v := by
    intro u v hu hne he
    have hm : u ∈ l := hp.mem_iff.2 (List.mem_range.2 (by simpa using hu))
    exact hne ((List.idxOf_inj hm).1 he)
  have h₁ := inj 0 x (by omega) (by omega)
  have h₂ := inj 0 y (by omega) (by omega)
  have h₃ := inj 0 z (by omega) (by omega)
  have h₄ := inj x y (by omega) (by omega)
  have h₅ := inj x z (by omega) (by omega)
  have h₆ := inj y z (by omega) (by omega)
  change ∀ e ∈ subdivideEdges 4 [(0, 1), (0, 2), (0, 3)] [a, b, c],
    Nat.dist (l.idxOf e.1) (l.idxOf e.2) ≤ 1 at hd
  simp only [subdivideEdges, List.mem_append] at hd
  have dx := hd (0, x) (Or.inl ex)
  have dy := hd (0, y) (Or.inr (Or.inl ey))
  have dz := hd (0, z) (Or.inr (Or.inr (Or.inl ez)))
  simp only [Nat.dist] at dx dy dz
  omega

example : topologicalBandwidthDec (bitEncode ((3, [(0, 3), (1, 2)], 1) :
    BandwidthInstance)) = false := by
  simp only [topologicalBandwidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  simp [WellFormed, MetaMathlibExt.Complexity.NPComplete.Bandwidth.WellFormed]

example : topologicalBandwidthDec [] = false := rfl

example : topologicalBandwidthDec (bitEncode ((3, [(0, 1), (1, 2)], 0) :
    BandwidthInstance)) = false := by
  simp [topologicalBandwidthDec, WellFormed]

example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w)) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode star).length →
        R (bitEncode star, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := topologicalBandwidth_mem_NP
  refine ⟨p, R, hR, (h _).mp accepts_path, fun w hw => ?_⟩
  have hno : R (bitEncode star, w) ≠ true := fun ht =>
    Bool.false_ne_true (rejects_star.symm.trans ((h _).mpr ⟨w, hw, ht⟩))
  exact Bool.eq_false_iff.mpr hno

end CSLibExtTest.Complexity.NPComplete.TopologicalBandwidthTopologicalBandwidthMemNP
