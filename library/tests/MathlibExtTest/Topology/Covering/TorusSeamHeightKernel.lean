/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.TorusSeamHeightKernel
import Mathlib.Tactic

noncomputable section
open Set Function TorusSeam TorusSeam.Sizes
namespace TorusSeamHeightKernelTest

-- For a⁴ = b⁶ there are three a-vertices, two b-vertices and two edges per pair.
private def fourSix : Sizes := ⟨3, 2, 2, by decide⟩

example : fourSix.m = 4 ∧ fourSix.n = 6 ∧ fourSix.rank = 8 := by decide
example : Nat.card fourSix.AOrbits = 3 ∧ Nat.card fourSix.BOrbits = 2 ∧
    Nat.card fourSix.EOrbits = 12 := fourSix.orbit_counts
example (x : fourSix.AOrbits) (y : fourSix.BOrbits) :
    Nat.card {e : fourSix.EOrbits // fourSix.quotientGraph.IsLink e (.inl x) (.inr y)} = 2 :=
  (Nat.card_congr (fourSix.parallel x y)).trans (Nat.card_fin _)
example : FreeGroup (Fin 8) ≃* fourSix.kernel := fourSix.freeRank
example : fourSix.cosetGraph.Simple := inferInstance
example : fourSix.cosetGraph.toSimpleGraph.IsTree := fourSix.coset_tree
example (a : fourSix.VA) (b : fourSix.VB) :
    Nat.card {e : fourSix.Arcs // fourSix.aEnd e = a} = 4 ∧
      Nat.card {e : fourSix.Arcs // fourSix.bEnd e = b} = 6 := fourSix.valences a b

-- Twelve translates give the same edge orbit; six do not.
example (k : ℤ) : fourSix.edge (k + 12) = fourSix.edge k := by
  symm; rw [edge_eq]; exact ⟨1, by change k + 12 - k = 12 * 1; ring⟩
example (k : ℤ) : fourSix.edge (k + 6) ≠ fourSix.edge k := by
  intro e; have h := (fourSix.edge_eq k (k + 6)).mp e.symm
  change (12 : ℤ) ∣ k + 6 - k at h; omega

-- Two different copies between the same row and column remain distinct as edges.
example (u : Fin 3) (v : Fin 2) : fourSix.eOrbits.symm (u, v, 0) ≠
    fourSix.eOrbits.symm (u, v, 1) := by
  intro e; have h := congrArg (fun z : fourSix.Edge ↦ z.2.2) (fourSix.eOrbits.symm.injective e)
  exact (by decide : (0 : Fin 2) ≠ 1) h

-- The second parallel copy at the root gives the actual word a² b⁻³ in the kernel.
private def rootChord : fourSix.Chord := ⟨(0, 0, 1), by rw [trunk_iff]; decide⟩

example : (fourSix.basis (FreeGroup.of rootChord)).val =
    fourSix.first ^ (2 : ℤ) * (fourSix.second ^ (3 : ℤ))⁻¹ := by
  rw [chord_word]
  change (fourSix.second ^ (0 : ℤ) * fourSix.first ^ (0 + 2 * 1 : ℤ)) *
    (fourSix.first ^ (0 : ℤ) * fourSix.second ^ (0 + 3 * 1 : ℤ))⁻¹ = _
  norm_num

example : Nat.card (ofExponents 1 1).Chord = 0 := by
  rw [chord_count, rank_of_exponents]; decide

-- Slopes measured in primitive integer height, not in units of the common power.
example : fourSix.height fourSix.first = Multiplicative.ofAdd (3 : ℤ) := fourSix.height_first
example : fourSix.height fourSix.second = Multiplicative.ofAdd (2 : ℤ) := fourSix.height_second
example (s : Sizes) (g : s.kernel) (v : s.VA) (fixed : g • v = v) : g = 1 :=
  (s.vertex_actions_free g).1 v fixed
example (s : Sizes) (e : s.Chord) : s.basis (FreeGroup.of e) ≠ 1 := s.chord_nontrivial e
example (s : Sizes) (g : Sizes.PowerGroup s.m s.n) :
    s.aEnd (QuotientGroup.mk g) = QuotientGroup.mk g ∧
      s.bEnd (QuotientGroup.mk g) = QuotientGroup.mk g := s.ends_mk g

-- The orders of the marked orbit families reverse when the exponents are swapped.
example : Nat.card (ofExponents 2 3).AOrbits = 3 ∧ Nat.card (ofExponents 2 3).BOrbits = 2 :=
  ⟨(original_counts 2 3).1, (original_counts 2 3).2.1⟩
example : Nat.card (ofExponents 6 4).AOrbits = 2 ∧ Nat.card (ofExponents 6 4).BOrbits = 3 :=
  ⟨(original_counts 6 4).1, (original_counts 6 4).2.1⟩

end TorusSeamHeightKernelTest
