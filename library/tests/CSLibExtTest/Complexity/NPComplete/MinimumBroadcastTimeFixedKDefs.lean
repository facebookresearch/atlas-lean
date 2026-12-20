/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For each fixed bound, the decision problem accepts exactly the encodings of instances that
are well formed and feasible under that bound. -/
example (K : ℕ) (i : MinimumBroadcastTimeFixedKInstance) :
    minimumBroadcastTimeFixedKDec K (bitEncode i) = true ↔
      MinimumBroadcastTime.WellFormed (withBound K i) ∧
        MinimumBroadcastTimeFeasible (withBound K i) := by
  simp [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode]

/-- The bound is attached as the last component. -/
example : withBound 3 (2, [(0, 1)], [0]) = (2, [(0, 1)], [0], 3) := rfl

/-- On the edge `0 - 1`, vertex `0` informs vertex `1` in one step. -/
private theorem edge_feasible (V₀ : List ℕ) (h0 : 0 ∈ V₀) (h1 : 1 ∉ V₀) :
    MinimumBroadcastTimeFeasible (2, [(0, 1)], V₀, 1) := by
  refine ⟨fun j => if j = 0 then baseSet (2, [(0, 1)], V₀, 1) else Set.univ,
    fun _ => {s(0, 1)}, by simp, by simp, fun j hj hjK => ?_⟩
  obtain rfl : j = 1 := le_antisymm hjK hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Set.singleton_subset_iff.mpr (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rintro e rfl
    exact ⟨0, 1, rfl, by simp [baseSet, h0], by simp [baseSet, h1]⟩
  · rintro e rfl e' rfl h
    exact absurd rfl h
  · ext v
    simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, Set.mem_univ, true_iff]
    fin_cases v
    · exact Or.inl (by simp [baseSet, h0])
    · exact Or.inr ⟨0, rfl⟩

/-- The edge `0 - 1` with vertex `0` informed. -/
private abbrev edge : MinimumBroadcastTimeFixedKInstance := (2, [(0, 1)], [0])

/-- Under the bound one the single-edge instance is well formed. -/
private theorem edge_wellFormed : MinimumBroadcastTime.WellFormed (withBound 1 edge) := by
  unfold MinimumBroadcastTime.WellFormed withBound; decide

/-- The single-edge instance is accepted under the bound one. -/
example : minimumBroadcastTimeFixedKDec 1 (bitEncode edge) = true := by
  simp [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode, edge_wellFormed,
    show MinimumBroadcastTimeFeasible (withBound 1 edge) from edge_feasible [0] (by simp) (by simp)]

/-- The path `0 - 1 - 2` with vertex `0` informed. -/
private abbrev path : MinimumBroadcastTimeFixedKInstance := (3, [(0, 1), (1, 2)], [0])

/-- The path instance under the bound one, as a MINIMUM BROADCAST TIME instance. -/
private abbrev no : MinimumBroadcastTimeInstance := (3, [(0, 1), (1, 2)], [0], 1)

/-- In one step vertex `0` informs only its neighbour `1`, never vertex `2`. -/
private theorem no_not_feasible : ¬ MinimumBroadcastTimeFeasible no := by
  rintro ⟨V, E, h0, hK, hstep⟩
  obtain ⟨hsub, hone, -, hV⟩ := hstep 1 le_rfl le_rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) ∈ V 1 := by rw [hK]; trivial
  rw [hV, Nat.sub_self, h0] at h2
  rw [Nat.sub_self, h0] at hone
  rcases h2 with h | ⟨u, hu⟩
  · simp [baseSet] at h
  · obtain ⟨a, b, hab, ha, -⟩ := hone _ hu
    have hadj := hsub hu
    fin_cases a <;> simp [baseSet] at ha
    fin_cases u <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The fixed bound matters: under the bound one the well-formed path instance is rejected. -/
example : MinimumBroadcastTime.WellFormed (withBound 1 path) ∧
    minimumBroadcastTimeFixedKDec 1 (bitEncode path) = false :=
  ⟨by unfold MinimumBroadcastTime.WellFormed withBound; decide, by
    simp [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode,
      show ¬ MinimumBroadcastTimeFeasible (withBound 1 path) from no_not_feasible]⟩

/-- With every vertex already informed, zero steps suffice. -/
private theorem allInformed_feasible : MinimumBroadcastTimeFeasible (2, [(0, 1)], [0, 1], 0) := by
  refine ⟨fun _ => Set.univ, fun _ => ∅, ?_, rfl, fun j hj (hjK : j ≤ 0) => absurd hj (by omega)⟩
  ext v
  fin_cases v <;> simp [baseSet]

/-- The fully informed instance is feasible under the bound zero. -/
example : MinimumBroadcastTimeFeasible (withBound 0 (2, [(0, 1)], [0, 1])) :=
  allInformed_feasible

/-- The fixed bound zero is malformed, so even the fully informed instance is rejected. -/
example : minimumBroadcastTimeFixedKDec 0 (bitEncode ((2, [(0, 1)], [0, 1]) :
    MinimumBroadcastTimeFixedKInstance)) = false := by
  have h : ¬ MinimumBroadcastTime.WellFormed (withBound 0 (2, [(0, 1)], [0, 1])) := by
    unfold MinimumBroadcastTime.WellFormed withBound; decide
  simp [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, under every fixed bound. -/
example (K : ℕ) : minimumBroadcastTimeFixedKDec K [true] = false := by
  have h : bitDecode (α := MinimumBroadcastTimeFixedKInstance) [true] = none := rfl
  simp [minimumBroadcastTimeFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
