/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeMemNP

/-!
# MINIMUM BROADCAST TIME NP membership tests

The tests decide a two-step star/path broadcast, a matching bottleneck where one originator cannot
inform two neighbors in a single round, degenerate instances (empty graph, all vertices already
informed, empty base set on a nonempty graph), a large time bound `K > n`, malformed instances
(duplicate edge, reversed edge, self-loop, `K = 0`, duplicate base vertex), an undecodable bit
string, and noncanonical binary encodings, and they extract the polynomial-time verifier from
`minimumBroadcastTime_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

-- Star `0 - 1`, `0 - 2` with originator `0` and time bound `K = 2`: feasible (round 1 informs `1`,
-- round 2 informs `2`).
private abbrev starYes : MinimumBroadcastTimeInstance := (3, [(0, 1), (0, 2)], [0], 2)

private theorem starYes_accepted : minimumBroadcastTimeDec (bitEncode starYes) = true := by
  classical
  simp only [minimumBroadcastTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide,
    fun j => match j with
      | 0 => {0}
      | 1 => {0, 1}
      | _ => Set.univ,
    fun j => match j with
      | 1 => {s(0, 1)}
      | 2 => {s(0, 2)}
      | _ => ∅,
    by ext v; fin_cases v <;> simp [starYes, baseSet], rfl, fun j hj hjK => ?_⟩
  dsimp only [starYes] at hjK
  have h12 : j = 1 ∨ j = 2 := by omega
  rcases h12 with rfl | rfl
  · refine ⟨Set.singleton_subset_iff.mpr (by simp [Graph, starYes, Cslib.Complexity.Karp.edgeGraph]),
      by rintro e rfl; exact ⟨0, 1, rfl, by simp, by simp⟩,
      by rintro e rfl e' rfl h; exact absurd rfl h, ?_⟩
    ext v
    fin_cases v <;> simp
  · refine ⟨Set.singleton_subset_iff.mpr (by simp [Graph, starYes, Cslib.Complexity.Karp.edgeGraph]),
      by rintro e rfl; exact ⟨0, 2, rfl, by simp, by simp⟩,
      by rintro e rfl e' rfl h; exact absurd rfl h, ?_⟩
    ext v
    fin_cases v <;> simp

-- Same star `0 - 1`, `0 - 2` with originator `0` and time bound `K = 1`: infeasible because vertex
-- `0` can call at most one neighbor in round 1.
private abbrev starNo : MinimumBroadcastTimeInstance := (3, [(0, 1), (0, 2)], [0], 1)

private theorem starNo_rejected : minimumBroadcastTimeDec (bitEncode starNo) = false := by
  classical
  simp only [minimumBroadcastTimeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, V, E, h0, hK, hstep⟩
  obtain ⟨hsub, hone, hdisj, hV⟩ := hstep 1 le_rfl le_rfl
  have h1 : (1 : Fin 3) ∈ V 1 := by rw [hK]; trivial
  have h2 : (2 : Fin 3) ∈ V 1 := by rw [hK]; trivial
  rw [hV, Nat.sub_self, h0] at h1 h2
  rw [Nat.sub_self, h0] at hone
  rcases h1 with h1 | ⟨u₁, hu₁⟩
  · simp [starNo, baseSet] at h1
  rcases h2 with h2 | ⟨u₂, hu₂⟩
  · simp [starNo, baseSet] at h2
  have hu₁0 : u₁ = 0 := by
    obtain ⟨a, b, hab, ha, hb⟩ := hone _ hu₁
    fin_cases a <;> simp [starNo, baseSet] at ha
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · rfl
    · exact absurd h (by decide)
  have hu₂0 : u₂ = 0 := by
    obtain ⟨a, b, hab, ha, hb⟩ := hone _ hu₂
    fin_cases a <;> simp [starNo, baseSet] at ha
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · rfl
    · exact absurd h (by decide)
  subst hu₁0 hu₂0
  have hne : s((0 : Fin 3), 1) ≠ s(0, 2) := by decide
  exact hdisj _ hu₁ _ hu₂ hne 0 (by simp) (by simp)

-- Empty graph (`n = 0`) with `K = 1` is accepted.
example : minimumBroadcastTimeDec
    (bitEncode ((0, [], [], 1) : MinimumBroadcastTimeInstance)) = true := by
  classical
  simp only [minimumBroadcastTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun _ => ∅, fun _ => ∅,
    by ext v; exact Fin.elim0 v, by ext v; exact Fin.elim0 v, fun _ _ _ => ?_⟩
  exact ⟨Set.empty_subset _, by simp, by simp, by simp⟩

-- Nonempty graph with empty base set is rejected.
example : minimumBroadcastTimeDec
    (bitEncode ((1, [], [], 1) : MinimumBroadcastTimeInstance)) = false := by
  classical
  simp only [minimumBroadcastTimeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, V, E, h0, hK, hstep⟩
  obtain ⟨-, hone, -, hV⟩ := hstep 1 le_rfl le_rfl
  have hmem : (0 : Fin 1) ∈ V 1 := by rw [hK]; trivial
  rw [hV, Nat.sub_self, h0] at hmem
  rw [Nat.sub_self, h0] at hone
  rcases hmem with h | ⟨u, hu⟩
  · simp [baseSet] at h
  · obtain ⟨a, -, -, ha, -⟩ := hone _ hu
    simp [baseSet] at ha

-- All vertices already informed with a large time bound `K = 100 > n` is accepted.
example : minimumBroadcastTimeDec
    (bitEncode ((2, [], [0, 1], 100) : MinimumBroadcastTimeInstance)) = true := by
  classical
  simp only [minimumBroadcastTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun _ => Set.univ, fun _ => ∅,
    by ext v; fin_cases v <;> simp [baseSet], rfl, fun _ _ _ => ?_⟩
  exact ⟨Set.empty_subset _, by simp, by simp, by simp⟩

-- Malformed instances: `K = 0`, duplicate edge, reversed edge, self-loop, duplicate base vertex.
example : minimumBroadcastTimeDec
    (bitEncode ((2, [(0, 1)], [0, 1], 0) : MinimumBroadcastTimeInstance)) = false := by
  classical
  have h : ¬ WellFormed (2, [(0, 1)], [0, 1], 0) := by unfold WellFormed; decide
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, h]

example : minimumBroadcastTimeDec
    (bitEncode ((2, [(0, 1), (0, 1)], [0], 1) : MinimumBroadcastTimeInstance)) = false := by
  classical
  have h : ¬ WellFormed (2, [(0, 1), (0, 1)], [0], 1) := by unfold WellFormed; decide
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, h]

example : minimumBroadcastTimeDec
    (bitEncode ((2, [(0, 1), (1, 0)], [0], 1) : MinimumBroadcastTimeInstance)) = false := by
  classical
  have h : ¬ WellFormed (2, [(0, 1), (1, 0)], [0], 1) := by unfold WellFormed; decide
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, h]

example : minimumBroadcastTimeDec
    (bitEncode ((2, [(0, 0)], [0, 1], 1) : MinimumBroadcastTimeInstance)) = false := by
  classical
  have h : ¬ WellFormed (2, [(0, 0)], [0, 1], 1) := by unfold WellFormed; decide
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, h]

example : minimumBroadcastTimeDec
    (bitEncode ((2, [(0, 1)], [0, 0], 1) : MinimumBroadcastTimeInstance)) = false := by
  classical
  have h : ¬ WellFormed (2, [(0, 1)], [0, 0], 1) := by unfold WellFormed; decide
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, h]

-- Undecodable bit string is rejected.
example : minimumBroadcastTimeDec [true] = false := by
  have hd : bitDecode (α := MinimumBroadcastTimeInstance) [true] = none := rfl
  simp [minimumBroadcastTimeDec, hd]

-- Noncanonical binary payload `[false]` for `n = 2` (since `decodeNat [false] = 2`) decodes to a
-- feasible instance `(2, [(0, 1)], [0], 1)` and is accepted by both the decision problem and the
-- NP verifier.
private def noncanonYes : List Bool :=
  delimit [false] ++ delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++
    delimit (bitEncode ([0] : List ℕ)) ++ bitEncode (1 : ℕ)

private theorem noncanonYes_decode :
    bitDecode (α := MinimumBroadcastTimeInstance) noncanonYes = some (2, [(0, 1)], [0], 1) := by
  decide

private theorem noncanonYes_accepted : minimumBroadcastTimeDec noncanonYes = true := by
  classical
  simp only [minimumBroadcastTimeDec, noncanonYes_decode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide,
    fun j => if j = 0 then {0} else Set.univ, fun _ => {s(0, 1)},
    by ext v; fin_cases v <;> simp [baseSet], by simp, fun j hj hjK => ?_⟩
  obtain rfl : j = 1 := le_antisymm hjK hj
  refine ⟨Set.singleton_subset_iff.mpr (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]),
    by rintro e rfl; exact ⟨0, 1, rfl, by simp, by simp⟩,
    by rintro e rfl e' rfl h; exact absurd rfl h, ?_⟩
  ext v
  fin_cases v <;> simp

-- Extract the polynomial-time verifier provided by `minimumBroadcastTime_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode starYes).length ∧
      R (bitEncode starYes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonYes.length ∧
      R (noncanonYes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode starNo).length →
      R (bitEncode starNo, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumBroadcastTime_mem_NP
  refine ⟨p, R, hR, (h _).mp starYes_accepted, (h _).mp noncanonYes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode starNo, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [starNo_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeMemNP
