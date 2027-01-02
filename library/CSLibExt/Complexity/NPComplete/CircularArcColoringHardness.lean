/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularArcColoringDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction
import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.UnaryRM
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.Fintype.Card

/-!
# SAT reduces to GRAPH K-COLORABILITY of circular-arc graphs

The reduction composes the SAT to 3-COLOR reduction `Cslib.Complexity.Karp.reduceCol`, the
PERMUTATION GENERATION instance `PermutationGeneration.Internal.colInst` of a graph, and a family
of circular arcs built from a PERMUTATION GENERATION instance (`relayInst`, derived here).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Relay arcs

Lanes `0, …, N - 1` run through blocks `0, …, M - 1` of `2 N + 1` points each, followed by one
extra point. In block `k`, the lanes `j` with `mem j k` have an event at offset `0` (their arcs
end there and new arcs start at offset `1`), every other lane `j` at offset `j + 1`, and every
lane `j` once more at offset `N + 1 + j`. The arc of lane `σ b` after its last event runs around
the circle into lane `b`. -/

private def ev (mem : ℕ → ℕ → Bool) (k j : ℕ) : ℕ := if mem j k then 0 else j + 1

private theorem ev_le (mem : ℕ → ℕ → Bool) (k j : ℕ) : ev mem k j ≤ j + 1 := by
  unfold ev; split <;> omega

private def arcA (N M : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) (k j : ℕ) : ℕ × ℕ :=
  if k = 0 then ((M - 1) * (2 * N + 1) + N + 2 + σ j, ev mem 0 j)
  else ((k - 1) * (2 * N + 1) + N + 2 + j, k * (2 * N + 1) + ev mem k j)

private def arcC (N : ℕ) (mem : ℕ → ℕ → Bool) (k j : ℕ) : ℕ × ℕ :=
  (k * (2 * N + 1) + ev mem k j + 1, k * (2 * N + 1) + N + 1 + j)

private def arcAt (N M : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) (a : ℕ) : ℕ × ℕ :=
  if a % 2 = 0 then arcA N M σ mem (a / 2 / N) (a / 2 % N) else arcC N mem (a / 2 / N) (a / 2 % N)

private def relayInst (N M : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) :
    CircularArcColoringInstance :=
  (M * (2 * N + 1) + 1, (List.range (2 * N * M)).map (arcAt N M σ mem), N)

/-! #### Index arithmetic -/

private theorem idx_decomp {N M a : ℕ} (hN : 0 < N) (ha : a < 2 * N * M) :
    a / 2 / N < M ∧ a / 2 % N < N ∧ a = 2 * (a / 2 / N * N + a / 2 % N) + a % 2 := by
  have h1 : a / 2 < N * M := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.mul_assoc] at ha
    omega
  refine ⟨?_, Nat.mod_lt _ hN, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hN, Nat.mul_comm M N]; exact h1
  · have := Nat.div_add_mod (a / 2) N
    have := Nat.div_add_mod a 2
    rw [Nat.mul_comm (a / 2 / N) N]
    omega

private theorem idx_even {N k j : ℕ} (hj : j < N) :
    2 * (k * N + j) % 2 = 0 ∧ 2 * (k * N + j) / 2 / N = k ∧ 2 * (k * N + j) / 2 % N = j := by
  have h2 : 2 * (k * N + j) / 2 = k * N + j := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [h2, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [h2, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem idx_odd {N k j : ℕ} (hj : j < N) :
    (2 * (k * N + j) + 1) % 2 = 1 ∧ (2 * (k * N + j) + 1) / 2 / N = k ∧
      (2 * (k * N + j) + 1) / 2 % N = j := by
  have h2 : (2 * (k * N + j) + 1) / 2 = 2 * (k * N + j) / 2 := by omega
  have := idx_even (k := k) hj
  refine ⟨by omega, ?_, ?_⟩ <;> rw [h2] <;> tauto

private theorem arcAt_even {N M : ℕ} {σ : ℕ → ℕ} {mem : ℕ → ℕ → Bool} {k j : ℕ} (hj : j < N) :
    arcAt N M σ mem (2 * (k * N + j)) = arcA N M σ mem k j := by
  obtain ⟨h0, h1, h2⟩ := idx_even (k := k) hj
  rw [arcAt, ite_eq_left h0, h1, h2]

private theorem arcAt_odd {N M : ℕ} {σ : ℕ → ℕ} {mem : ℕ → ℕ → Bool} {k j : ℕ} (hj : j < N) :
    arcAt N M σ mem (2 * (k * N + j) + 1) = arcC N mem k j := by
  obtain ⟨h0, h1, h2⟩ := idx_odd (k := k) hj
  rw [arcAt, ite_eq_right (by omega), h1, h2]

/-! #### Points of an arc -/

private theorem onArc_of_le {a b p : ℕ} (h : a ≤ b) : OnArc (a, b) p ↔ a ≤ p ∧ p ≤ b := by
  simp [OnArc, h]

private theorem onArc_of_lt {a b p : ℕ} (h : b < a) : OnArc (a, b) p ↔ a ≤ p ∨ p ≤ b := by
  simp [OnArc, Nat.not_le.mpr h]

/-- Block arithmetic: the point `k * B + t` with `t < B` lies in block `k` at offset `t`. -/
private theorem blk_div {B k t : ℕ} (ht : t < B) : (k * B + t) / B = k := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht,
    Nat.zero_add]

private theorem blk_mod {B k t : ℕ} (ht : t < B) : (k * B + t) % B = t := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-- Every point below `M * B` is `k * B + t` with `k < M` and `t < B`. -/
private theorem blk_cases {B M p : ℕ} (hp : p < M * B) :
    ∃ k t, k < M ∧ t < B ∧ p = k * B + t := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · simp [h] at hp
    · exact h
  refine ⟨p / B, p % B, ?_, Nat.mod_lt _ hB, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hB]; exact hp
  · have := Nat.div_add_mod p B
    rw [Nat.mul_comm] at this
    omega

private theorem blk_lt {B M k t : ℕ} (hk : k < M) (ht : t < B) : k * B + t < M * B := by
  have : (k + 1) * B ≤ M * B := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at this
  omega

/-! #### Which arc a point of a lane lies on -/

private def slotKT (N M : ℕ) (mem : ℕ → ℕ → Bool) (einv : ℕ → ℕ) (k t j : ℕ) : ℕ :=
  if t ≤ ev mem k j then 2 * (k * N + j)
  else if t ≤ N + 1 + j then 2 * (k * N + j) + 1
  else if k + 1 < M then 2 * ((k + 1) * N + j)
  else 2 * einv j

private def slot (N M : ℕ) (mem : ℕ → ℕ → Bool) (einv : ℕ → ℕ) (p j : ℕ) : ℕ :=
  if p < M * (2 * N + 1) then slotKT N M mem einv (p / (2 * N + 1)) (p % (2 * N + 1)) j
  else 2 * einv j

private theorem slot_blk {N M : ℕ} {mem : ℕ → ℕ → Bool} {einv : ℕ → ℕ} {k t j : ℕ} (hk : k < M)
    (ht : t < 2 * N + 1) :
    slot N M mem einv (k * (2 * N + 1) + t) j = slotKT N M mem einv k t j := by
  rw [slot, ite_eq_left (blk_lt hk ht), blk_div ht, blk_mod ht]

private theorem slot_end {N M : ℕ} {mem : ℕ → ℕ → Bool} {einv : ℕ → ℕ} {j : ℕ} :
    slot N M mem einv (M * (2 * N + 1)) j = 2 * einv j := by
  rw [slot, ite_eq_right (lt_irrefl _)]

/-- The lane that arc `a` occupies at point `p`. -/
private def laneAt (N : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) (a p : ℕ) : ℕ :=
  if a % 2 = 0 ∧ a / 2 / N = 0 then
    (if p ≤ ev mem 0 (a / 2 % N) then a / 2 % N else σ (a / 2 % N))
  else a / 2 % N

section Geometry

variable {N M : ℕ} {σ : ℕ → ℕ} {mem : ℕ → ℕ → Bool} {einv : ℕ → ℕ}

/-- Slots are arcs of the family. -/
private theorem slot_lt (hN : 0 < N) (hM : 0 < M) (hinv : ∀ j < N, einv j < N) {p j : ℕ}
    (hj : j < N) : slot N M mem einv p j < 2 * N * M := by
  have hkN : ∀ k, k < M → 2 * (k * N + j) + 1 < 2 * N * M := by
    intro k hk
    have : (k + 1) * N ≤ M * N := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at this
    rw [Nat.mul_assoc, Nat.mul_comm N M]
    omega
  have hend : 2 * einv j < 2 * N * M := by
    have := hinv j hj
    have : N ≤ N * M := Nat.le_mul_of_pos_right _ hM
    rw [Nat.mul_assoc]; omega
  unfold slot
  split
  · rename_i hp
    have hk : p / (2 * N + 1) < M := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hp
    unfold slotKT
    split
    · have := hkN _ hk; omega
    · split
      · exact hkN _ hk
      · split
        · have := hkN _ (by assumption); omega
        · exact hend
  · exact hend

private theorem blk_succ (B k : ℕ) : (k + 1) * B = k * B + B := Nat.succ_mul k B

private theorem blk_le {B M k : ℕ} (hk : k < M) : k * B + B ≤ M * B := by
  have : (k + 1) * B ≤ M * B := Nat.mul_le_mul_right _ hk
  rwa [Nat.succ_mul] at this

private theorem blk_pred {B k : ℕ} (hk : k ≠ 0) : (k - 1) * B + B = k * B := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Nat.succ_mul]

/-- Each slot of a lane at a point is an arc through that point. -/
private theorem slot_cover (hM : 0 < M) (hinv : ∀ j < N, einv j < N)
    (hσinv : ∀ j < N, σ (einv j) = j) {p j : ℕ} (hp : p < M * (2 * N + 1) + 1) (hj : j < N) :
    OnArc (arcAt N M σ mem (slot N M mem einv p j)) p := by
  have hev := ev_le mem
  have hwrap : ∀ b < N, ∀ q, OnArc (arcAt N M σ mem (2 * b)) q ↔
      (M - 1) * (2 * N + 1) + N + 2 + σ b ≤ q ∨ q ≤ ev mem 0 b := by
    intro b hb q
    have h2 : 2 * b = 2 * (0 * N + b) := by simp
    rw [h2, arcAt_even hb, arcA, ite_eq_left rfl, onArc_of_lt (by have := hev 0 b; omega)]
  have hlast : (M - 1) * (2 * N + 1) + (2 * N + 1) = M * (2 * N + 1) := blk_pred (by omega)
  by_cases hpl : p < M * (2 * N + 1)
  · obtain ⟨k, t, hk, ht, rfl⟩ := blk_cases hpl
    rw [slot_blk hk ht]
    unfold slotKT
    split_ifs with h1 h2 h3
    · rw [arcAt_even hj, arcA]
      split_ifs with hk0
      · subst hk0
        rw [onArc_of_lt (by have := hev 0 j; omega)]
        right; simp only [Nat.zero_mul, Nat.zero_add]; exact h1
      · have := blk_pred (B := 2 * N + 1) hk0
        rw [onArc_of_le (by omega)]
        omega
    · rw [arcAt_odd hj, arcC, onArc_of_le (by omega)]
      omega
    · rw [arcAt_even hj, arcA, ite_eq_right (by omega), Nat.add_sub_cancel,
        onArc_of_le (by have := blk_succ (2 * N + 1) k; omega)]
      have := blk_succ (2 * N + 1) k
      omega
    · rw [hwrap _ (hinv j hj), hσinv j hj]
      left
      have : k = M - 1 := by omega
      subst this
      omega
  · rw [show p = M * (2 * N + 1) by omega, slot_end, hwrap _ (hinv j hj), hσinv j hj]
    left
    omega

/-- The lane of a slot at its point is the slot's lane. -/
private theorem lane_slot (hM : 0 < M) (hinv : ∀ j < N, einv j < N)
    (hσinv : ∀ j < N, σ (einv j) = j) {p j : ℕ} (hp : p < M * (2 * N + 1) + 1) (hj : j < N) :
    laneAt N σ mem (slot N M mem einv p j) p = j := by
  have hev := ev_le mem
  have hwrap : ∀ b < N, ∀ q, ev mem 0 b < q → laneAt N σ mem (2 * b) q = σ b := by
    intro b hb q hq
    have h2 : 2 * b = 2 * (0 * N + b) := by simp
    obtain ⟨h0, h1, h3⟩ := idx_even (k := 0) hb
    rw [h2, laneAt, ite_eq_left ⟨h0, h1⟩, h3, ite_eq_right (by omega)]
  by_cases hpl : p < M * (2 * N + 1)
  · obtain ⟨k, t, hk, ht, rfl⟩ := blk_cases hpl
    rw [slot_blk hk ht]
    unfold slotKT
    split_ifs with h1 h2 h3
    · obtain ⟨h0, h4, h5⟩ := idx_even (k := k) hj
      unfold laneAt
      rw [h4, h5]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left ⟨h0, rfl⟩, ite_eq_left (by simpa using h1)]
      · rw [ite_eq_right (fun h => hk0 h.2)]
    · obtain ⟨h0, h4, h5⟩ := idx_odd (k := k) hj
      unfold laneAt
      rw [ite_eq_right (by omega), h5]
    · obtain ⟨h0, h4, h5⟩ := idx_even (k := k + 1) hj
      unfold laneAt
      rw [ite_eq_right (by omega), h5]
    · rw [hwrap _ (hinv j hj) _ (by have := hev 0 (einv j); have := hinv j hj; omega), hσinv j hj]
  · rw [show p = M * (2 * N + 1) by omega, slot_end,
      hwrap _ (hinv j hj) _ (by
        have := hev 0 (einv j); have := hinv j hj
        have : 2 * N + 1 ≤ M * (2 * N + 1) := Nat.le_mul_of_pos_left _ hM
        omega), hσinv j hj]

/-- An arc through a point is the slot of its lane there. -/
private theorem cover_slot (hN : 0 < N) (hM : 0 < M) (hσlt : ∀ j < N, σ j < N)
    (hinvσ : ∀ j < N, einv (σ j) = j) {a p : ℕ} (ha : a < 2 * N * M)
    (hp : p < M * (2 * N + 1) + 1) (hc : OnArc (arcAt N M σ mem a) p) :
    a = slot N M mem einv p (laneAt N σ mem a p) := by
  have hev := ev_le mem
  obtain ⟨hk, hj, hdec⟩ := idx_decomp hN ha
  generalize hkd : a / 2 / N = k at hk hdec
  generalize hjd : a / 2 % N = j at hj hdec
  have hlast : (M - 1) * (2 * N + 1) + (2 * N + 1) = M * (2 * N + 1) := blk_pred (by omega)
  have hkB := blk_le (B := 2 * N + 1) hk
  rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
  · obtain rfl : a = 2 * (k * N + j) := by omega
    obtain ⟨h0, h1, h2⟩ := idx_even (k := k) hj
    rw [arcAt_even hj, arcA] at hc
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left rfl, onArc_of_lt (by have := hev 0 j; omega)] at hc
      have hlane : laneAt N σ mem (2 * (0 * N + j)) p = if p ≤ ev mem 0 j then j else σ j := by
        rw [laneAt, ite_eq_left ⟨h0, h1⟩, h2]
      by_cases hpe : p ≤ ev mem 0 j
      · rw [hlane, ite_eq_left hpe]
        have hp0 : p = 0 * (2 * N + 1) + p := by simp
        rw [hp0, slot_blk hM (by have := hev 0 j; omega), slotKT,
          ite_eq_left (by simpa using hpe)]
      · rw [hlane, ite_eq_right hpe]
        have hS := hc.resolve_right hpe
        have hσj := hσlt j hj
        by_cases hpl : p < M * (2 * N + 1)
        · have ht : p - (M - 1) * (2 * N + 1) < 2 * N + 1 := by omega
          have hp1 : p = (M - 1) * (2 * N + 1) + (p - (M - 1) * (2 * N + 1)) := by omega
          rw [hp1, slot_blk (by omega) ht, slotKT,
            ite_eq_right (by have := hev (M - 1) (σ j); omega),
            ite_eq_right (by omega), ite_eq_right (by omega), hinvσ j hj]
          simp
        · rw [show p = M * (2 * N + 1) by omega, slot_end, hinvσ j hj]
          simp
    · rw [ite_eq_right hk0, onArc_of_le (by have := blk_pred (B := 2 * N + 1) hk0; omega)] at hc
      have hlane : laneAt N σ mem (2 * (k * N + j)) p = j := by
        rw [laneAt, ite_eq_right (fun h => hk0 (h1 ▸ h.2)), h2]
      rw [hlane]
      have hkp := blk_pred (B := 2 * N + 1) hk0
      by_cases hpk : p < k * (2 * N + 1)
      · have ht : p - (k - 1) * (2 * N + 1) < 2 * N + 1 := by omega
        have hp1 : p = (k - 1) * (2 * N + 1) + (p - (k - 1) * (2 * N + 1)) := by omega
        rw [hp1, slot_blk (by omega) ht, slotKT, ite_eq_right (by have := hev (k - 1) j; omega),
          ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]
      · have ht : p - k * (2 * N + 1) < 2 * N + 1 := by have := hev k j; omega
        have hp1 : p = k * (2 * N + 1) + (p - k * (2 * N + 1)) := by omega
        rw [hp1, slot_blk hk ht, slotKT, ite_eq_left (by omega)]
  · obtain rfl : a = 2 * (k * N + j) + 1 := by omega
    obtain ⟨h0, h1, h2⟩ := idx_odd (k := k) hj
    rw [arcAt_odd hj, arcC, onArc_of_le (by have := hev k j; omega)] at hc
    have hlane : laneAt N σ mem (2 * (k * N + j) + 1) p = j := by
      rw [laneAt, ite_eq_right (by omega), h2]
    rw [hlane]
    have ht : p - k * (2 * N + 1) < 2 * N + 1 := by omega
    have hp1 : p = k * (2 * N + 1) + (p - k * (2 * N + 1)) := by omega
    rw [hp1, slot_blk hk ht, slotKT, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- A lane keeps its slot across a boundary where it has no event. -/
private theorem slot_succ (hN : 0 < N) {p j : ℕ} (hp : p < M * (2 * N + 1)) (hj : j < N)
    (hno : ¬(p % (2 * N + 1) = ev mem (p / (2 * N + 1)) j ∨ p % (2 * N + 1) = N + 1 + j)) :
    slot N M mem einv (p + 1) j = slot N M mem einv p j := by
  have hev := ev_le mem
  obtain ⟨k, t, hk, ht, rfl⟩ := blk_cases hp
  rw [blk_div ht, blk_mod ht] at hno
  rw [slot_blk hk ht]
  by_cases ht1 : t + 1 < 2 * N + 1
  · rw [Nat.add_assoc, slot_blk hk ht1]
    unfold slotKT
    have := hev k j
    split_ifs <;> omega
  · have htN : t = 2 * N := by omega
    have hkB := blk_succ (2 * N + 1) k
    by_cases hk1 : k + 1 < M
    · rw [show k * (2 * N + 1) + t + 1 = (k + 1) * (2 * N + 1) + 0 by omega,
        slot_blk hk1 (by omega), slotKT, ite_eq_left (Nat.zero_le _), slotKT,
        ite_eq_right (by have := hev k j; omega), ite_eq_right (by omega), ite_eq_left hk1]
    · have hkM : k + 1 = M := by omega
      rw [show k * (2 * N + 1) + t + 1 = M * (2 * N + 1) by rw [← hkM]; omega, slot_end, slotKT,
        ite_eq_right (by have := hev k j; omega), ite_eq_right (by omega), ite_eq_right hk1]

private theorem slot_zero (hM : 0 < M) (x : ℕ) : slot N M mem einv 0 x = 2 * x := by
  rw [show (0 : ℕ) = 0 * (2 * N + 1) + 0 by simp, slot_blk hM (by omega), slotKT,
    ite_eq_left (Nat.zero_le _)]
  simp

end Geometry

/-! #### Colorings of the relay family are routings -/

private theorem relayInst_len (N M : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) :
    (relayInst N M σ mem).2.1.length = 2 * N * M := by
  simp [relayInst]

private theorem relayInst_get {N M : ℕ} {σ : ℕ → ℕ} {mem : ℕ → ℕ → Bool}
    (a : Fin (relayInst N M σ mem).2.1.length) :
    (relayInst N M σ mem).2.1[a] = arcAt N M σ mem a := by
  obtain ⟨a, ha⟩ := a
  have ha' : a < ((List.range (2 * N * M)).map (arcAt N M σ mem)).length := ha
  change ((List.range (2 * N * M)).map (arcAt N M σ mem))[a]'ha' = arcAt N M σ mem a
  simp

/-- Applying the first `k` factors, as one permutation. -/
private def prefixPerm {N M : ℕ} (τ : Fin M → Equiv.Perm (Fin N)) (k : ℕ) : Equiv.Perm (Fin N) :=
  ((List.ofFn τ).take k).foldl (fun acc s => acc.trans s) 1

private theorem foldl_trans_apply {N : ℕ} (l : List (Equiv.Perm (Fin N))) (q : Equiv.Perm (Fin N))
    (x : Fin N) : (l.foldl (fun acc s => acc.trans s) q) x = l.foldl (fun y s => s y) (q x) := by
  induction l generalizing q with
  | nil => rfl
  | cons s l ih => exact ih (q.trans s)

private theorem take_succ_ofFn {α : Type} {M : ℕ} (τ : Fin M → α) {k : ℕ} (hk : k < M) :
    (List.ofFn τ).take (k + 1) = (List.ofFn τ).take k ++ [τ ⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn]
  simp [hk]

private theorem prefixPerm_succ {N M : ℕ} (τ : Fin M → Equiv.Perm (Fin N)) {k : ℕ} (hk : k < M) :
    prefixPerm τ (k + 1) = (prefixPerm τ k).trans (τ ⟨k, hk⟩) := by
  rw [prefixPerm, take_succ_ofFn τ hk, List.foldl_append]
  rfl

private theorem prefixPerm_full {N M : ℕ} (τ : Fin M → Equiv.Perm (Fin N)) (x : Fin N) :
    prefixPerm τ M x = (List.ofFn τ).foldl (fun y s => s y) x := by
  rw [prefixPerm, List.take_of_length_le (by simp), foldl_trans_apply]
  rfl

private theorem relay_iff {N M : ℕ} {σ : ℕ → ℕ} {mem : ℕ → ℕ → Bool} (hN : 0 < N) (hM : 0 < M)
    (e : Equiv.Perm (Fin N)) (he : ∀ b : Fin N, σ b = e b) :
    CircularArcColoringFeasible (relayInst N M σ mem) ↔
      ∃ τ : Fin M → Equiv.Perm (Fin N), (∀ (k : Fin M) (x : Fin N), mem x k = false → τ k x = x) ∧
        ∀ x : Fin N, (List.ofFn τ).foldl (fun y s => s y) x = e x := by
  classical
  let einv : ℕ → ℕ := fun j => if h : j < N then (e.symm ⟨j, h⟩ : ℕ) else 0
  have heinv : ∀ (j : ℕ) (hj : j < N), einv j = e.symm ⟨j, hj⟩ := fun j hj => by
    simp only [einv, dite_eq_left hj]
  have hinv : ∀ j < N, einv j < N := fun j hj => by rw [heinv j hj]; exact Fin.isLt _
  have hσinv : ∀ j < N, σ (einv j) = j := fun j hj => by
    rw [heinv j hj, he]; simp
  have hσlt : ∀ j < N, σ j < N := fun j hj => by
    have := he ⟨j, hj⟩; simp only at this; rw [this]; exact Fin.isLt _
  have hinvσ : ∀ j < N, einv (σ j) = j := fun j hj => by
    rw [heinv _ (hσlt j hj)]
    have : (⟨σ j, hσlt j hj⟩ : Fin N) = e ⟨j, hj⟩ := Fin.ext (he ⟨j, hj⟩)
    rw [this]; simp
  have hev := ev_le mem
  have hlen := relayInst_len N M σ mem
  have hB : 0 < 2 * N + 1 := by omega
  have hlast : (M - 1) * (2 * N + 1) + (2 * N + 1) = M * (2 * N + 1) := blk_pred (by omega)
  constructor
  · rintro ⟨f, hf⟩
    let c : ℕ → Fin N → Fin N := fun p j =>
      f ⟨slot N M mem einv p j, hlen ▸ slot_lt hN hM hinv j.isLt⟩
    have hc : ∀ p (j : Fin N),
        c p j = f ⟨slot N M mem einv p j, hlen ▸ slot_lt hN hM hinv j.isLt⟩ := fun _ _ => rfl
    have hcongr : ∀ p q (j i : Fin N), slot N M mem einv p j = slot N M mem einv q i →
        c p j = c q i := by
      intro p q j i h
      simp only [hc]
      congr 1
      exact Fin.ext h
    have hinj : ∀ p, p < M * (2 * N + 1) + 1 → Function.Injective (c p) := by
      intro p hp j j' hjj'
      by_contra hne
      have hsl : slot N M mem einv p j ≠ slot N M mem einv p j' := by
        intro h
        apply hne
        apply Fin.ext
        have h1 := lane_slot (σ := σ) (mem := mem) hM hinv hσinv hp j.isLt
        have h2 := lane_slot (σ := σ) (mem := mem) hM hinv hσinv hp j'.isLt
        rw [h] at h1
        omega
      refine hf ⟨_, hlen ▸ slot_lt hN hM hinv j.isLt⟩ ⟨_, hlen ▸ slot_lt hN hM hinv j'.isLt⟩
        (fun h => hsl (congrArg Fin.val h)) ⟨p, hp, ?_, ?_⟩ hjj'
      · rw [relayInst_get]; exact slot_cover hM hinv hσinv hp j.isLt
      · rw [relayInst_get]; exact slot_cover hM hinv hσinv hp j'.isLt
    have hrelay : ∀ p, p + 1 < M * (2 * N + 1) + 1 → ∀ j0 : Fin N,
        (∀ i : Fin N, i ≠ j0 → slot N M mem einv (p + 1) i = slot N M mem einv p i) →
          c (p + 1) = c p := by
      intro p hp j0 hs
      have hi1 := hinj (p + 1) hp
      have hi0 := hinj p (by omega)
      funext i
      by_cases hij : i = j0
      · subst hij
        obtain ⟨i', hi'⟩ := (Finite.injective_iff_bijective.mp hi0).2 (c (p + 1) i)
        by_cases hii : i' = i
        · rw [← hi', hii]
        · exfalso
          apply hii
          apply hi1
          rw [← hi', hcongr _ _ _ _ (hs i' hii)]
      · exact hcongr _ _ _ _ (hs i hij)
    have hblock : ∀ k < M, ∀ t, 1 ≤ t → t ≤ 2 * N →
        c (k * (2 * N + 1) + t + 1) = c (k * (2 * N + 1) + t) := by
      intro k hk t ht1 ht2
      have hkB := blk_le (B := 2 * N + 1) hk
      let j0 : Fin N := ⟨if t ≤ N then t - 1 else t - N - 1, by split <;> omega⟩
      refine hrelay _ (by omega) j0 fun i hi => ?_
      refine slot_succ hN (blk_lt hk (by omega)) i.isLt ?_
      rw [blk_div (by omega), blk_mod (by omega)]
      rintro (h | h)
      · apply hi
        apply Fin.ext
        have : ev mem k i ≠ 0 := by omega
        have hev' : ev mem k i = i + 1 := by
          unfold ev at this ⊢; split <;> simp_all
        simp only [j0]
        split <;> omega
      · apply hi
        apply Fin.ext
        simp only [j0]
        split <;> omega
    have hchain : ∀ k < M, ∀ t, 1 ≤ t → t ≤ 2 * N + 1 →
        c (k * (2 * N + 1) + t) = c (k * (2 * N + 1) + 1) := by
      intro k hk t ht1 ht2
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · rfl
        · rw [← Nat.add_assoc, hblock k hk t htp (by omega), ih htp (by omega)]
    have hstep : ∀ k < M, c ((k + 1) * (2 * N + 1)) = c (k * (2 * N + 1) + 1) := by
      intro k hk
      rw [blk_succ]
      exact hchain k hk _ (by omega) le_rfl
    have hreal : ∀ k < M, ∀ x : Fin N, mem x k = false →
        c (k * (2 * N + 1) + 1) x = c (k * (2 * N + 1)) x := by
      intro k hk x hx
      apply hcongr
      have hkB := blk_le (B := 2 * N + 1) hk
      refine slot_succ hN (by omega) x.isLt ?_
      have h0 : k * (2 * N + 1) = k * (2 * N + 1) + 0 := by simp
      rw [h0, blk_div hB, blk_mod hB]
      have : ev mem k x = x + 1 := by simp [ev, hx]
      omega
    have hbij : ∀ p (hp : p < M * (2 * N + 1) + 1), Function.Bijective (c p) :=
      fun p hp => Finite.injective_iff_bijective.mp (hinj p hp)
    let E : (p : ℕ) → p < M * (2 * N + 1) + 1 → Equiv.Perm (Fin N) :=
      fun p hp => Equiv.ofBijective (c p) (hbij p hp)
    have hE : ∀ p hp (x : Fin N), E p hp x = c p x := fun _ _ _ => rfl
    have hcE : ∀ p hp (y : Fin N), c p ((E p hp).symm y) = y :=
      fun p hp y => (E p hp).apply_symm_apply y
    have hEsymm : ∀ p q hp hq (y : Fin N), c p = c q → (E p hp).symm y = (E q hq).symm y := by
      intro p q hp hq y h
      apply (E q hq).injective
      rw [Equiv.apply_symm_apply, hE q hq, ← h, ← hE p hp, Equiv.apply_symm_apply]
    have hkp : ∀ k, k ≤ M → k * (2 * N + 1) < M * (2 * N + 1) + 1 := fun k hk => by
      have := Nat.mul_le_mul_right (2 * N + 1) hk; omega
    let τ : Fin M → Equiv.Perm (Fin N) := fun k =>
      (E ((k : ℕ) * (2 * N + 1)) (hkp k k.2.le)).trans
        (E ((k : ℕ) * (2 * N + 1) + 1) (by have := blk_le (B := 2 * N + 1) k.2; omega)).symm
    refine ⟨τ, fun k x hx => ?_, fun x => ?_⟩
    · simp only [τ, Equiv.trans_apply]
      rw [Equiv.symm_apply_eq]
      exact (hreal k k.2 x hx).symm
    · have hpre : ∀ k (hk : k ≤ M), ((List.ofFn τ).take k).foldl (fun y s => s y) x =
          (E (k * (2 * N + 1)) (hkp k hk)).symm (c 0 x) := by
        intro k hk
        induction k with
        | zero =>
          simp only [List.take_zero, List.foldl_nil]
          rw [Equiv.eq_symm_apply, hE _ (hkp 0 (Nat.zero_le _))]
          simp
        | succ k ih =>
          rw [take_succ_ofFn τ (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih (by omega)]
          simp only [τ, Equiv.trans_apply, hE]
          rw [hcE _ (hkp k (by omega))]
          refine hEsymm _ _ (by have := blk_le (B := 2 * N + 1) (show k < M by omega); omega)
            (hkp (k + 1) hk) _ ?_
          exact (hstep k (by omega)).symm
      have hfull := hpre M le_rfl
      rw [List.take_of_length_le (by simp)] at hfull
      rw [hfull, Equiv.symm_apply_eq]
      change c 0 x = c (M * (2 * N + 1)) (e x)
      simp only [hc]
      congr 1
      apply Fin.ext
      simp only
      rw [slot_end, slot_zero hM, heinv _ (Fin.isLt _)]
      simp
  · rintro ⟨τ, hfix, hfold⟩
    let tok : ℕ → Fin N → Fin N := fun k j => (prefixPerm τ k).symm j
    have htok0 : ∀ j, tok 0 j = j := fun j => rfl
    have htokM : ∀ j : Fin N, tok M (e j) = j := fun j => by
      have : prefixPerm τ M = e := Equiv.ext fun x => by rw [prefixPerm_full, hfold]
      simp [tok, this]
    have htoks : ∀ k (hk : k < M) (j : Fin N), mem j k = false → tok (k + 1) j = tok k j := by
      intro k hk j hj
      simp only [tok, prefixPerm_succ τ hk, Equiv.symm_trans_apply]
      rw [show (τ ⟨k, hk⟩).symm j = j by rw [Equiv.symm_apply_eq, hfix _ _ hj]]
    let fF : Fin (2 * N * M) → Fin N := fun a =>
      if a.val % 2 = 0 then
        (if a.val / 2 / N = 0 then ⟨a.val / 2 % N, Nat.mod_lt _ hN⟩
          else tok (a.val / 2 / N) ⟨a.val / 2 % N, Nat.mod_lt _ hN⟩)
      else tok (a.val / 2 / N + 1) ⟨a.val / 2 % N, Nat.mod_lt _ hN⟩
    let time : ℕ → ℕ := fun p =>
      if p < M * (2 * N + 1) then p / (2 * N + 1) + (if p % (2 * N + 1) = 0 then 0 else 1)
      else M
    have htime : ∀ p k t, k < M → t < 2 * N + 1 → p = k * (2 * N + 1) + t →
        time p = k + (if t = 0 then 0 else 1) := by
      intro p k t hk ht hp
      subst hp
      simp only [time, ite_eq_left (blk_lt hk ht), blk_div ht, blk_mod ht]
    have hlaneLt : ∀ a p, a < 2 * N * M → laneAt N σ mem a p < N := by
      intro a p ha
      unfold laneAt
      split_ifs
      · exact Nat.mod_lt _ hN
      · exact hσlt _ (Nat.mod_lt _ hN)
      · exact Nat.mod_lt _ hN
    -- The color of an arc is the token on its lane at each of its points.
    have hcol : ∀ (a : Fin (2 * N * M)) p, p < M * (2 * N + 1) + 1 →
        OnArc (arcAt N M σ mem a) p →
          fF a = tok (time p) ⟨laneAt N σ mem a p, hlaneLt a p a.isLt⟩ := by
      intro ⟨a, ha⟩ p hp hc
      obtain ⟨hk, hj, hdec⟩ := idx_decomp hN ha
      generalize hkd : a / 2 / N = k at hk hdec
      generalize hjd : a / 2 % N = j at hj hdec
      have hkB := blk_le (B := 2 * N + 1) hk
      rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
      · obtain rfl : a = 2 * (k * N + j) := by omega
        obtain ⟨h0, h1, h2⟩ := idx_even (k := k) hj
        rw [arcAt_even hj, arcA] at hc
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_left rfl, onArc_of_lt (by have := hev 0 j; omega)] at hc
          have hf : fF ⟨2 * (0 * N + j), ha⟩ = ⟨j, hj⟩ := by
            simp only [fF, h0, h1, h2, ite_true]
          rw [hf]
          by_cases hpe : p ≤ ev mem 0 j
          · have hl : laneAt N σ mem (2 * (0 * N + j)) p = j := by
              rw [laneAt, ite_eq_left ⟨h0, h1⟩, h2, ite_eq_left hpe]
            simp only [hl]
            have ht := htime p 0 p hM (by have := hev 0 j; omega) (by simp)
            rw [ht]
            split_ifs with hp0
            · exact (htok0 _).symm
            · rw [htoks 0 hM ⟨j, hj⟩ (by
                have : ev mem 0 j ≠ 0 := by omega
                simpa [ev] using this), htok0]
          · have hl : laneAt N σ mem (2 * (0 * N + j)) p = σ j := by
              rw [laneAt, ite_eq_left ⟨h0, h1⟩, h2, ite_eq_right hpe]
            simp only [hl]
            have hS := hc.resolve_right hpe
            have htM : time p = M := by
              by_cases hpl : p < M * (2 * N + 1)
              · have ht : p - (M - 1) * (2 * N + 1) < 2 * N + 1 := by omega
                have hp1 : p = (M - 1) * (2 * N + 1) + (p - (M - 1) * (2 * N + 1)) := by omega
                rw [htime _ _ _ (by omega) ht hp1, ite_eq_right (by omega)]
                omega
              · simp only [time, ite_eq_right hpl]
            rw [htM]
            have : (⟨σ j, hσlt j hj⟩ : Fin N) = e ⟨j, hj⟩ := Fin.ext (he ⟨j, hj⟩)
            rw [this, htokM]
        · rw [ite_eq_right hk0, onArc_of_le (by have := blk_pred (B := 2 * N + 1) hk0; omega)]
            at hc
          have hf : fF ⟨2 * (k * N + j), ha⟩ = tok k ⟨j, hj⟩ := by
            simp only [fF, h0, h1, h2, ite_true, ite_eq_right hk0]
          rw [hf]
          have hl : laneAt N σ mem (2 * (k * N + j)) p = j := by
            rw [laneAt, ite_eq_right (fun h => hk0 (h1 ▸ h.2)), h2]
          simp only [hl]
          have hkp' := blk_pred (B := 2 * N + 1) hk0
          by_cases hpk : p < k * (2 * N + 1)
          · have ht : p - (k - 1) * (2 * N + 1) < 2 * N + 1 := by omega
            have hp1 : p = (k - 1) * (2 * N + 1) + (p - (k - 1) * (2 * N + 1)) := by omega
            rw [htime _ _ _ (by omega) ht hp1, ite_eq_right (by omega),
              Nat.sub_add_cancel (by omega)]
          · have ht : p - k * (2 * N + 1) < 2 * N + 1 := by have := hev k j; omega
            have hp1 : p = k * (2 * N + 1) + (p - k * (2 * N + 1)) := by omega
            rw [htime _ _ _ hk ht hp1]
            split_ifs with ht0
            · simp
            · rw [htoks k hk ⟨j, hj⟩ (by
                have : ev mem k j ≠ 0 := by omega
                simpa [ev] using this)]
      · obtain rfl : a = 2 * (k * N + j) + 1 := by omega
        obtain ⟨h0, h1, h2⟩ := idx_odd (k := k) hj
        rw [arcAt_odd hj, arcC, onArc_of_le (by have := hev k j; omega)] at hc
        have hf : fF ⟨2 * (k * N + j) + 1, ha⟩ = tok (k + 1) ⟨j, hj⟩ := by
          simp only [fF, h0, h1, h2]
          simp
        rw [hf]
        have hl : laneAt N σ mem (2 * (k * N + j) + 1) p = j := by
          rw [laneAt, ite_eq_right (by omega), h2]
        simp only [hl]
        have ht : p - k * (2 * N + 1) < 2 * N + 1 := by omega
        have hp1 : p = k * (2 * N + 1) + (p - k * (2 * N + 1)) := by omega
        rw [htime _ _ _ hk ht hp1, ite_eq_right (by omega)]
    refine ⟨fun a => fF ⟨a.val, hlen ▸ a.isLt⟩, fun a b hab ⟨p, hp, ha, hb⟩ => ?_⟩
    rw [relayInst_get] at ha hb
    have hal : a.val < 2 * N * M := hlen ▸ a.isLt
    have hbl : b.val < 2 * N * M := hlen ▸ b.isLt
    change (fF ⟨a.val, hal⟩ : Fin N) ≠ fF ⟨b.val, hbl⟩
    rw [hcol ⟨a, hal⟩ p hp ha, hcol ⟨b, hbl⟩ p hp hb]
    intro h
    have hlane := congrArg Fin.val ((prefixPerm τ (time p)).symm.injective h)
    simp only at hlane
    apply hab
    apply Fin.ext
    rw [cover_slot hN hM hσlt hinvσ hal hp ha, cover_slot hN hM hσlt hinvσ hbl hp hb, hlane]

private theorem relay_wellFormed {N M : ℕ} {σ : ℕ → ℕ} {mem : ℕ → ℕ → Bool} (hN : 0 < N)
    (hM : 0 < M) (hσlt : ∀ j < N, σ j < N) : WellFormed (relayInst N M σ mem) := by
  have hev := ev_le mem
  refine ⟨fun arc harc => ?_, hN, ?_⟩
  · simp only [relayInst, List.mem_map, List.mem_range] at harc
    obtain ⟨a, ha, rfl⟩ := harc
    obtain ⟨hk, hj, hdec⟩ := idx_decomp hN ha
    generalize hkd : a / 2 / N = k at hk hdec
    generalize hjd : a / 2 % N = j at hj hdec
    have hkB := blk_le (B := 2 * N + 1) hk
    have hlast : (M - 1) * (2 * N + 1) + (2 * N + 1) = M * (2 * N + 1) := blk_pred (by omega)
    simp only [relayInst]
    rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
    · obtain rfl : a = 2 * (k * N + j) := by omega
      rw [arcAt_even hj, arcA]
      split_ifs with hk0
      · have := hσlt j hj; have := hev 0 j
        constructor <;> omega
      · have := blk_pred (B := 2 * N + 1) hk0; have := hev k j
        constructor <;> omega
    · obtain rfl : a = 2 * (k * N + j) + 1 := by omega
      rw [arcAt_odd hj, arcC]
      have := hev k j
      constructor <;> omega
  · simp only [relayInst, List.length_map, List.length_range]
    have : N ≤ N * M := Nat.le_mul_of_pos_right _ hM
    rw [Nat.mul_assoc]; omega

/-- The permutation that a well-formed PERMUTATION GENERATION instance lists. -/
private theorem wppsg_perm {i : PermutationGenerationInstance}
    (hw : PermutationGeneration.WellFormed i) :
    ∃ e : Equiv.Perm (Fin i.1.length), ∀ b : Fin i.1.length, i.1.getD b 0 = e b := by
  have hnd : i.1.Nodup := hw.2.1.nodup_iff.mpr List.nodup_range
  have hlt : ∀ b : Fin i.1.length, i.1[b] < i.1.length := fun b =>
    List.mem_range.mp (hw.2.1.mem_iff.mp (List.getElem_mem _))
  let g : Fin i.1.length → Fin i.1.length := fun b => ⟨i.1[b], hlt b⟩
  have hg : Function.Injective g := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val h))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun b => ?_⟩
  rw [List.getD_eq_getElem _ _ b.isLt]
  rfl

/-- The relay family of a well-formed PERMUTATION GENERATION instance is `K`-colorable exactly
when the instance is a yes-instance. -/
private theorem wppsg_iff {i : PermutationGenerationInstance}
    (hw : PermutationGeneration.WellFormed i) :
    PermutationGenerationFeasible i ↔ CircularArcColoringFeasible
      (relayInst i.1.length i.2.length (fun b => i.1.getD b 0)
        (fun j k => decide (j ∈ i.2.getD k []))) := by
  obtain ⟨e, he⟩ := wppsg_perm hw
  rw [relay_iff hw.1 hw.2.2.1 e he]
  have hmem : ∀ (k : Fin i.2.length) (x : ℕ),
      decide (x ∈ i.2.getD k []) = false ↔ x ∉ i.2.get k := by
    intro k x
    rw [List.getD_eq_getElem _ _ k.isLt]
    simp
  constructor
  · rintro ⟨τ, hfix, hfold⟩
    exact ⟨τ, fun k x hx => hfix k x ((hmem k x).mp hx), fun x => Fin.ext (by rw [hfold, he])⟩
  · rintro ⟨τ, hfix, hfold⟩
    exact ⟨τ, fun k x hx => hfix k x ((hmem k x).mpr hx), fun x => by rw [hfold, he]⟩

/-! ### Unary counts -/

private theorem pc_comp {a : List Bool → ℕ} {g : List Bool → List Bool} (ha : PolyCount a)
    (hg : IsPolyTime g) : PolyCount (fun s => a (g s)) := hg.comp ha

private theorem pc_sub {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x - b x) := by
  have h := polyCountIterate polyTail (fun u => by simp) hb ha
  change IsPolyTime fun x => List.replicate (a x - b x) false
  simpa only [List.tail_iterate, List.drop_replicate] using h

private theorem pc_ite {c : List Bool → Bool} {a b : List Bool → ℕ} (hc : IsPolyTime c)
    (ha : PolyCount a) (hb : PolyCount b) : PolyCount (fun x => if c x then a x else b x) := by
  have h := polyIte hc ha hb
  change IsPolyTime fun x => List.replicate (if c x then a x else b x) false
  convert h using 2 with x
  split <;> rfl

private theorem pc_iteP {c : List Bool → Prop} [DecidablePred c] {a b : List Bool → ℕ}
    (hc : IsPolyTime fun s => decide (c s)) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => if c x then a x else b x) := by
  have h := pc_ite hc ha hb
  simpa only [decide_eq_true_eq] using h

private theorem pc_lt {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun x => decide (a x < b x) := by
  have h := PolyCount.le (ha.add (PolyCount.const 1)) hb
  simpa only [Nat.lt_iff_add_one_le] using h

private theorem flatMap_range_lt (a q : ℕ) :
    (List.range a).flatMap (fun t => if t < q then [false] else []) =
      List.replicate (min a q) false := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : a < q
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), List.replicate_succ']
      simp [h]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      simp [h]

private theorem pc_div {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x / b x) := by
  have hi : PolyCount (fun s => (firstFrame s).length) := PolyCount.length polyFirstFrame
  have ha' := pc_comp ha polyAfterFrame
  have hb' := pc_comp hb polyAfterFrame
  have hcond := combine Bool.and (pc_lt (PolyCount.const 0) hb')
    (PolyCount.le (PolyCount.mul (hi.add (PolyCount.const 1)) hb') ha')
  have h := polyFlatMapRange (n := a)
    (f := fun x t => if (decide (0 < b x) && decide ((t + 1) * b x ≤ a x)) then [false] else [])
    ha (polyIte hcond (polyConst [false]) (polyConst []))
  change IsPolyTime fun x => List.replicate (a x / b x) false
  convert h using 2 with x
  have hf : ∀ t, (if (decide (0 < b x) && decide ((t + 1) * b x ≤ a x)) then [false] else []) =
      (if t < a x / b x then [false] else []) := by
    intro t
    rcases Nat.eq_zero_or_pos (b x) with h0 | hpos
    · simp [h0]
    · have : (t + 1) * b x ≤ a x ↔ t < a x / b x := by
        rw [← Nat.le_div_iff_mul_le hpos]; omega
      simp [hpos, this]
  simp only [hf, flatMap_range_lt]
  rw [Nat.min_eq_right (Nat.div_le_self _ _)]

private theorem pc_mod {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x % b x) := by
  simpa only [← Nat.mod_eq_sub_mul_div] using pc_sub ha (PolyCount.mul hb (pc_div ha hb))

private theorem pc_cmul (c : ℕ) {a : List Bool → ℕ} (ha : PolyCount a) :
    PolyCount (fun x => c * a x) := PolyCount.mul (PolyCount.const c) ha

/-! ### Reading the edge list -/

private theorem poly_unTail : IsPolyTime unTail := polyScan _ _ _
private theorem poly_unN : IsPolyTime unN := polyScan _ _ _
private theorem poly_unM : IsPolyTime unM := poly_unTail.comp (polyScan _ _ _)

private theorem unTail_eq (q : Bool) (u : List Bool) :
    scan (fun (q b : Bool) => if q then (true, [b]) else if b then (false, []) else (true, []))
      (fun _ => []) q u = if q then u else (u.dropWhile id).drop 1 := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons b u ih => cases q <;> cases b <;> simp [scan, ih]

private theorem unTail_length (u : List Bool) : (unTail u).length ≤ u.length := by
  have h : unTail u = (u.dropWhile id).drop 1 := unTail_eq false u
  rw [h, List.length_drop]
  have := (List.dropWhile_suffix id (l := u)).length_le
  omega

private theorem unTail_unary (k : ℕ) (r : List Bool) :
    unTail (List.replicate k true ++ false :: r) = r := by
  have h : ∀ u, unTail u = (u.dropWhile id).drop 1 := unTail_eq false
  rw [h]
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

private theorem unN_eq (q : Bool) (u : List Bool) :
    scan (fun (q b : Bool) => if q then (true, []) else if b then (false, [true]) else (true, []))
      (fun _ => []) q u = if q then [] else u.takeWhile id := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons b u ih => cases q <;> cases b <;> simp [scan, ih]

private theorem unN_unary (k : ℕ) (r : List Bool) :
    unN (List.replicate k true ++ false :: r) = List.replicate k true := by
  have h : ∀ u, unN u = u.takeWhile id := unN_eq false
  rw [h]
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private theorem edgeBits_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    Cslib.Complexity.Karp.edgeBits (e :: es) =
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false ::
        Cslib.Complexity.Karp.edgeBits es) := by
  simp [Cslib.Complexity.Karp.edgeBits, List.append_assoc]

private theorem unTail_iter (es : List (ℕ × ℕ)) (i : ℕ) :
    unTail^[2 * i] (Cslib.Complexity.Karp.edgeBits es) =
      Cslib.Complexity.Karp.edgeBits (es.drop i) := by
  induction i generalizing es with
  | zero => simp
  | succ i ih =>
    cases es with
    | nil =>
      simp only [List.drop_nil]
      exact Function.iterate_fixed (rfl : unTail [] = []) _
    | cons e es =>
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, Function.iterate_add_apply,
        show unTail^[2] (Cslib.Complexity.Karp.edgeBits (e :: es)) =
          Cslib.Complexity.Karp.edgeBits es by
          rw [edgeBits_cons, Function.iterate_succ_apply, Function.iterate_one, unTail_unary,
            unTail_unary], ih, List.drop_succ_cons]

/-- The two endpoints of edge `i`, read from the unary edge list after the vertex count. -/
private def ex1 (i : ℕ) (x : List Bool) : ℕ := (unN (unTail^[2 * i] (unTail x))).length
private def ex2 (i : ℕ) (x : List Bool) : ℕ := (unN (unTail^[2 * i + 1] (unTail x))).length

private theorem getD_drop {es : List (ℕ × ℕ)} {i : ℕ} :
    es.getD i (0, 0) = ((es.drop i).head?).getD (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.head?_drop]

private theorem ex1_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    ex1 i (Cslib.Complexity.Karp.encodeE n es) = (es.getD i (0, 0)).1 := by
  rw [ex1, unTail_encodeE, unTail_iter, getD_drop]
  cases es.drop i with
  | nil => rfl
  | cons e rest => rw [edgeBits_cons, unN_unary]; simp

private theorem ex2_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    ex2 i (Cslib.Complexity.Karp.encodeE n es) = (es.getD i (0, 0)).2 := by
  rw [ex2, Function.iterate_succ_apply', unTail_encodeE, unTail_iter, getD_drop]
  cases es.drop i with
  | nil => rfl
  | cons e rest => rw [edgeBits_cons, unTail_unary, unN_unary]; simp

private theorem pc_ex1 {i : List Bool → ℕ} {X : List Bool → List Bool} (hi : PolyCount i)
    (hX : IsPolyTime X) : PolyCount (fun s => ex1 (i s) (X s)) :=
  PolyCount.length ((polyCountIterate poly_unTail unTail_length (pc_cmul 2 hi)
    (hX.comp poly_unTail)).comp poly_unN)

private theorem pc_ex2 {i : List Bool → ℕ} {X : List Bool → List Bool} (hi : PolyCount i)
    (hX : IsPolyTime X) : PolyCount (fun s => ex2 (i s) (X s)) :=
  PolyCount.length ((polyCountIterate poly_unTail unTail_length
    ((pc_cmul 2 hi).add (PolyCount.const 1)) (hX.comp poly_unTail)).comp poly_unN)

/-! ### Membership in a step of the grid instance -/

/-- `colPreds` with the edge of the layer of `x` passed as `(e1, e2)`. -/
private def predL (n m e1 e2 x : ℕ) : List ℕ :=
  if x < colK n m then []
  else if x < colBEnd n m then
    if (x - colK n m) % layerSz n < 3 * n then
      if (x - colK n m) / layerSz n = 0 then [sVtx ((x - colK n m) % layerSz n % n)]
      else [vG n m ((x - colK n m) / layerSz n - 1) ((x - colK n m) % layerSz n / n)
        ((x - colK n m) % layerSz n % n)]
    else if (x - colK n m) % layerSz n < 3 * n + 3 then
      [sEdge n m ((x - colK n m) % layerSz n - 3 * n) ((x - colK n m) / layerSz n)]
    else if (x - colK n m) % layerSz n < 3 * n + 6 then
      [sEdge n m ((x - colK n m) % layerSz n - (3 * n + 3)) ((x - colK n m) / layerSz n)]
    else if (x - colK n m) % layerSz n < 6 * n + 6 then
      if ((x - colK n m) % layerSz n - (3 * n + 6)) % n = e1 then
        [vA n m ((x - colK n m) / layerSz n) (((x - colK n m) % layerSz n - (3 * n + 6)) / n)
          (((x - colK n m) % layerSz n - (3 * n + 6)) % n),
          vB1 n m ((x - colK n m) / layerSz n) (((x - colK n m) % layerSz n - (3 * n + 6)) / n)]
      else if ((x - colK n m) % layerSz n - (3 * n + 6)) % n = e2 then
        [vA n m ((x - colK n m) / layerSz n) (((x - colK n m) % layerSz n - (3 * n + 6)) / n)
          (((x - colK n m) % layerSz n - (3 * n + 6)) % n),
          vB2 n m ((x - colK n m) / layerSz n) (((x - colK n m) % layerSz n - (3 * n + 6)) / n)]
      else [vA n m ((x - colK n m) / layerSz n) (((x - colK n m) % layerSz n - (3 * n + 6)) / n)
          (((x - colK n m) % layerSz n - (3 * n + 6)) % n)]
    else if (x - colK n m) % layerSz n < 6 * n + 9 then
      [vG n m ((x - colK n m) / layerSz n) ((x - colK n m) % layerSz n - (6 * n + 6)) e1]
    else [vG n m ((x - colK n m) / layerSz n) ((x - colK n m) % layerSz n - (6 * n + 9)) e2]
  else if x < colBSink n m then
    [vG n m (m - 1) ((x - colBEnd n m) / n) ((x - colBEnd n m) % n)]
  else if x < colBSink n m + n then
    [vE n m 0 (x - colBSink n m), vE n m 1 (x - colBSink n m), vE n m 2 (x - colBSink n m)]
  else if x < colBSink n m + colK n m then
    [vD1 n m ((x - (colBSink n m + n)) % m) ((x - (colBSink n m + n)) / m),
      vD2 n m ((x - (colBSink n m + n)) % m) ((x - (colBSink n m + n)) / m)]
  else []

private theorem colPreds_eq (n : ℕ) (es : List (ℕ × ℕ)) (x : ℕ) :
    colPreds n es x = predL n es.length (es.getD ((x - colK n es.length) / layerSz n) (0, 0)).1
      (es.getD ((x - colK n es.length) / layerSz n) (0, 0)).2 x := rfl

private theorem polyIteP {c : List Bool → Prop} [DecidablePred c] {f g : List Bool → Bool}
    (hc : IsPolyTime fun s => decide (c s)) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => if c s then f s else g s := by
  have := polyIteB hc hf hg
  simpa only [decide_eq_true_eq] using this

private theorem polyMemIte {c : List Bool → Prop} [DecidablePred c] {j x : List Bool → ℕ}
    {A B : List Bool → List ℕ} (hc : IsPolyTime fun s => decide (c s))
    (hA : IsPolyTime fun s => decide (j s ∈ x s :: A s))
    (hB : IsPolyTime fun s => decide (j s ∈ x s :: B s)) :
    IsPolyTime fun s => decide (j s ∈ x s :: if c s then A s else B s) := by
  have := polyIteP hc hA hB
  convert this using 2 with s
  split_ifs <;> rfl

private theorem polyMem0 {j x : List Bool → ℕ} (hj : PolyCount j) (hx : PolyCount x) :
    IsPolyTime fun s => decide (j s ∈ x s :: ([] : List ℕ)) := by
  simpa using PolyCount.eq hj hx

private theorem polyMem1 {j x a : List Bool → ℕ} (hj : PolyCount j) (hx : PolyCount x)
    (ha : PolyCount a) : IsPolyTime fun s => decide (j s ∈ x s :: [a s]) := by
  have := combine Bool.or (PolyCount.eq hj hx) (PolyCount.eq hj ha)
  simpa [Bool.decide_or] using this

private theorem polyMem2 {j x a b : List Bool → ℕ} (hj : PolyCount j) (hx : PolyCount x)
    (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun s => decide (j s ∈ x s :: [a s, b s]) := by
  have := combine Bool.or (PolyCount.eq hj hx)
    (combine Bool.or (PolyCount.eq hj ha) (PolyCount.eq hj hb))
  simpa [Bool.decide_or] using this

private theorem polyMem3 {j x a b c : List Bool → ℕ} (hj : PolyCount j) (hx : PolyCount x)
    (ha : PolyCount a) (hb : PolyCount b) (hc : PolyCount c) :
    IsPolyTime fun s => decide (j s ∈ x s :: [a s, b s, c s]) := by
  have := combine Bool.or (PolyCount.eq hj hx) (combine Bool.or (PolyCount.eq hj ha)
    (combine Bool.or (PolyCount.eq hj hb) (PolyCount.eq hj hc)))
  simpa [Bool.decide_or] using this

/-! #### Vertex numbers of the grid instance are unary-computable -/

section
variable {n m k r v : List Bool → ℕ}

private theorem pc_colK (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun s => colK (n s) (m s)) := hn.add (pc_cmul 3 hm)

private theorem pc_layerSz (hn : PolyCount n) : PolyCount (fun s => layerSz (n s)) :=
  (pc_cmul 6 hn).add (PolyCount.const 12)

private theorem pc_layerBase (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k) :
    PolyCount (fun s => layerBase (n s) (m s) (k s)) :=
  (pc_colK hn hm).add (PolyCount.mul hk (pc_layerSz hn))

private theorem pc_colBEnd (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun s => colBEnd (n s) (m s)) :=
  (pc_colK hn hm).add (PolyCount.mul hm (pc_layerSz hn))

private theorem pc_colBSink (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun s => colBSink (n s) (m s)) :=
  (pc_colBEnd hn hm).add (pc_cmul 3 hn)

private theorem pc_sEdge (hn : PolyCount n) (hm : PolyCount m) (hr : PolyCount r)
    (hk : PolyCount k) : PolyCount (fun s => sEdge (n s) (m s) (r s) (k s)) :=
  (hn.add (PolyCount.mul hr hm)).add hk

private theorem pc_vA (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k)
    (hr : PolyCount r) (hv : PolyCount v) : PolyCount (fun s => vA (n s) (m s) (k s) (r s) (v s)) :=
  ((pc_layerBase hn hm hk).add (PolyCount.mul hr hn)).add hv

private theorem pc_vB1 (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k)
    (hr : PolyCount r) : PolyCount (fun s => vB1 (n s) (m s) (k s) (r s)) :=
  ((pc_layerBase hn hm hk).add (pc_cmul 3 hn)).add hr

private theorem pc_vB2 (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k)
    (hr : PolyCount r) : PolyCount (fun s => vB2 (n s) (m s) (k s) (r s)) :=
  (((pc_layerBase hn hm hk).add (pc_cmul 3 hn)).add (PolyCount.const 3)).add hr

private theorem pc_vG (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k)
    (hr : PolyCount r) (hv : PolyCount v) : PolyCount (fun s => vG (n s) (m s) (k s) (r s) (v s)) :=
  ((((pc_layerBase hn hm hk).add (pc_cmul 3 hn)).add (PolyCount.const 6)).add
    (PolyCount.mul hr hn)).add hv

private theorem pc_vD1 (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k)
    (hr : PolyCount r) : PolyCount (fun s => vD1 (n s) (m s) (k s) (r s)) :=
  (((pc_layerBase hn hm hk).add (pc_cmul 6 hn)).add (PolyCount.const 6)).add hr

private theorem pc_vD2 (hn : PolyCount n) (hm : PolyCount m) (hk : PolyCount k)
    (hr : PolyCount r) : PolyCount (fun s => vD2 (n s) (m s) (k s) (r s)) :=
  (((pc_layerBase hn hm hk).add (pc_cmul 6 hn)).add (PolyCount.const 9)).add hr

private theorem pc_vE (hn : PolyCount n) (hm : PolyCount m) (hr : PolyCount r)
    (hv : PolyCount v) : PolyCount (fun s => vE (n s) (m s) (r s) (v s)) :=
  ((pc_colBEnd hn hm).add (PolyCount.mul hr hn)).add hv

end

private theorem poly_predL {n m e1 e2 j x : List Bool → ℕ} (hn : PolyCount n) (hm : PolyCount m)
    (he1 : PolyCount e1) (he2 : PolyCount e2) (hj : PolyCount j) (hx : PolyCount x) :
    IsPolyTime fun s => decide (j s ∈ x s :: predL (n s) (m s) (e1 s) (e2 s) (x s)) := by
  have hK := pc_colK hn hm
  have hL := pc_layerSz hn
  have hbe := pc_colBEnd hn hm
  have hbs := pc_colBSink hn hm
  have hd := pc_sub hx hK
  have hk := pc_div hd hL
  have ho := pc_mod hd hL
  have c3 := pc_cmul 3 hn
  have c6 := pc_cmul 6 hn
  have hd6 := pc_sub ho (c3.add (PolyCount.const 6))
  have hr6 := pc_div hd6 hn
  have hv6 := pc_mod hd6 hn
  have hdb := pc_sub hx hbe
  have hde := pc_sub hx hbs
  have hdd := pc_sub hx (hbs.add hn)
  unfold predL
  refine polyMemIte (pc_lt hx hK) (polyMem0 hj hx) ?_
  refine polyMemIte (pc_lt hx hbe) ?_ ?_
  · refine polyMemIte (pc_lt ho c3) ?_ ?_
    · exact polyMemIte (PolyCount.eq hk (PolyCount.const 0)) (polyMem1 hj hx (pc_mod ho hn))
        (polyMem1 hj hx (pc_vG hn hm (pc_sub hk (PolyCount.const 1)) (pc_div ho hn) (pc_mod ho hn)))
    refine polyMemIte (pc_lt ho (c3.add (PolyCount.const 3)))
      (polyMem1 hj hx (pc_sEdge hn hm (pc_sub ho c3) hk)) ?_
    refine polyMemIte (pc_lt ho (c3.add (PolyCount.const 6)))
      (polyMem1 hj hx (pc_sEdge hn hm (pc_sub ho (c3.add (PolyCount.const 3))) hk)) ?_
    refine polyMemIte (pc_lt ho (c6.add (PolyCount.const 6))) ?_ ?_
    · refine polyMemIte (PolyCount.eq hv6 he1) (polyMem2 hj hx (pc_vA hn hm hk hr6 hv6)
        (pc_vB1 hn hm hk hr6)) ?_
      exact polyMemIte (PolyCount.eq hv6 he2) (polyMem2 hj hx (pc_vA hn hm hk hr6 hv6)
        (pc_vB2 hn hm hk hr6)) (polyMem1 hj hx (pc_vA hn hm hk hr6 hv6))
    exact polyMemIte (pc_lt ho (c6.add (PolyCount.const 9)))
      (polyMem1 hj hx (pc_vG hn hm hk (pc_sub ho (c6.add (PolyCount.const 6))) he1))
      (polyMem1 hj hx (pc_vG hn hm hk (pc_sub ho (c6.add (PolyCount.const 9))) he2))
  refine polyMemIte (pc_lt hx hbs) (polyMem1 hj hx (pc_vG hn hm (pc_sub hm (PolyCount.const 1))
    (pc_div hdb hn) (pc_mod hdb hn))) ?_
  refine polyMemIte (pc_lt hx (hbs.add hn)) (polyMem3 hj hx (pc_vE hn hm (PolyCount.const 0) hde)
    (pc_vE hn hm (PolyCount.const 1) hde) (pc_vE hn hm (PolyCount.const 2) hde)) ?_
  exact polyMemIte (pc_lt hx (hbs.add hK)) (polyMem2 hj hx (pc_vD1 hn hm (pc_mod hdd hm)
    (pc_div hdd hm)) (pc_vD2 hn hm (pc_mod hdd hm) (pc_div hdd hm))) (polyMem0 hj hx)

/-! ### Emitting the relay family of the grid instance -/

private theorem arcAt_fst (N M : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) (a : ℕ) :
    (arcAt N M σ mem a).1 = if a % 2 = 0 then
      (if a / 2 / N = 0 then (M - 1) * (2 * N + 1) + N + 2 + σ (a / 2 % N)
        else (a / 2 / N - 1) * (2 * N + 1) + N + 2 + a / 2 % N)
      else a / 2 / N * (2 * N + 1) + ev mem (a / 2 / N) (a / 2 % N) + 1 := by
  unfold arcAt arcA arcC
  split_ifs <;> rfl

private theorem arcAt_snd (N M : ℕ) (σ : ℕ → ℕ) (mem : ℕ → ℕ → Bool) (a : ℕ) :
    (arcAt N M σ mem a).2 = if a % 2 = 0 then
      a / 2 / N * (2 * N + 1) + ev mem (a / 2 / N) (a / 2 % N)
      else a / 2 / N * (2 * N + 1) + N + 1 + a / 2 % N := by
  unfold arcAt arcA arcC
  split_ifs with h1 h2
  · rw [h2]; simp
  · rfl
  · rfl

/-- The relay parameters of the grid instance of a graph with `n` vertices, `m` edges and edge
`E i` at position `i`. -/
private def gN (n m : ℕ) : ℕ := colBSink n m + colK n m
private def gM (n m : ℕ) : ℕ := colBSink n m + 1
private def gσ (n m : ℕ) (j : ℕ) : ℕ := if j < colK n m then colBSink n m + j else j - colK n m
private def gmem (n m : ℕ) (E : ℕ → ℕ × ℕ) (j k : ℕ) : Bool :=
  if k < colBSink n m then
    decide (j ∈ (colK n m + k) ::
      predL n m (E (k / layerSz n)).1 (E (k / layerSz n)).2 (colK n m + k))
  else decide (j < colBSink n m)

/-- Graph data read from `encodeE n es`. -/
private def rdN (x : List Bool) : ℕ := (unN x).length
private def rdM (x : List Bool) : ℕ := (unM x).length
private def rdE (x : List Bool) (i : ℕ) : ℕ × ℕ := (ex1 i x, ex2 i x)

private def emitBody (x : List Bool) : List Bool :=
  (List.range (2 * gN (rdN x) (rdM x) * gM (rdN x) (rdM x))).flatMap fun a =>
    delimit (bitEncode (arcAt (gN (rdN x) (rdM x)) (gM (rdN x) (rdM x)) (gσ (rdN x) (rdM x))
      (gmem (rdN x) (rdM x) (rdE x)) a))

private def emit (x : List Bool) : List Bool :=
  delimit (bitEncode (gM (rdN x) (rdM x) * (2 * gN (rdN x) (rdM x) + 1) + 1)) ++
    (delimit (emitBody x) ++ bitEncode (gN (rdN x) (rdM x)))

private theorem pc_rdN : PolyCount rdN := PolyCount.length poly_unN
private theorem pc_rdM : PolyCount rdM := PolyCount.length poly_unM

private theorem poly_gmem {n m j k : List Bool → ℕ} {X : List Bool → List Bool}
    (hn : PolyCount n) (hm : PolyCount m) (hj : PolyCount j) (hk : PolyCount k)
    (hX : IsPolyTime X) :
    IsPolyTime fun s => gmem (n s) (m s) (fun i => (ex1 i (X s), ex2 i (X s))) (j s) (k s) := by
  unfold gmem
  have hbs := pc_colBSink hn hm
  have hK := pc_colK hn hm
  have hi := pc_div hk (pc_layerSz hn)
  exact polyIteP (pc_lt hk hbs) (poly_predL hn hm (pc_ex1 hi hX) (pc_ex2 hi hX) hj (hK.add hk))
    (pc_lt hj hbs)

private theorem poly_emitBody : IsPolyTime emitBody := by
  have ha : PolyCount (fun s => (firstFrame s).length) := PolyCount.length polyFirstFrame
  have hn := pc_comp pc_rdN polyAfterFrame
  have hm := pc_comp pc_rdM polyAfterFrame
  have hN : PolyCount (fun s => gN (rdN (afterFrame s)) (rdM (afterFrame s))) :=
    (pc_colBSink hn hm).add (pc_colK hn hm)
  have hM : PolyCount (fun s => gM (rdN (afterFrame s)) (rdM (afterFrame s))) :=
    (pc_colBSink hn hm).add (PolyCount.const 1)
  have hK := pc_colK hn hm
  have hbs := pc_colBSink hn hm
  have hB := (pc_cmul 2 hN).add (PolyCount.const 1)
  have hq := pc_div ha (PolyCount.const 2)
  have hk := pc_div hq hN
  have hj := pc_mod hq hN
  have hmem : ∀ {k' j' : List Bool → ℕ}, PolyCount k' → PolyCount j' →
      PolyCount (fun s => ev (gmem (rdN (afterFrame s)) (rdM (afterFrame s))
        (rdE (afterFrame s)) ) (k' s) (j' s)) := by
    intro k' j' hk' hj'
    unfold ev
    exact pc_ite (poly_gmem hn hm hj' hk' polyAfterFrame) (PolyCount.const 0)
      (hj'.add (PolyCount.const 1))
  have hσ : PolyCount (fun s => gσ (rdN (afterFrame s)) (rdM (afterFrame s))
      ((firstFrame s).length / 2 % gN (rdN (afterFrame s)) (rdM (afterFrame s)))) := by
    unfold gσ
    exact pc_iteP (pc_lt hj hK) (hbs.add hj) (pc_sub hj hK)
  have hpar := PolyCount.eq (pc_mod ha (PolyCount.const 2)) (PolyCount.const 0)
  have hk0 := PolyCount.eq hk (PolyCount.const 0)
  have h1 : PolyCount (fun s => (arcAt (gN (rdN (afterFrame s)) (rdM (afterFrame s)))
      (gM (rdN (afterFrame s)) (rdM (afterFrame s))) (gσ (rdN (afterFrame s)) (rdM (afterFrame s)))
      (gmem (rdN (afterFrame s)) (rdM (afterFrame s)) (rdE (afterFrame s)))
      (firstFrame s).length).1) := by
    simp only [arcAt_fst]
    exact pc_iteP hpar (pc_iteP hk0
      ((((PolyCount.mul (pc_sub hM (PolyCount.const 1)) hB).add hN).add (PolyCount.const 2)).add hσ)
      ((((PolyCount.mul (pc_sub hk (PolyCount.const 1)) hB).add hN).add
        (PolyCount.const 2)).add hj))
      (((PolyCount.mul hk hB).add (hmem hk hj)).add (PolyCount.const 1))
  have h2 : PolyCount (fun s => (arcAt (gN (rdN (afterFrame s)) (rdM (afterFrame s)))
      (gM (rdN (afterFrame s)) (rdM (afterFrame s))) (gσ (rdN (afterFrame s)) (rdM (afterFrame s)))
      (gmem (rdN (afterFrame s)) (rdM (afterFrame s)) (rdE (afterFrame s)))
      (firstFrame s).length).2) := by
    simp only [arcAt_snd]
    exact pc_iteP hpar ((PolyCount.mul hk hB).add (hmem hk hj))
      ((((PolyCount.mul hk hB).add hN).add (PolyCount.const 1)).add hj)
  have hblock := (polyPack h1.binary h2.binary).comp polyDelimit
  exact polyFlatMapRange (n := fun x => 2 * gN (rdN x) (rdM x) * gM (rdN x) (rdM x))
    (PolyCount.mul (pc_cmul 2 ((pc_colBSink pc_rdN pc_rdM).add (pc_colK pc_rdN pc_rdM)))
      ((pc_colBSink pc_rdN pc_rdM).add (PolyCount.const 1))) hblock

private theorem poly_emit : IsPolyTime emit := by
  have hN : PolyCount (fun x => gN (rdN x) (rdM x)) :=
    (pc_colBSink pc_rdN pc_rdM).add (pc_colK pc_rdN pc_rdM)
  have hM : PolyCount (fun x => gM (rdN x) (rdM x)) :=
    (pc_colBSink pc_rdN pc_rdM).add (PolyCount.const 1)
  exact polyPack (PolyCount.binary ((PolyCount.mul hM ((pc_cmul 2 hN).add (PolyCount.const 1))).add
    (PolyCount.const 1))) (polyPack poly_emitBody (PolyCount.binary hN))

private theorem emit_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emit (Cslib.Complexity.Karp.encodeE n es) = bitEncode (relayInst (gN n es.length)
      (gM n es.length) (gσ n es.length) (gmem n es.length fun i => es.getD i (0, 0))) := by
  have hn : rdN (Cslib.Complexity.Karp.encodeE n es) = n := by simp [rdN, unN_encodeE]
  have hm : rdM (Cslib.Complexity.Karp.encodeE n es) = es.length := by simp [rdM, unM_encodeE]
  have hE : rdE (Cslib.Complexity.Karp.encodeE n es) = fun i => es.getD i (0, 0) := by
    funext i
    simp only [rdE, ex1_encodeE, ex2_encodeE]
  unfold emit emitBody
  rw [hn, hm, hE]
  change _ = delimit (bitEncode _) ++ (delimit (((List.map (arcAt _ _ _ _)
    (List.range _)).map bitEncode).map delimit).flatten ++ bitEncode _)
  simp only [List.map_map, List.flatMap]
  rfl

/-! ### The grid instance as a relay family -/

private theorem relayInst_congr {N M : ℕ} {σ σ' : ℕ → ℕ} {mem mem' : ℕ → ℕ → Bool} (hN : 0 < N)
    (hσ : ∀ b < N, σ b = σ' b) (hmem : ∀ j < N, ∀ k < M, mem j k = mem' j k) :
    relayInst N M σ mem = relayInst N M σ' mem' := by
  unfold relayInst
  congr 2
  refine List.map_congr_left fun a ha => ?_
  rw [List.mem_range] at ha
  obtain ⟨hk, hj, -⟩ := idx_decomp hN ha
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  unfold arcAt arcA arcC ev
  rw [hσ _ hj, hmem _ hj _ hk, hmem _ hj 0 hM]

private theorem gjmpPerm_length' (K bs : ℕ) : (gjmpPerm K bs).length = bs + K := by
  simp [gjmpPerm, Nat.add_comm]

private theorem gjmpSubsets_length' (K bs : ℕ) (preds : ℕ → List ℕ) :
    (gjmpSubsets K bs preds).length = bs + 1 := by
  simp [gjmpSubsets]

private theorem gjmpPerm_getD' {K bs b : ℕ} (hb : b < bs + K) :
    (gjmpPerm K bs).getD b 0 = if b < K then bs + b else b - K := by
  rw [List.getD_eq_getElem _ _ (by rw [gjmpPerm_length']; exact hb)]
  unfold gjmpPerm
  split_ifs with h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_range']
    omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_range]
    simp

private theorem gjmpSubsets_getD' {K bs k : ℕ} (preds : ℕ → List ℕ) (hk : k < bs + 1) :
    (gjmpSubsets K bs preds).getD k [] = if k < bs then (K + k) :: preds (K + k)
      else List.range bs := by
  rw [List.getD_eq_getElem _ _ (by rw [gjmpSubsets_length']; exact hk)]
  unfold gjmpSubsets
  split_ifs with h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map, List.getElem_range']
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp

private theorem colInst_relay {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) :
    relayInst (colInst n es).1.length (colInst n es).2.length (fun b => (colInst n es).1.getD b 0)
      (fun j k => decide (j ∈ (colInst n es).2.getD k [])) =
    relayInst (gN n es.length) (gM n es.length) (gσ n es.length)
      (gmem n es.length fun i => es.getD i (0, 0)) := by
  have h1 : (colInst n es).1.length = gN n es.length := gjmpPerm_length' _ _
  have h2 : (colInst n es).2.length = gM n es.length := gjmpSubsets_length' _ _ _
  rw [h1, h2]
  have hN : 0 < gN n es.length := by
    change 0 < colBSink n es.length + colK n es.length
    unfold colK; omega
  refine relayInst_congr hN (fun b hb => ?_) (fun j hj k hk => ?_)
  · exact gjmpPerm_getD' hb
  · change decide (j ∈ (gjmpSubsets _ _ _).getD k []) = _
    rw [gjmpSubsets_getD' _ hk, gmem]
    split_ifs with hkb
    · rw [colPreds_eq, Nat.add_sub_cancel_left]
    · simp

/-! ### Padding the graph -/

/-- Add two fresh vertices joined by an edge, so that the graph has a vertex and an edge. -/
private def padE (x : List Bool) : List Bool :=
  [true, true] ++ (x ++ (unN x ++ (false :: (unN x ++ [true, false]))))

private theorem poly_padE : IsPolyTime padE := by
  have hid : IsPolyTime (fun x : List Bool => x) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  exact polyAppend (polyConst _) (polyAppend hid (polyAppend poly_unN
    (polyAppend (polyConst [false]) (polyAppend poly_unN (polyConst _)))))

private theorem padE_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    padE (Cslib.Complexity.Karp.encodeE n es) =
      Cslib.Complexity.Karp.encodeE (n + 2) (es ++ [(n, n + 1)]) := by
  have h1 : List.replicate (n + 2) true = true :: true :: List.replicate n true := rfl
  have h2 : List.replicate (n + 1) true ++ [false] = List.replicate n true ++ [true, false] := by
    rw [List.replicate_succ', List.append_assoc]; rfl
  rw [padE, unN_encodeE, Cslib.Complexity.Karp.encodeE_eq, Cslib.Complexity.Karp.encodeE_eq, h1]
  simp [Cslib.Complexity.Karp.edgeBits, h2]

private theorem pad_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ c, Cslib.Complexity.Karp.ColProper c es) ↔
      ∃ c : ℕ → Fin 3, ∀ e ∈ es ++ [(n, n + 1)], c e.1 ≠ c e.2 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v => if v = n then 0 else if v = n + 1 then 1 else c v, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · have := hb e he
      simp only [show e.1 ≠ n by omega, show e.1 ≠ n + 1 by omega, show e.2 ≠ n by omega,
        show e.2 ≠ n + 1 by omega, ite_false]
      exact hc e he
    · simp only [List.mem_singleton] at he
      subst he
      simp
  · rintro ⟨c, hc⟩
    exact ⟨c, fun e he => hc e (List.mem_append_left _ he)⟩

/-- **SAT reduces to GRAPH K-COLORABILITY of circular-arc graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Garey, Johnson, Miller and
Papadimitriou (1980). -/
public theorem satDec_polyManyOneRed_circularArcColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularArcColoringDec := by
  refine ⟨emit ∘ padE ∘ Cslib.Complexity.Karp.reduceCol,
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp poly_padE).comp poly_emit, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply,
    Function.comp_apply, hx, padE_encodeE, emit_encodeE]
  have hb' : ∀ e ∈ es ++ [(n, n + 1)], e.1 < n + 2 ∧ e.2 < n + 2 ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · have := hb e he; omega
    · simp only [List.mem_singleton] at he; subst he; simp
  have hn' : 0 < n + 2 := by omega
  have hm' : 0 < (es ++ [(n, n + 1)]).length := by simp
  have hw := colInst_wellFormed hn' hm' hb'
  rw [← colInst_relay hn', Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true,
    circularArcColoringDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  rw [← wppsg_iff hw, colInst_feasible_iff hn' hm' hb',
    Cslib.Complexity.Karp.colorable_iff_exists_colProper hb, pad_colorable hb]
  have hwf := relay_wellFormed (σ := fun b => (colInst (n + 2) (es ++ [(n, n + 1)])).1.getD b 0)
    (mem := fun j k => decide (j ∈ (colInst (n + 2) (es ++ [(n, n + 1)])).2.getD k []))
    hw.1 hw.2.2.1 (fun j hj => ?_)
  · exact ⟨fun h => ⟨hwf, h.2⟩, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, h.2⟩⟩
  · obtain ⟨e, he⟩ := wppsg_perm hw
    rw [he ⟨j, hj⟩]
    exact Fin.isLt _

end MetaMathlibExt.Complexity.NPComplete.CircularArcColoring
