/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedEliminationOrderingDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DirectedEliminationOrderingInstance) :
    directedEliminationOrderingDec (bitEncode i) = true ↔ WellFormed i ∧ DirectedEliminationOrderingFeasible i := by
  simp [directedEliminationOrderingDec, bitDecode_bitEncode]

/-- The directed triangle `0 → 1 → 2 → 0`, with fill-in bound `0`. -/
private abbrev cycle3 : DirectedEliminationOrderingInstance := (3, [(0, 1), (1, 2), (2, 0)], 0)

/-- Without arcs no pair is joined by a fill path: its first step would need an arc. -/
private theorem fillPath_nil {n K : ℕ} (f : Fin n → Fin n) (u v : Fin n) :
    ¬ FillPath (Graph ((n, [], K) : DirectedEliminationOrderingInstance)) f u v := by
  rintro ⟨ws, -, hc, -⟩
  cases ws with
  | nil => simp [List.isChain_cons_cons, Graph, digraphOfArcs] at hc
  | cons w _ => simp [List.isChain_cons_cons, Graph, digraphOfArcs] at hc

/-- Without arcs any one-to-one ordering has fill-in `0`. -/
private theorem nil_feasible (n K : ℕ) :
    DirectedEliminationOrderingFeasible ((n, [], K) : DirectedEliminationOrderingInstance) := by
  refine ⟨id, Function.injective_id, ?_⟩
  have : {p : Fin n × Fin n | ¬ (Graph ((n, [], K) : DirectedEliminationOrderingInstance)).Adj
      p.1 p.2 ∧ FillPath (Graph ((n, [], K) : DirectedEliminationOrderingInstance)) id p.1 p.2} =
      ∅ := Set.eq_empty_of_forall_notMem fun p hp => fillPath_nil id p.1 p.2 hp.2
  rw [this, Set.ncard_empty]
  exact Nat.zero_le _

/-- In the directed triangle, `u → w → v` is a fill path for the non-arc `(u, v)` when `w` comes
first in the ordering. -/
private theorem cycle3_mem (f : Fin 3 → Fin 3) (u w v : Fin 3)
    (huv : ((u : ℕ), (v : ℕ)) ∉ [(0, 1), (1, 2), (2, 0)])
    (huw : ((u : ℕ), (w : ℕ)) ∈ [(0, 1), (1, 2), (2, 0)])
    (hwv : ((w : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 0)])
    (hnd : [u, w, v].Nodup) (hlt : f w < min (f u) (f v)) :
    (u, v) ∈ {p : Fin 3 × Fin 3 |
      ¬ (Graph cycle3).Adj p.1 p.2 ∧ FillPath (Graph cycle3) f p.1 p.2} :=
  ⟨huv, [w], by simpa using hlt, by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨huw, hwv⟩, hnd⟩

/-- Every ordering of the directed triangle has fill-in: the vertex that comes first is the
middle of a fill path between its two neighbours. -/
private theorem cycle3_not_feasible : ¬ DirectedEliminationOrderingFeasible cycle3 := by
  rintro ⟨f, hf, hle⟩
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have key : ((f 1 : ℕ) < f 0 ∧ (f 1 : ℕ) < f 2) ∨ ((f 2 : ℕ) < f 0 ∧ (f 2 : ℕ) < f 1) ∨
      ((f 0 : ℕ) < f 1 ∧ (f 0 : ℕ) < f 2) := by
    have := Fin.val_ne_of_ne h01
    have := Fin.val_ne_of_ne h02
    have := Fin.val_ne_of_ne h12
    omega
  have lt : ∀ w u v : Fin 3, (f w : ℕ) < f u → (f w : ℕ) < f v → f w < min (f u) (f v) :=
    fun w u v h1 h2 => lt_min_iff.2 ⟨Fin.lt_def.2 h1, Fin.lt_def.2 h2⟩
  obtain ⟨p, hp⟩ : ∃ p, p ∈ {p : Fin 3 × Fin 3 |
      ¬ (Graph cycle3).Adj p.1 p.2 ∧ FillPath (Graph cycle3) f p.1 p.2} := by
    rcases key with h | h | h
    · exact ⟨_, cycle3_mem f 0 1 2 (by decide) (by decide) (by decide) (by decide)
        (lt 1 0 2 h.1 h.2)⟩
    · exact ⟨_, cycle3_mem f 1 2 0 (by decide) (by decide) (by decide) (by decide)
        (lt 2 1 0 h.2 h.1)⟩
    · exact ⟨_, cycle3_mem f 2 0 1 (by decide) (by decide) (by decide) (by decide)
        (lt 0 2 1 h.2 h.1)⟩
  exact absurd hle (Nat.not_le.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨p, hp⟩))

/-- The decision problem accepts two vertices without arcs and fill-in bound `0`. -/
example : directedEliminationOrderingDec
    (bitEncode ((2, [], 0) : DirectedEliminationOrderingInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, nil_feasible 2 0⟩

/-- It rejects the directed triangle with fill-in bound `0`, a well-formed instance where every
ordering adds a fill arc. -/
example : WellFormed cycle3 ∧ directedEliminationOrderingDec (bitEncode cycle3) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [directedEliminationOrderingDec, bitDecode_bitEncode, cycle3_not_feasible]⟩

/-- It rejects a malformed feasible instance: a loop arc joins no non-arc pair by a fill path,
so the identity ordering has fill-in `0`, and only the no-loop requirement rejects it. -/
example :
    DirectedEliminationOrderingFeasible ((1, [(0, 0)], 0) : DirectedEliminationOrderingInstance) ∧
    directedEliminationOrderingDec
      (bitEncode ((1, [(0, 0)], 0) : DirectedEliminationOrderingInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 0) : DirectedEliminationOrderingInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨id, Function.injective_id, ?_⟩, by
    simp [directedEliminationOrderingDec, bitDecode_bitEncode, hw]⟩
  have : {p : Fin 1 × Fin 1 | ¬ (Graph ((1, [(0, 0)], 0) : DirectedEliminationOrderingInstance)).Adj
      p.1 p.2 ∧ FillPath (Graph ((1, [(0, 0)], 0) : DirectedEliminationOrderingInstance)) id p.1
      p.2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ⟨a, b⟩ hp => hp.1 ?_
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp [Graph, digraphOfArcs]
  rw [this, Set.ncard_empty]

/-- Malformed: an arc listed twice. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 0) : DirectedEliminationOrderingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : directedEliminationOrderingDec [true] = false := by
  have h : bitDecode (α := DirectedEliminationOrderingInstance) [true] = none := rfl
  simp [directedEliminationOrderingDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering
