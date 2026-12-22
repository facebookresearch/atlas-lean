/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Depth

/-!
# Pruning a circuit at its output layer

Gate order need not agree with depth order. Scan the program in its original order, skipping
lines above the cutoff and translating the gate indices read by the other lines. No skipped
gate can supply a retained line: each argument lies strictly below the line that reads it.
-/

namespace Cslib.Circuits

universe v u
variable {σ : Signature.{v}} {n g d : ℕ}

-- The index map is needed only on gates at or below the cutoff. In particular it never
-- needs a dummy wire, even when the circuit has no inputs.
private structure Cut (p : Program σ n g) (d : ℕ) where
  size : ℕ
  program : Program σ n size
  index : (j : Fin g) → p.depths j ≤ d → Fin size

private def Cut.wire {p : Program σ n g} (s : Cut p d) :
    (w : Wire n g) → p.wireDepths w ≤ d → Wire n s.size
  | .input i, _ => .input i
  | .gate j, h => .gate (s.index j h)

private def Cut.line {p : Program σ n g} (s : Cut p d) (l : Line σ n g)
    (h : l.depth p.wireDepths ≤ d) : Line σ n s.size where
  op := l.op
  wires j := s.wire (l.wires j) ((l.depth_le_add_one_iff p.wireDepths).mp (by omega) j)

private def Cut.keep {p : Program σ n g} (s : Cut p d) (l : Line σ n g)
    (h : l.depth p.wireDepths ≤ d) : Cut (p.gate l) d where
  size := s.size + 1
  program := s.program.gate (s.line l h)
  index := Fin.lastCases (fun _ => Fin.last s.size) fun j hj =>
    (s.index j (by simpa using hj)).castSucc

private def Cut.skip {p : Program σ n g} (s : Cut p d) (l : Line σ n g)
    (h : ¬ l.depth p.wireDepths ≤ d) : Cut (p.gate l) d where
  size := s.size
  program := s.program
  index := Fin.lastCases (fun hj => False.elim (h (by simpa using hj))) fun j hj =>
    s.index j (by simpa using hj)

private def cut (d : ℕ) : {g : ℕ} → (p : Program σ n g) → Cut p d
  | _, .empty => ⟨0, .empty, fun j => j.elim0⟩
  | _, .gate p l =>
    let s := cut d p
    if h : l.depth p.wireDepths ≤ d then s.keep l h else s.skip l h

private structure Cut.Valid {p : Program σ n g} (s : Cut p d) (U : Type u) : Prop where
  size_le : s.size ≤ g
  bounded : s.program.depth ≤ d
  depth_eq (j : Fin g) (hj : p.depths j ≤ d) : s.program.depths (s.index j hj) = p.depths j
  eval_eq (I : Interpretation σ U) (x : Fin n → U) (j : Fin g) (hj : p.depths j ≤ d) :
    s.program.eval I x (s.index j hj) = p.eval I x j

variable {p : Program σ n g} {s : Cut p d} {U : Type u}

private theorem Cut.Valid.wire_depth (hs : s.Valid U) (w : Wire n g) (hw : p.wireDepths w ≤ d) :
    s.program.wireDepths (s.wire w hw) = p.wireDepths w := by
  cases w with
  | input => rfl
  | gate j => exact hs.depth_eq j hw

private theorem Cut.Valid.wire_eval (hs : s.Valid U) (I : Interpretation σ U) (x : Fin n → U)
    (w : Wire n g) (hw : p.wireDepths w ≤ d) :
    s.program.trace I x (s.wire w hw) = p.trace I x w := by
  cases w with
  | input => rfl
  | gate j => exact hs.eval_eq I x j hw

private theorem Cut.Valid.keep (hs : s.Valid U) (l : Line σ n g) (h : l.depth p.wireDepths ≤ d) :
    (s.keep l h).Valid U := by
  have hd : (s.line l h).depth s.program.wireDepths = l.depth p.wireDepths := by
    simp only [Line.depth, Cut.line, hs.wire_depth]
  have he (I : Interpretation σ U) (x : Fin n → U) :
      (s.line l h).eval I x (s.program.eval I x) = l.eval I x (p.eval I x) := by
    apply congrArg (I l.op)
    funext j
    exact hs.wire_eval I x (l.wires j) _
  refine ⟨Nat.succ_le_succ hs.size_le, ?_, ?_, ?_⟩
  · simpa [Cut.keep, hd] using And.intro hs.bounded h
  · intro j
    refine Fin.lastCases ?_ (fun i hi => ?_) j
    · intro hj; simpa [Cut.keep] using hd
    · simpa [Cut.keep] using hs.depth_eq i (by simpa using hi)
  · intro I x j
    refine Fin.lastCases ?_ (fun i hi => ?_) j
    · intro hj; simpa [Cut.keep] using he I x
    · simpa [Cut.keep] using hs.eval_eq I x i (by simpa using hi)

private theorem Cut.Valid.skip (hs : s.Valid U) (l : Line σ n g) (h : ¬ l.depth p.wireDepths ≤ d) :
    (s.skip l h).Valid U := by
  refine ⟨Nat.le_succ_of_le hs.size_le, hs.bounded, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i hi => ?_) j
    · intro hj; exact (h (by simpa using hj)).elim
    · simpa [Cut.skip] using hs.depth_eq i (by simpa using hi)
  · intro I x j
    refine Fin.lastCases ?_ (fun i hi => ?_) j
    · intro hj; exact (h (by simpa using hj)).elim
    · simpa [Cut.skip] using hs.eval_eq I x i (by simpa using hi)

private theorem cut_valid (p : Program σ n g) (d : ℕ) (U : Type u) : (cut d p).Valid U := by
  induction p with
  | empty => exact ⟨le_rfl, Nat.zero_le _, fun j => j.elim0, fun _ _ j => j.elim0⟩
  | gate p l ih =>
    by_cases h : l.depth p.wireDepths ≤ d
    · simpa [cut, h] using ih.keep l h
    · simpa [cut, h] using ih.skip l h

/-- **Trim higher layers at the designated wire.** For a circuit with one output, retain each
operation whose depth is at most the depth of that output. Keep the relative order of those
operations and reconnect their arguments and the output using their new indices. This need
not delete an unused gate on a shallow layer.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Pruning by the depth of the designated
output wire is defined here. -/
public def Circuit.pruneToOutput (c : Circuit σ n 1) : Circuit σ n 1 :=
  let s := cut (c.outputDepths 0) c.program
  ⟨s.program, fun _ => s.wire (c.outputs 0) le_rfl⟩

/-- **Output-layer pruning preserves the computation.** Given a circuit with one output, the
trimmed circuit uses at most as many gates. Its output keeps its original depth, and the
maximum over *all* remaining gate depths equals that depth. Both circuits evaluate identically
on every input for any interpretation of their common signature.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Preservation of the computed function and
output depth under pruning, with the stated size and depth bounds, is proved here. -/
public theorem Circuit.pruneToOutput_spec (c : Circuit σ n 1) (I : Interpretation σ U) :
    c.pruneToOutput.size ≤ c.size ∧ c.pruneToOutput.eval I = c.eval I ∧
    c.pruneToOutput.outputDepths 0 = c.outputDepths 0 ∧
    c.pruneToOutput.program.depth = c.pruneToOutput.outputDepths 0 := by
  let s := cut (c.outputDepths 0) c.program
  have hs : s.Valid U := cut_valid _ _ _
  have hd : c.pruneToOutput.outputDepths 0 = c.outputDepths 0 := hs.wire_depth (c.outputs 0) le_rfl
  refine ⟨hs.size_le, ?_, hd, le_antisymm (hd ▸ hs.bounded) ?_⟩
  · funext x i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact hs.wire_eval I x (c.outputs 0) le_rfl
  · exact c.pruneToOutput.program.wireDepths_le_depth _

end Cslib.Circuits
