/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DynamicCellProbe
public import Mathlib.Data.Tree.Basic

/-!
# Information transfer between adjacent operation intervals

The execution history keeps each operation's probes in order. It distinguishes a read
followed by a write from a write followed by a read of the same cell. Each internal node
of the tree records the cells transferred across the split between its two children.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

variable {cells width : ℕ} {U Q A : Type u}

/-- A read or write occurrence, retaining the cell address.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
inductive Probe (cells : ℕ) where
  | read (address : Fin cells)
  | write (address : Fin cells)

/-- One chronological list of probes per operation, including operations with no probes.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
abbrev ProbeHistory (cells : ℕ) := List (List (Probe cells))

/-- Probes on the executed path of a deterministic program, in execution order.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
def Program.probeTrace : Program cells width A → Memory cells width → List (Probe cells)
  | .pure _, _ => []
  | .read a k, m => .read a :: (k (m a)).probeTrace m
  | .write a v k, m => .write a :: k.probeTrace (Function.update m a v)

/-- The trace counts precisely the probes charged by `Program.run`. -/
theorem Program.length_probeTrace (p : Program cells width A) (m : Memory cells width) :
    (p.probeTrace m).length = (p.run m).probes := by
  induction p generalizing m with
  | pure => rfl
  | read a k ih => simp [probeTrace, run, ih]
  | write a v k ih => simp [probeTrace, run, ih]

/-- Run the given dynamic programs, retaining the final memory, the probes of each
operation and the last answer, if any. A query's writes persist just as an update's do.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
noncomputable def runWithHistory (x : DynamicPrograms U Q A cells width)
    (ops : List (U ⊕ Q)) : PMF (Memory cells width × ProbeHistory cells × Option A) :=
  ops.foldl (fun execution op ↦ execution.bind fun prev ↦
    match op with
    | .inl u => (x.2.1 u).map fun p ↦
      ((p.run prev.1).memory, prev.2.1 ++ [p.probeTrace prev.1], none)
    | .inr q => (x.2.2 q).map fun p ↦
      let r := p.run prev.1
      (r.memory, prev.2.1 ++ [p.probeTrace prev.1], some r.result))
    (x.1.map fun m ↦ (m, [], none))

/-- Replacing each history by its total probe count gives exactly the distribution
`runOperations` used to define amortized cell-probe costs. -/
theorem runWithHistory_map (x : DynamicPrograms U Q A cells width) (ops : List (U ⊕ Q)) :
    (runWithHistory x ops).map (fun r ↦ (r.1, r.2.1.flatten.length, r.2.2)) =
      runOperations x ops := by
  induction ops using List.reverseRecOn with
  | nil => simp [runWithHistory, runOperations, PMF.map_comp, Function.comp_def]
  | append_singleton ops op ih =>
    unfold runWithHistory runOperations at *
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil, ← ih, PMF.map_bind, PMF.bind_map]
    congr 1
    funext prev
    cases op <;> simp [PMF.map_comp, Function.comp_def, Program.length_probeTrace]

/-- Every supported run has exactly one trace per operation. -/
theorem length_of_mem_runWithHistory (x : DynamicPrograms U Q A cells width)
    (ops : List (U ⊕ Q)) {r} (hr : r ∈ (runWithHistory x ops).support) :
    r.2.1.length = ops.length := by
  induction ops using List.reverseRecOn generalizing r with
  | nil =>
    rw [runWithHistory, List.foldl_nil, PMF.mem_support_map_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  | append_singleton ops op ih =>
    rw [runWithHistory, List.foldl_append, List.foldl_cons, List.foldl_nil,
      PMF.mem_support_bind_iff] at hr
    obtain ⟨prev, hp, h⟩ := hr
    have hlen := ih hp
    cases op <;> simp only [PMF.mem_support_map_iff] at h <;>
      obtain ⟨_, _, rfl⟩ := h <;> simp [hlen]

/-- Information transfer between two consecutive blocks of operations. A cell must be
written on the left and read on the right before any right-side write to that cell.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
def informationTransfer (left right : ProbeHistory cells) : Set (Fin cells) :=
  {i | .write i ∈ left.flatten ∧
    ∃ before after, right.flatten = before ++ .read i :: after ∧ Probe.write i ∉ before}

/-- Information transfer at the adjacent one-based time intervals `[a,b]` and `[b+1,c]`.
Invalid endpoints give the empty set.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
def informationTransferAt (h : ProbeHistory cells) (a b c : ℕ) : Set (Fin cells) :=
  {i | 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ h.length ∧
    i ∈ informationTransfer ((h.take b).drop (a - 1)) ((h.take c).drop b)}

/-- The one-based interval definition recovers the transfer between adjacent nonempty
blocks, independently of the operations before and after them. -/
theorem informationTransferAt_append (pre left right post : ProbeHistory cells)
    (hl : left ≠ []) (hr : right ≠ []) :
    informationTransferAt (pre ++ left ++ right ++ post) (pre.length + 1)
      (pre ++ left).length (pre ++ left ++ right).length = informationTransfer left right := by
  unfold informationTransferAt
  rw [Nat.add_sub_cancel, List.take_left, List.drop_left, List.append_assoc (pre ++ left),
    List.take_left, List.drop_left]
  have hl' := List.length_pos_of_ne_nil hl
  have hr' := List.length_pos_of_ne_nil hr
  ext i
  simp only [Set.mem_ofPred_eq, List.length_append]
  exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨by omega, by omega, by omega, by omega, h⟩⟩

/-- A cell is transferred exactly when a left write and a right read have no other
write to that cell between them, including within the two operations themselves. -/
theorem mem_informationTransfer_iff (left right : ProbeHistory cells) (i : Fin cells) :
    i ∈ informationTransfer left right ↔
      ∃ a b c d, left.flatten = a ++ .write i :: b ∧ right.flatten = c ++ .read i :: d ∧
        Probe.write i ∉ b ++ c := by
  constructor
  · rintro ⟨hw, c, d, hr, hc⟩
    obtain ⟨b, a, hl, hb⟩ := List.eq_append_cons_of_mem (List.mem_reverse.mpr hw)
    refine ⟨a.reverse, b.reverse, c, d, ?_, hr, by simp [hb, hc]⟩
    simpa using congrArg List.reverse hl
  · rintro ⟨a, b, c, d, hl, hr, h⟩
    exact ⟨by simp [hl], c, d, hr, fun hw ↦ h (List.mem_append_right b hw)⟩

/-- An information-transfer tree has one leaf per operation, in chronological order.
A fork splits the history into adjacent halves, giving the left child the extra leaf
when the length is odd. It stores the information transfer across this split.

Source: [Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041)][patrascu2005logarithmic]
(not read; unverified) -/
inductive IsInformationTransferTree :
    ProbeHistory cells → BinaryTree (Set (Fin cells)) → Prop where
  /-- A leaf records one time, even if the operation performs no probes. -/
  | leaf (op) : IsInformationTransferTree [op] .nil
  /-- The left and right subtrees represent the two consecutive halves. -/
  | fork {left right l r} (hl : IsInformationTransferTree left l)
      (hr : IsInformationTransferTree right r) (h₁ : right.length ≤ left.length)
      (h₂ : left.length ≤ right.length + 1) :
      IsInformationTransferTree (left ++ right) (.node (informationTransfer left right) l r)

/-- The number of leaves equals the number of operations. -/
theorem IsInformationTransferTree.numLeaves_eq {h : ProbeHistory cells} {t}
    (ht : IsInformationTransferTree h t) : t.numLeaves = h.length := by
  induction ht with
  | leaf => rfl
  | fork _ _ _ _ il ir => simp [il, ir]

private theorem build_tree (h : ProbeHistory cells) (hne : h ≠ []) :
    ∃ t, IsInformationTransferTree h t := by
  by_cases hs : h.length = 1
  · obtain ⟨op, rfl⟩ := List.length_eq_one_iff.mp hs
    exact ⟨_, .leaf op⟩
  have hp := List.length_pos_of_ne_nil hne
  let k := (h.length + 1) / 2
  have hl : (h.take k).length = k := by rw [List.length_take]; unfold k; omega
  have hr : (h.drop k).length = h.length - k := List.length_drop
  obtain ⟨l, il⟩ := build_tree (h.take k) (List.ne_nil_of_length_pos (by omega))
  obtain ⟨r, ir⟩ := build_tree (h.drop k) (List.ne_nil_of_length_pos (by omega))
  exact ⟨_, List.take_append_drop k h ▸ IsInformationTransferTree.fork il ir (by omega) (by omega)⟩
termination_by h.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop]
    omega

/-- An information-transfer tree exists precisely for a nonempty sequence of operations. -/
theorem exists_informationTransferTree_iff (h : ProbeHistory cells) :
    (∃ t, IsInformationTransferTree h t) ↔ h ≠ [] := by
  refine ⟨?_, build_tree h⟩
  rintro ⟨t, ht⟩ rfl
  exact (Nat.ne_of_gt t.numLeaves_pos) ht.numLeaves_eq

end Cslib.Algorithms.Lean.CellProbe
