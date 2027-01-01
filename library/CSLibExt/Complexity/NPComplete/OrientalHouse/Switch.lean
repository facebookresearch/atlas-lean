/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Force
public import Mathlib.Logic.Equiv.Fin.Rotate
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockMetricRealize
import MathlibExt.Combinatorics.VariableRingCovers

/-!
# The two matchings of an ORIENTAL HOUSE switch

A switch has two rows of twice its width in cells. Read the pairs clockwise,
starting at the top left. Each pair has a sending cell followed by a receiving
cell. A spoke fixes one edge at every cell. The clues on the interior of the
top row forbid an interior vertical domino, leaving the two matchings of the
perimeter. Rows and directions here refer to the unrotated frame.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

variable {i : OrientalHouseInstance} {w : ℕ}

/-- An arrow on a visit is blank or agrees with one of the two boundary steps. -/
def Covered (d a b : ℕ) : Prop := d = 0 ∨ d = a ∨ d = b

namespace Switch

/-- Clockwise numbering of the sending cells, in local (row, column) coordinates. -/
def source (j : Fin (2 * w)) : ℕ × ℕ :=
  if j.val < w then (0, 2 * j.val) else (1, 2 * (2 * w - 1 - j.val) + 1)

/-- Clockwise numbering of the receiving cells, in local (row, column) coordinates. -/
def sink (j : Fin (2 * w)) : ℕ × ℕ :=
  if j.val < w then (0, 2 * j.val + 1) else (1, 2 * (2 * w - 1 - j.val))

/-- Entrance direction on the forced spoke at a receiving cell. -/
def incoming (u : Frame) (j : Fin (2 * w)) := if j.val < w then u.s else u.n

/-- Exit direction on the forced spoke at a sending cell. -/
def outgoing (u : Frame) (j : Fin (2 * w)) := if j.val < w then u.n else u.s

/-- Clues on the interior odd columns in the top row. -/
def sinkClue (u : Frame) (j : Fin (2 * w)) := if j.val + 1 < w then u.n else 0

/-- Clues on the interior even columns in the top row. -/
def sourceClue (u : Frame) (j : Fin (2 * w)) :=
  if 0 < j.val ∧ j.val < w then u.s else 0

/-- Orthogonal adjacency in a two-row rectangle. -/
def near (x y : ℕ × ℕ) : Prop :=
  x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2) ∨ x.1 ≠ y.1 ∧ x.2 = y.2

/-- The ordinary and wraparound cases of `ClosestSearch.finRotate_val` at a slot index. -/
theorem next_spec {n : ℕ} (j : Fin n) :
    ((finRotate n j).val = j.val + 1 ∧ j.val + 1 < n) ∨
    ((finRotate n j).val = 0 ∧ j.val + 1 = n) := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [Cslib.Complexity.PermutationConsensus.ClosestSearch.finRotate_val,
      Cslib.Complexity.PermutationConsensus.ClosestSearch.natNext]
    split <;> omega

/-- Among adjacent receiving and sending cells of one switch, simultaneous
coverage of both clues by the two spokes is equivalent to pairing within
the same slot or advancing by one clockwise slot. -/
theorem allowed (u : Frame) (j k : Fin (2 * w)) :
    near (sink j) (source k) ∧
      Covered (sinkClue u j) (incoming u j) (outgoing u k) ∧
      Covered (sourceClue u k) (incoming u j) (outgoing u k) ↔
    k = j ∨ k = finRotate (2 * w) j := by
  have h := next_spec j
  have hn : u.n ≠ 0 ∧ u.s ≠ 0 ∧ u.n ≠ u.s := by have := u.rotation; omega
  simp only [near, sink, source, sinkClue, sourceClue, incoming, outgoing, Fin.ext_iff]
  split_ifs <;> simp only [Covered, true_and, or_true, true_or, and_true] <;> omega

/-- Off connects each receiving cell to its own sending cell. On connects it
to the next sending cell clockwise. -/
def setting (n : ℕ) (on : Bool) : Equiv.Perm (Fin n) :=
  if on then finRotate n else Equiv.refl _

/-- Specialize `VariableRing.cover_iff` to the cyclic order of the switch slots. -/
private lemma uniform {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    (h : ∀ j, f j = j ∨ f j = finRotate n j) :
    ∃ on, ∀ j, f j = setting n on j := by
  let m (i : Fin n) := decide (f i ≠ i)
  have eq : VariableRing.destination (finRotate n) m = f := by
    funext i
    simp only [VariableRing.destination, m, decide_eq_true_eq]
    split
    · next ne => exact ((h i).resolve_left ne).symm
    · next e => exact (not_ne_iff.mp e).symm
  have orbit (i j : Fin n) : ∃ k : ℕ, (finRotate n)^[k] i = j := by
    have : NeZero n := i.neZero
    exact ⟨(j - i).val, by rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]⟩
  rcases (VariableRing.cover_iff _ orbit m).mp (eq.symm ▸ hf) with off | on
  · exact ⟨false, fun i => by simpa [m, setting] using off i⟩
  exact ⟨true, fun i => (h i).resolve_left (of_decide_eq_true (on i))⟩

/-- A two-row switch in the given frame. Its receiving and sending cells are
distinct within each family and share a label across every pair. Adjacency
between families is measured in local coordinates. -/
structure Hub (i : OrientalHouseInstance) (u : Frame) (w : ℕ) where
  recv : Fin (2 * w) → Cell i
  send : Fin (2 * w) → Cell i
  recv_inj : Function.Injective recv
  send_inj : Function.Injective send
  internal (j) : coords (recv j) ≠ i.2.1
  same (j k) : (entry i (recv j)).1 = (entry i (send k)).1
  clueIn (j) : (entry i (recv j)).2 = sinkClue u j
  clueOut (j) : (entry i (send j)).2 = sourceClue u j
  grid (j k) : (∃ d, MovesInDirection (recv j) (send k) d) ↔ near (sink j) (source k)

variable {u : Frame} (H : Hub i u w)

/-- The two boundary steps at each slot are used and cross the switch label.
Any other possible destination of a receiving cell is the start or already has
its predecessor fixed by the surrounding wires. -/
structure Spokes (r : Trace i) : Prop where
  enter (j) : ∃ x, r.time x + 1 = r.time (H.recv j) ∧
    (entry i x).1 ≠ (entry i (H.recv j)).1 ∧ MovesInDirection x (H.recv j) (incoming u j)
  leave (k) : ∃ x, r.time (H.send k) + 1 = r.time x ∧
    (entry i (H.send k)).1 ≠ (entry i x).1 ∧ MovesInDirection (H.send k) x (outgoing u k)
  blocked (j) (y : Cell i) (d) : MovesInDirection (H.recv j) y d →
    (∀ k, y ≠ H.send k) → coords y = i.1 ∨ ∃ z, z ≠ H.recv j ∧ r.time z + 1 = r.time y

private theorem match_slot (r : Trace i) (hr : Spokes H r) (j : Fin (2 * w)) :
    ∃ k, r.time (H.recv j) + 1 = r.time (H.send k) ∧ (k = j ∨ k = finRotate _ j) := by
  obtain ⟨y, hy⟩ := r.next _ (H.internal j)
  obtain ⟨k, rfl⟩ : ∃ k, y = H.send k := by
    by_contra! h
    rcases hr.blocked j y _ (r.step hy).1 h with hs | ⟨z, hz, hzy⟩
    · have := (r.start hs).1
      omega
    · exact hz (r.inj (Nat.succ.inj (hzy.trans hy.symm)))
  refine ⟨k, hy, (allowed u j k).mp ⟨(H.grid j k).mp ⟨_, (r.step hy).1⟩, ?_⟩⟩
  obtain ⟨x, hx, hl, hm⟩ := hr.enter j
  obtain ⟨z, hz, hl', hm'⟩ := hr.leave k
  have hfirst : (r.v (H.recv j)).first = incoming u j := by
    rw [(r.cross hx hl).2, ← (r.step hx).2]
    exact (r.step hx).1.code hm
  have hlast : (r.v (H.send k)).last = outgoing u k := by
    rw [(r.cross hz hl').1]
    exact (r.step hz).1.code hm'
  obtain ⟨h₁, h₂⟩ := r.join hy (H.same j k)
  have cover (a : Cell i) : Covered (entry i a).2 (r.v a).first (r.v a).last := by
    by_cases e : (entry i a).2 = 0
    · exact .inl e
    exact .inr ((r.clue a e).imp Eq.symm Eq.symm)
  have hi := cover (H.recv j)
  have ho := cover (H.send k)
  rw [H.clueIn, hfirst, h₂, hlast] at hi
  rw [H.clueOut, ← h₁, hfirst, hlast] at ho
  exact ⟨hi, ho⟩

/-- In a solution with both spokes forced at each slot and the other
neighboring cells blocked, all internal steps use one switch setting. -/
theorem forced (r : Trace i) (hr : Spokes H r) :
    ∃ on, ∀ j, r.time (H.recv j) + 1 = r.time (H.send (setting (2 * w) on j)) := by
  choose f he hf using match_slot H r hr
  have hi : Function.Injective f := by
    intro j k heq
    exact H.recv_inj (r.inj (Nat.succ.inj ((he j).trans (heq ▸ (he k).symm))))
  obtain ⟨on, hm⟩ := uniform f hi hf
  exact ⟨on, fun j => hm j ▸ he j⟩

/-- Conversely, either switch setting gives adjacent same-label dominoes,
with both clues satisfied by the incoming and outgoing spokes. -/
theorem valid (on : Bool) (j : Fin (2 * w)) :
    let k := setting (2 * w) on j
    (∃ d, MovesInDirection (H.recv j) (H.send k) d) ∧
      (entry i (H.recv j)).1 = (entry i (H.send k)).1 ∧
      Covered (entry i (H.recv j)).2 (incoming u j) (outgoing u k) ∧
      Covered (entry i (H.send k)).2 (incoming u j) (outgoing u k) := by
  intro k
  rw [H.grid, H.clueIn, H.clueOut]
  have hh := (allowed u j k).mpr (by cases on <;> simp [k, setting])
  exact ⟨hh.1, H.same j k, hh.2⟩

end Switch

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
