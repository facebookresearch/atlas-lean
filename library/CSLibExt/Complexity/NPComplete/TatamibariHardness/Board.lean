/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Sweep

/-!
# One common assignment for all clauses

A short row supplies a fresh false accumulator and another tests the returned bit
for truth. Their outer contacts on that lane are absent. Thus only the variables
cross from one clause to the next. At the very top and bottom of the full board
the variable ends are free, since there is no neighboring row beyond the boundary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- An empty first lane followed by the `v.length` variable lanes. -/
def assignmentPorts (v : List Bool) : Contacts := List.replicate 64 none ++ external v

/-- The row at the beginning (`false`) or end (`true`) of a clause. -/
def limitRow (n : ℕ) (b : Bool) :=
  ((pin b b).padRow 31 30).beside (lanes 64 32 32 n)

/-- Each limit row is one tile high and has `n + 1` lanes of width 64. -/
theorem limit_size (n : ℕ) (b : Bool) :
    (limitRow n b).width = 64 * (n + 1) ∧ (limitRow n b).height = 1 := by
  simp only [limitRow, beside, padRow, blanks, pin, line, lanes_width, List.length_cons,
    List.length_nil, and_true]
  omega

private theorem edges (b : Bool) :
    ((pin b b).padRow 31 30).Realizes (fun u v =>
      u = (if b then atPort 64 32 true else List.replicate 64 none) ∧
      v = (if b then List.replicate 64 none else atPort 64 32 false)) := by
  apply ((pin_realizes b b).padRow rfl 31 30).congr
  intro u v
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    cases b <;> exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    cases b <;> exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem limit_realizes (n : ℕ) (b : Bool) :
    (limitRow n b).Realizes (fun u v => ∃ l : List Bool, l.length = n ∧
      u = (if b then external (true :: l) else assignmentPorts l) ∧
      v = (if b then assignmentPorts l else external (false :: l))) := by
  apply ((edges b).beside (lanes_drive (w := 64) (x := 32) (by decide) 32 n).realizes
    (lanes_height ..).symm).congr
  intro u v
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨l, hl, rfl, rfl⟩, rfl, rfl⟩
    cases b <;> exact ⟨l, hl, rfl, rfl⟩
  · rintro ⟨l, hl, rfl, rfl⟩
    cases b <;> exact ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨l, hl, rfl, rfl⟩, rfl, rfl⟩

private theorem var_fixed {n : ℕ} {v w : List Bool} (hv : v.length = n) (hw : w.length = n) :
    (assignmentPorts v).map Option.isSome = (assignmentPorts w).map Option.isSome := by
  simp only [assignmentPorts, List.map_append, (straight_drives n).fixed v w hv hw]

private theorem var_inj {n : ℕ} {v w : List Bool} (hv : v.length = n) (hw : w.length = n)
    (he : assignmentPorts v = assignmentPorts w) : v = w := by
  apply (straight_drives n).unique v w hv hw
  simpa only [assignmentPorts, List.append_cancel_left_eq] using he

private theorem start_drive (n : ℕ) :
    (limitRow n false).Drives (fun v : List Bool => v.length = n) assignmentPorts
      (fun v => external (false :: v)) :=
  ⟨limit_realizes n false, fun _ _ => var_fixed, fun _ _ => var_inj⟩

/-- The reset, full sweep and final test for one row of optional polarities. -/
def clauseBlock (n : ℕ) (p : ℕ → Option Bool) :=
  ((limitRow n false).stack (sweep p 0 n)).stack (limitRow n true)

/-- Height in tile rows, including the two single-row constraints. -/
def clauseHeight (n : ℕ) := 1 + 109 * (2 * n + 1) + 1

/-- The clause block occupies `n+1` lanes and `clauseHeight n` rows. -/
theorem clause_size (n : ℕ) (p : ℕ → Option Bool) :
    (clauseBlock n p).width = 64 * (n + 1) ∧ (clauseBlock n p).height = clauseHeight n := by
  simp [clauseBlock, stack, (limit_size n false).1, (limit_size n false).2, (limit_size n true).2,
    (sweep_size p 0 n).2, clauseHeight]

/-- A clause block passes through exactly the length-`n` assignments on which its
sweep, starting from false, returns true. -/
theorem clause_drives (n : ℕ) (p : ℕ → Option Bool) :
    (clauseBlock n p).Drives (fun v : List Bool => v.length = n ∧ accumulate p 0 false v)
      assignmentPorts assignmentPorts where
  fixed := fun _ _ hv hw => var_fixed hv.1 hw.1
  unique := fun _ _ hv hw => var_inj hv.1 hw.1
  realizes := by
    have hw := (limit_size n false).1.trans (by simpa using (sweep_size p 0 n).1.symm :
      64 * (n + 1) = (sweep p 0 n).width)
    have h := (start_drive n).stack (sweep_drives p n) hw (fun v => (false, v))
      (fun _ hv => hv) (fun _ _ => rfl)
    have width : ((limitRow n false).stack (sweep p 0 n)).width = (limitRow n true).width :=
      (limit_size n false).1.trans (limit_size n true).1.symm
    apply (h.realizes.stack (limit_realizes n true) width ?_).congr
    · intro i o
      constructor
      · rintro ⟨_, ⟨v, hv, rfl, rfl⟩, w, hw, eq, rfl⟩
        have inj := (straight_drives (n + 1)).unique (accumulate p 0 false v :: v) (true :: w)
          (by simp [hv]) (by simp [hw]) eq
        obtain ⟨ha, rfl⟩ := List.cons.inj inj
        exact ⟨v, ⟨hv, ha⟩, rfl, rfl⟩
      · rintro ⟨v, ⟨hv, ha⟩, rfl, rfl⟩
        refine ⟨_, ⟨v, hv, rfl, rfl⟩, v, hv, ?_, rfl⟩
        change external (accumulate p 0 false v :: v) = external (true :: v)
        rw [ha]
    · rintro _ _ _ _ ⟨v, hv, rfl, rfl⟩ ⟨w, hw, rfl, rfl⟩
      exact (straight_drives (n + 1)).fixed (accumulate p 0 false v :: v) (true :: w)
        (by simp [hv]) (by simp [hw])

/-- Stack the first `m` clauses of the polarity matrix below one row of free
variable contacts. The extra first lane is blank in that initial row. -/
def board (n : ℕ) (p : ℕ → ℕ → Option Bool) : ℕ → Block
  | 0 => (blanks 64).beside (lanes 64 32 32 n)
  | m + 1 => (board n p m).stack (clauseBlock n (p m))

/-- A board for `n` variables and `m` clauses has one initial row, then
`clauseHeight n` rows per clause. Its width is `64 * (n + 1)`. -/
theorem board_size (n : ℕ) (p : ℕ → ℕ → Option Bool) (m : ℕ) :
    (board n p m).width = 64 * (n + 1) ∧ (board n p m).height = 1 + clauseHeight n * m := by
  induction m with
  | zero =>
    simp only [board, beside, blanks, lanes_width, Nat.mul_zero, Nat.add_zero, and_true]
    omega
  | succ m ih =>
    simp only [board, stack, ih.1, ih.2, (clause_size n (p m)).2, Nat.mul_succ, Nat.add_assoc,
      and_true]

/-- The board preserves a common assignment of `n` bits
across its external contacts. The allowed lists are precisely the assignments for which
all `m` clause sweeps return true. -/
theorem board_drives (n : ℕ) (p : ℕ → ℕ → Option Bool) (m : ℕ) :
    (board n p m).Drives
      (fun v : List Bool => v.length = n ∧ ∀ i < m, accumulate (p i) 0 false v)
      assignmentPorts assignmentPorts := by
  induction m with
  | zero =>
    refine ⟨?_, fun _ _ hv hw => var_fixed hv.1 hw.1, fun _ _ hv hw => var_inj hv.1 hw.1⟩
    apply ((blanks_realizes 64).beside
      (lanes_drive (w := 64) (x := 32) (by decide) 32 n).realizes (lanes_height ..).symm).congr
    intro i o
    constructor
    · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨v, hv, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨v, ⟨hv, by simp⟩, rfl, rfl⟩
    · rintro ⟨v, ⟨hv, _⟩, rfl, rfl⟩
      exact ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨v, hv, rfl, rfl⟩, rfl, rfl⟩
  | succ m ih =>
    refine ⟨?_, fun _ _ hv hw => var_fixed hv.1 hw.1, fun _ _ hv hw => var_inj hv.1 hw.1⟩
    have he := (board_size n p m).1.trans (clause_size n (p m)).1.symm
    apply (ih.realizes.stack (clause_drives n (p m)).realizes he ?_).congr
    · intro i o
      constructor
      · rintro ⟨_, ⟨v, ⟨hv, hs⟩, rfl, rfl⟩, w, ⟨hw, ht⟩, eq, rfl⟩
        have := var_inj hv hw eq
        subst w
        refine ⟨v, ⟨hv, ?_⟩, rfl, rfl⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact hs j h
        exact ht
      · rintro ⟨v, ⟨hv, hs⟩, rfl, rfl⟩
        exact ⟨_, ⟨v, ⟨hv, fun j hj => hs _ (by omega)⟩, rfl, rfl⟩,
          v, ⟨hv, hs m (by omega)⟩, rfl, rfl⟩
    · rintro _ _ _ _ ⟨v, ⟨hv, _⟩, rfl, rfl⟩ ⟨w, ⟨hw, _⟩, rfl, rfl⟩
      exact var_fixed hv hw

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
