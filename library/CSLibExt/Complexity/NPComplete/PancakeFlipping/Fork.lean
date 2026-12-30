/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Receiver

/-!
# Two calls to a switch

A switch uses 57 local values in addition to its payloads. Its nine
control values are followed in value order by four twelve-value receivers,
two for the wrapped arms and two for the delay. Under the arm and context
hypotheses the first call selects one arm and the delayed command handles
the other.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- A switch with base `b` and two payloads `A` and `B`. -/
structure Switch where
  b : ℕ
  A : List ℕ
  B : List ℕ

namespace Switch

variable (g : Switch)

/-- Wrapped left arm. -/
def left := wrap (g.b + 9) g.A

/-- Wrapped right arm. -/
def right := wrap (g.b + 21) g.B

/-- Closed receivers for the delayed command. -/
def guards := latch (g.b + 33) ++ latch (g.b + 45)

/-- Initial body and all four closed receivers. -/
def fresh : List ℕ :=
  [g.b + 1] ++ g.left ++ [g.b + 3] ++ g.right ++
  [g.b + 5, g.b + 2, g.b + 7, g.b + 4, g.b + 9] ++
  latch (g.b + 9) ++ latch (g.b + 21) ++ g.guards

/-- Remaining body and arm receivers after consuming the left arm. -/
def usedLeft : List ℕ :=
  [g.b + 1, g.b + 2, g.b + 3] ++ g.right ++
  [g.b + 5, g.b + 4, g.b + 7, g.b + 8, g.b + 9] ++
  segment (g.b + 9) 12 ++ latch (g.b + 21)

/-- Remaining body and arm receivers after consuming the right arm. -/
def usedRight : List ℕ :=
  [g.b + 1] ++ g.left ++
  [g.b + 3, g.b + 4, g.b + 5, g.b + 2, g.b + 7, g.b + 8, g.b + 9] ++
  latch (g.b + 9) ++ segment (g.b + 21) 12

/-- State after the first call with the delay guards still closed. The bit is true
when the right arm has been consumed. -/
def pending (bit : Bool) := (if bit then g.usedRight else g.usedLeft) ++ g.guards

private def spans (x : List ℕ) (hx : x ≠ []) : Spans :=
  ⟨g.b, x, g.left, g.right, hx, by simp [left, wrap], by simp [right, wrap],
    by simp [left, wrap]⟩

private def entryPost (P Q : List ℕ → Prop) (a : ℕ) (t : List ℕ) : Prop :=
  if a = 22 then ∃ z, P z ∧
    t = segment (g.b + 9) 12 ++ latch (g.b + 21) ++ g.guards ++ z
  else ∃ z, Q z ∧ t = latch (g.b + 9) ++ segment (g.b + 21) 12 ++ g.guards ++ z

private theorem entry_rules {x s m n : List ℕ} {P Q : List ℕ → Prop}
    (hx : x ≠ []) (hd : Inside (delay g.b) x) (hm : Inside m x) (hn : Inside n x)
    (ha : Acts g.A m s P) (hb : Acts g.B n s Q) :
    (g.spans x hx).Rules (latch (g.b + 9) ++ latch (g.b + 21) ++ g.guards ++ s)
      [22, 24] false true (g.entryPost P Q) := by
  constructor
  · simp
  · intro a h v hv hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have h := ha.wrapped (g.b + 9) [] (latch (g.b + 21) ++ g.guards) v hv (hm.trans hi)
      simp only [entryPost, ↓reduceIte, List.append_assoc]
      simpa only [List.append_assoc, List.nil_append] using! h
    · have h := hb.wrapped (g.b + 21) (latch (g.b + 9)) g.guards v hv (hn.trans hi)
      simp only [entryPost, show (24 : ℕ) ≠ 22 by decide, ↓reduceIte]
      exact h
  · intro a h v _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simpa only [List.append_assoc, List.nil_append] using!
        wrap_trap (g.b + 9) g.A v [] (latch (g.b + 21) ++ g.guards ++ s)
    · simpa only [List.append_assoc] using!
        wrap_trap (g.b + 21) g.B v (latch (g.b + 9)) (g.guards ++ s)
  · intro _ a _ t ht
    unfold entryPost at ht
    split at ht <;> obtain ⟨z, _, rfl⟩ := ht
    · simpa only [guards, List.append_assoc] using! delay_shield (g.spans x hx) hd
        (segment (g.b + 9) 12 ++ latch (g.b + 21)) z
    · simpa only [guards, List.append_assoc] using! delay_shield (g.spans x hx) hd
        (latch (g.b + 9) ++ segment (g.b + 21) 12) z

/-- Suppose the nonempty context contains the delay and both required
words up to reversal, and the payloads act according to `P` and `Q`.
The first call wins exactly when one can choose a payload effect that
leaves a winning continuation with its pending state and restored context. -/
theorem entry {x s m n : List ℕ} {P Q : List ℕ → Prop}
    (hx : x ≠ []) (hd : Inside (delay g.b) x) (hm : Inside m x) (hn : Inside n x)
    (ha : Acts g.A m s P) (hb : Acts g.B n s Q) :
    Wins ((g.b + 8) :: (x ++ g.fresh ++ s)) ↔
      (∃ t, P t ∧ Wins (x ++ g.pending false ++ t)) ∨
      (∃ t, Q t ∧ Wins (x ++ g.pending true ++ t)) := by
  have he := (g.spans x hx).choose (g.entry_rules hx hd hm hn ha hb)
  simp only [entryPost, show (24 : ℕ) ≠ 22 by decide, ↓reduceIte] at he
  simp only [fresh, pending, usedLeft, usedRight, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  rw [show (g.spans x hx).expand (8 :: 20 :: Spans.fork) =
        (g.b + 8) :: (x ++ ([g.b + 1] ++ (g.left ++ ([g.b + 3] ++
          (g.right ++ [g.b + 5, g.b + 2, g.b + 7, g.b + 4, g.b + 9]))))) by rfl,
      show (g.spans x hx).expand (20 :: Spans.afterA) =
        x ++ ([g.b + 1, g.b + 2, g.b + 3] ++ (g.right ++
          [g.b + 5, g.b + 4, g.b + 7, g.b + 8, g.b + 9])) by rfl,
      show (g.spans x hx).expand (20 :: Spans.afterB) =
        x ++ ([g.b + 1] ++ (g.left ++
          [g.b + 3, g.b + 4, g.b + 5, g.b + 2, g.b + 7, g.b + 8, g.b + 9])) by rfl] at he
  simp only [List.append_assoc, List.cons_append] at he
  refine he.trans ?_
  apply or_congr
  · constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
      exact ⟨z, hz, hw⟩
    · rintro ⟨z, hz, hw⟩
      exact ⟨_, ⟨z, hz, rfl⟩, hw⟩
  · constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
      exact ⟨z, hz, hw⟩
    · rintro ⟨z, hz, hw⟩
      exact ⟨_, ⟨z, hz, rfl⟩, hw⟩


/-- After the left arm, suppose the right arm acts according to `P` and
the nonempty context contains its required word up to reversal. Command
6 wins exactly when some output of `P` leaves a winning continuation
with the context `x` followed by the sorted switch values `g.b + 1` through
`g.b + 33`, then the unchanged word `d` and that output. -/
theorem finishLeft {x n s : List ℕ} {P : List ℕ → Prop} (d : List ℕ)
    (hx : x ≠ []) (hn : Inside n x) (h : Acts g.B n s P) :
    Wins ((g.b + 6) :: (x ++ g.usedLeft ++ d ++ s)) ↔
      ∃ z, P z ∧ Wins (x ++ segment g.b 33 ++ d ++ z) := by
  let R := fun (_ : ℕ) (t : List ℕ) => ∃ z, P z ∧
    t = segment (g.b + 9) 12 ++ segment (g.b + 21) 12 ++ d ++ z
  have hr : (g.spans x hx).Rules
      (segment (g.b + 9) 12 ++ latch (g.b + 21) ++ d ++ s) [24] false false R := by
    constructor
    · simp
    · intro a ha v hv hi
      obtain rfl := List.mem_singleton.mp ha
      simpa only [R, List.nil_append, List.append_assoc] using!
        h.wrapped (g.b + 21) (segment (g.b + 9) 12) d v hv (hn.trans hi)
    · intro a ha v _
      obtain rfl := List.mem_singleton.mp ha
      simpa only [List.nil_append, List.append_assoc] using!
        wrap_trap (g.b + 21) g.B v (segment (g.b + 9) 12) (d ++ s)
    · simp
  have he := (g.spans x hx).finishA hr
  rw [show (g.spans x hx).expand (6 :: 20 :: Spans.afterA) =
        (g.b + 6) :: (x ++ ([g.b + 1, g.b + 2, g.b + 3] ++ (g.right ++
          [g.b + 5, g.b + 4, g.b + 7, g.b + 8, g.b + 9]))) by rfl,
      show (g.spans x hx).expand (20 :: List.range' 1 9) = x ++ segment g.b 9 by rfl] at he
  rw [show segment g.b 33 = segment g.b 9 ++ segment (g.b + 9) 12 ++
      segment (g.b + 21) 12 by rfl]
  simp only [R, List.append_assoc, List.cons_append] at he
  simp only [usedLeft, List.append_assoc]
  refine he.trans ?_
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
    exact ⟨z, hz, hw⟩
  · rintro ⟨z, hz, hw⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hw⟩

/-- After the right arm, suppose the left arm acts according to `P` and
the nonempty context contains its required word up to reversal. Command
6 wins exactly when some output of `P` leaves a winning continuation
with the context `x` followed by the sorted switch values `g.b + 1` through
`g.b + 33`, then the unchanged word `d` and that output. -/
theorem finishRight {x n s : List ℕ} {P : List ℕ → Prop} (d : List ℕ)
    (hx : x ≠ []) (hn : Inside n x) (h : Acts g.A n s P) :
    Wins ((g.b + 6) :: (x ++ g.usedRight ++ d ++ s)) ↔
      ∃ z, P z ∧ Wins (x ++ segment g.b 33 ++ d ++ z) := by
  let R := fun (_ : ℕ) (t : List ℕ) => ∃ z, P z ∧
    t = segment (g.b + 9) 12 ++ segment (g.b + 21) 12 ++ d ++ z
  have hr : (g.spans x hx).Rules
      (latch (g.b + 9) ++ segment (g.b + 21) 12 ++ d ++ s) [22] false false R := by
    constructor
    · simp
    · intro a ha v hv hi
      obtain rfl := List.mem_singleton.mp ha
      simpa only [R, List.nil_append, List.append_assoc] using!
        h.wrapped (g.b + 9) [] (segment (g.b + 21) 12 ++ d) v hv (hn.trans hi)
    · intro a ha v _
      obtain rfl := List.mem_singleton.mp ha
      simpa only [List.nil_append, List.append_assoc] using!
        wrap_trap (g.b + 9) g.A v [] ((segment (g.b + 21) 12 ++ d) ++ s)
    · simp
  have he := (g.spans x hx).finishB hr
  rw [show (g.spans x hx).expand (6 :: 20 :: Spans.afterB) =
        (g.b + 6) :: (x ++ ([g.b + 1] ++ (g.left ++
          [g.b + 3, g.b + 4, g.b + 5, g.b + 2, g.b + 7, g.b + 8, g.b + 9]))) by rfl,
      show (g.spans x hx).expand (20 :: List.range' 1 9) = x ++ segment g.b 9 by rfl] at he
  rw [show segment g.b 33 = segment g.b 9 ++ segment (g.b + 9) 12 ++
      segment (g.b + 21) 12 by rfl]
  simp only [R, List.append_assoc, List.cons_append] at he
  simp only [usedRight, List.append_assoc]
  refine he.trans ?_
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
    exact ⟨z, hz, hw⟩
  · rintro ⟨z, hz, hw⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hw⟩

end Switch

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
