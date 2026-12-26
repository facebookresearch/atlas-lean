/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Spans

/-!
# Receiver operations and protected commands

A closed receiver has two missing values, its key and its test. Across
a nonempty intervening word the key changes the body so that a test can
replace it by the sorted interval. A fresh key and test enclose each switch
arm, so exposing it backwards presents the test to a closed receiver.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- Consecutive values immediately above `b`, in order. -/
abbrev segment (b n : ℕ) := List.range' (b + 1) n

/-- Adjacent ordered segments concatenate by `List.range'_append`. -/
theorem segment_join (b m n : ℕ) :
    segment b m ++ segment (b + m) n = segment b (m + n) := by
  unfold segment
  rw [show b + m + 1 = b + 1 + 1 * m by omega, List.range'_append]

/-- Body of the closed receiver on the twelve numbers above `b`. -/
def latch (b : ℕ) : List ℕ := Spans.closed.map (b + ·)

/-- Body of the receiver after delivery of the key. -/
def unlocked (b : ℕ) : List ℕ := Spans.opened.map (b + ·)

private def receiver (b : ℕ) (x : List ℕ) (hx : x ≠ []) : Spans :=
  ⟨b, x, [b + 3], [b + 4], hx, by simp, by simp, by simp⟩

/-- Applying the key across any nonempty intervening word replaces the closed
receiver by the unlocked receiver and restores the word. -/
theorem wins_key (b : ℕ) (x s : List ℕ) (hx : x ≠ []) :
    Wins ((b + 10) :: (x ++ latch b ++ s)) ↔ Wins (x ++ unlocked b ++ s) :=
  (receiver b x hx).enter_key s

/-- A closed receiver blocks its test across any nonempty intervening word. -/
theorem blocked (b : ℕ) (x s : List ℕ) (hx : x ≠ []) :
    ¬ Wins ((b + 7) :: (x ++ latch b ++ s)) :=
  (receiver b x hx).test_closed s

/-- Testing an unlocked receiver across a nonempty word replaces its body with
the sorted interval and restores the intervening word. -/
theorem wins_test (b : ℕ) (x s : List ℕ) (hx : x ≠ []) :
    Wins ((b + 7) :: (x ++ unlocked b ++ s)) ↔ Wins (x ++ segment b 12 ++ s) :=
  (receiver b x hx).enter_test s

/-- Commands `cmd` before a nonempty context containing `need` in either orientation
can be replaced by a suffix change from `s` to some `t` satisfying `post`. -/
def Acts (cmd need s : List ℕ) (post : List ℕ → Prop) : Prop :=
  ∀ x : List ℕ, x ≠ [] → Inside need x →
    (Wins (cmd ++ x ++ s) ↔ ∃ t, post t ∧ Wins (x ++ t))

/-- Put a private receiver's key and test around a command sequence. -/
def wrap (b : ℕ) (cmd : List ℕ) := (b + 10) :: (cmd ++ [b + 7])

/-- A reversed wrapped arm cannot win while its receiver is closed, for any
intervening word, remaining text before the receiver, and suffix. -/
theorem wrap_trap (b : ℕ) (cmd x u s : List ℕ) :
    ¬ Wins ((wrap b cmd).reverse ++ x ++ (u ++ latch b ++ s)) := by
  simpa [wrap] using blocked b (cmd.reverse ++ [b + 10] ++ x ++ u) s (by simp)

/-- Given the payload effect on the suffix, wrapping it preserves the
context requirement and adds the sorting of a closed receiver between
arbitrary words `u` and `v` before the affected suffix. -/
theorem Acts.wrapped {cmd need s : List ℕ} {post : List ℕ → Prop} (h : Acts cmd need s post)
    (b : ℕ) (u v : List ℕ) :
    Acts (wrap b cmd) need (u ++ latch b ++ v ++ s)
      (fun t => ∃ z, post z ∧ t = u ++ segment b 12 ++ v ++ z) := by
  intro x hx hi
  have hk := wins_key b (cmd ++ [b + 7] ++ x ++ u) (v ++ s) (by simp)
  have hp := h ([b + 7] ++ x ++ u ++ unlocked b ++ v) (by simp)
    (hi.trans (Or.inl ⟨[b + 7], u ++ unlocked b ++ v, by simp⟩))
  have ht (z : List ℕ) := wins_test b (x ++ u) (v ++ z) (by simp [hx])
  simp only [wrap, List.append_assoc, List.cons_append, List.nil_append] at hk hp ht ⊢
  rw [hk, hp]
  constructor
  · rintro ⟨z, hz, hw⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (ht z).mp hw⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
    exact ⟨z, hz, (ht z).mpr hw⟩


/-- To delay the command at `b + 6`, flank it with tests of two private receivers
and place both keys immediately before those three entries. -/
def delay (b : ℕ) : List ℕ := [b + 43, b + 55, b + 40, b + 6, b + 52]

private theorem protected_cut (b p q : ℕ) (l r before after : List ℕ) :
    ¬ Via (b + 6) (l ++ [p + 7, b + 6, q + 7] ++ r ++ (before ++ latch p ++ after)) := by
  have hb := blocked p (l.reverse ++ [b + 6, q + 7] ++ r ++ before) after (by simp)
  rw [show l ++ [p + 7, b + 6, q + 7] ++ r ++ (before ++ latch p ++ after) =
      (l ++ [p + 7]) ++ (b + 6) :: (q + 7) :: (r ++ before ++ latch p ++ after) by simp,
    via_append]
  exact fun h => hb (by simpa using h.2.2)

private theorem protect_forward (b : ℕ) (l r u s : List ℕ) :
    ¬ Via (b + 6) (l ++ delay b ++ r ++ (u ++ latch (b + 33) ++ latch (b + 45) ++ s)) := by
  simpa [delay] using protected_cut b (b + 33) (b + 45) (l ++ [b + 43, b + 55]) r
    u (latch (b + 45) ++ s)

private theorem protect_backward (b : ℕ) (l r u s : List ℕ) :
    ¬ Via (b + 6)
      (l ++ (delay b).reverse ++ r ++ (u ++ latch (b + 33) ++ latch (b + 45) ++ s)) := by
  simpa [delay] using protected_cut b (b + 45) (b + 33) l ([b + 55, b + 43] ++ r)
    (u ++ latch (b + 33)) s

/-- When the context contains the five-entry delay in either direction, the two
closed receivers block cuts to its hidden command in both orientations of the context. -/
theorem delay_shield (c : Spans) (h : Inside (delay c.base) c.X) (u s : List ℕ) :
    c.Shield (u ++ latch (c.base + 33) ++ latch (c.base + 45) ++ s) := by
  have aux (x l r : List ℕ) (hi : Inside (delay c.base) x) :
      ¬ Via (c.base + 6)
        (l ++ x ++ r ++ (u ++ latch (c.base + 33) ++ latch (c.base + 45) ++ s)) := by
    rcases hi with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · simpa only [List.append_assoc] using protect_forward c.base (l ++ a) (b ++ r) u s
    · simpa only [List.append_assoc] using protect_backward c.base (l ++ a) (b ++ r) u s
  exact fun l r => ⟨aux _ l r h, aux _ l r h.reverse⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
