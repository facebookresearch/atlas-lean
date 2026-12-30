/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Fork

/-!
# Executing the delayed command

The delay begins with two keys, one per guard. The first test precedes the
command and the second follows it. After the second test the switch and all
four receivers form a single ordered interval.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- The empty requirement holds in every context. -/
theorem inside_nil (x : List ℕ) : Inside [] x := Or.inl List.nil_infix

/-- Containing a nonempty word in either direction implies nonemptiness. -/
theorem Inside.nonempty {u x : List ℕ} (h : Inside u x) (hu : u ≠ []) : x ≠ [] := by
  rcases h with h | h
  · exact h.ne_nil hu
  · exact h.ne_nil (by simpa using hu)

/-- Adding a prefix and suffix preserves a contiguous occurrence. -/
theorem Inside.extend {u x : List ℕ} (h : Inside u x) (l r : List ℕ) :
    Inside u (l ++ x ++ r) := h.trans (Or.inl ⟨l, r, rfl⟩)

/-- Containment up to reversal passes to any contiguous subword. -/
theorem Inside.part {x l u r : List ℕ} (h : Inside (l ++ u ++ r) x) :
    Inside u x := Inside.trans (Or.inl ⟨l, r, rfl⟩) h

namespace Switch

variable (g : Switch)

private theorem first_guards (x u s : List ℕ) :
    Wins (delay g.b ++ x ++ u ++ g.guards ++ s) ↔
      Wins ((g.b + 6) :: (g.b + 52) :: (x ++ u ++ segment (g.b + 33) 12 ++
        unlocked (g.b + 45) ++ s)) := by
  have h₁ := wins_key (g.b + 33)
    ([g.b + 55, g.b + 40, g.b + 6, g.b + 52] ++ x ++ u) (latch (g.b + 45) ++ s)
    (by simp)
  have h₂ := wins_key (g.b + 45)
    ([g.b + 40, g.b + 6, g.b + 52] ++ x ++ u ++ unlocked (g.b + 33)) s (by simp)
  have h₃ := wins_test (g.b + 33) ([g.b + 6, g.b + 52] ++ x ++ u)
    (unlocked (g.b + 45) ++ s) (by simp)
  simp only [delay, guards, List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

private theorem last_guard (x s : List ℕ) :
    Wins ((g.b + 52) :: (x ++ segment g.b 33 ++ segment (g.b + 33) 12 ++
      unlocked (g.b + 45) ++ s)) ↔ Wins (x ++ segment g.b 57 ++ s) := by
  rw [List.append_assoc x (segment g.b 33), segment_join]
  have hx : x ++ segment g.b 45 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [segment] at this
  exact (wins_test (g.b + 45) _ s hx).trans (by
    rw [List.append_assoc x (segment g.b 45), segment_join])

/-- Suppose the unplayed arm acts according to `P` and the context
contains its required word up to reversal. The delayed call wins exactly
when an output of `P` leaves a winning continuation with the context
restored and all 57 positions sorted. -/
theorem second {x n s : List ℕ} {P : List ℕ → Prop} (bit : Bool) (hn : Inside n x)
    (h : Acts (if bit then g.A else g.B) n s P) :
    Wins (delay g.b ++ x ++ g.pending bit ++ s) ↔
      ∃ z, P z ∧ Wins (x ++ segment g.b 57 ++ z) := by
  unfold pending
  rw [← List.append_assoc (delay g.b ++ x), first_guards]
  let d := segment (g.b + 33) 12 ++ unlocked (g.b + 45)
  have he : Inside n ((g.b + 52) :: x) := hn.trans (Or.inl ⟨[g.b + 52], [], by simp⟩)
  have hf : Wins ((g.b + 6) :: ((g.b + 52) :: x ++
      (if bit then g.usedRight else g.usedLeft) ++ d ++ s)) ↔
      ∃ z, P z ∧ Wins ((g.b + 52) :: x ++ segment g.b 33 ++ d ++ z) := by
    cases bit
    · exact g.finishLeft d (by simp) he h
    · exact g.finishRight d (by simp) he h
  simp only [d, List.cons_append, List.append_assoc] at hf ⊢
  rw [hf]
  apply exists_congr
  intro z
  exact and_congr_right fun _ => by simpa only [List.append_assoc] using! g.last_guard x z

end Switch


/-- A group of stores accessed twice. The index `α` names the possible states
between the two calls. -/
structure Device (α : Type) where
  start : List ℕ
  stop : List ℕ
  initial : List ℕ
  middle : α → List ℕ
  finalStore : List ℕ

namespace Device

variable {α : Type} (d : Device α)

/-- Calling the device with its stop word suspended in the context chooses a
middle state and a suffix according to `R`, then restores the context. -/
def Begins (s : List ℕ) (R : α → List ℕ → Prop) : Prop :=
  ∀ x, Inside d.stop x → (Wins (d.start ++ x ++ d.initial ++ s) ↔
    ∃ a t, R a t ∧ Wins (x ++ d.middle a ++ t))

/-- The stop word at state `a` leaves the final store and changes the suffix
according to `P`, restoring the intervening text. -/
def Ends (a : α) (s : List ℕ) (P : List ℕ → Prop) : Prop :=
  ∀ x, Wins (d.stop ++ x ++ d.middle a ++ s) ↔ ∃ t, P t ∧ Wins (x ++ d.finalStore ++ t)

end Device

namespace Switch

variable (g : Switch)

/-- A single switch as a binary choice. -/
def binary : Device Bool :=
  ⟨[g.b + 8], delay g.b, g.fresh, g.pending, segment g.b 57⟩

/-- The first call chooses the selected arm when each arm acts without any further
context requirement. -/
theorem binary_begins {s : List ℕ} {R : Bool → List ℕ → Prop}
    (h : ∀ bit : Bool, Acts (if bit then g.B else g.A) [] s (R bit)) :
    g.binary.Begins s R := by
  intro x hx
  have he := g.entry (x := x) (hx.nonempty (by simp [binary, delay])) hx
    (inside_nil x) (inside_nil x) (h false) (h true)
  refine he.trans ?_
  exact ⟨fun h => h.elim (fun h' => ⟨false, h'⟩) (fun h' => ⟨true, h'⟩), by
    rintro ⟨b, h'⟩
    cases b
    · exact Or.inl h'
    · exact Or.inr h'⟩

/-- The second call plays the opposite arm when it has no further context requirement. -/
theorem binary_ends {s : List ℕ} {P : List ℕ → Prop} (bit : Bool)
    (h : Acts (if bit then g.A else g.B) [] s P) : g.binary.Ends bit s P :=
  fun x => g.second bit (inside_nil x) h

end Switch

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
