/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Guard

/-!
# Nested switches and sequences of calls

The right arm of an outer switch can invoke a second switch. Both delayed calls
stay suspended during entry. In the completion phase the two delays are adjacent,
with the outer one first. This implements three possible first payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- A command with no context requirement can pass over a fixed part of the
suffix, restoring that part on every return. -/
theorem Acts.skip {cmd s : List ℕ} {P : List ℕ → Prop} (h : Acts cmd [] s P)
    (u : List ℕ) : Acts cmd [] (u ++ s) (fun t => ∃ z, P z ∧ t = u ++ z) := by
  intro x hx _
  have he := h (x ++ u) (by simp [hx]) (inside_nil _)
  simp only [List.append_assoc] at he ⊢
  rw [he]
  exact ⟨fun ⟨z, hz, hw⟩ => ⟨_, ⟨z, hz, rfl⟩, hw⟩, by
    rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
    exact ⟨z, hz, hw⟩⟩

/-- A device with three payloads and an interval starting just above `b`. -/
structure Triple where
  b : ℕ
  one : List ℕ
  two : List ℕ
  three : List ℕ

namespace Triple

variable (g : Triple)

/-- The inner switch chooses between the second and third payloads. -/
def inner : Switch := ⟨g.b + 57, g.two, g.three⟩

/-- The outer switch chooses the first payload or invokes the inner switch. -/
def outer : Switch := ⟨g.b, g.one, [g.inner.b + 8]⟩

/-- `none` denotes the first payload. A bit denotes a choice by the inner switch. -/
def device : Device (Option Bool) where
  start := [g.b + 8]
  stop := delay g.b ++ delay g.inner.b
  initial := g.outer.fresh ++ g.inner.fresh
  middle
    | none => g.outer.pending false ++ g.inner.fresh
    | some a => g.outer.pending true ++ g.inner.pending a
  finalStore := segment g.b 114

private theorem invoke {s : List ℕ} {R : Bool → List ℕ → Prop}
    (h : g.inner.binary.Begins s R) :
    Acts g.outer.B (delay g.inner.b) (g.inner.fresh ++ s)
      (fun t => ∃ a z, R a z ∧ t = g.inner.pending a ++ z) := by
  intro x _ hx
  have he := h x hx
  simp only [Switch.binary, List.append_assoc] at he
  simp only [List.append_assoc]
  refine he.trans ?_
  constructor
  · rintro ⟨a, z, hz, hw⟩
    exact ⟨_, ⟨a, z, hz, rfl⟩, hw⟩
  · rintro ⟨_, ⟨a, z, hz, rfl⟩, hw⟩
    exact ⟨a, z, hz, hw⟩

/-- When all three payloads act without context requirements, the first call
of the nested device has precisely the three corresponding alternatives. -/
theorem begins {s : List ℕ} {R : Option Bool → List ℕ → Prop}
    (h₁ : Acts g.one [] s (R none)) (h₂ : Acts g.two [] s (R (some false)))
    (h₃ : Acts g.three [] s (R (some true))) : g.device.Begins s R := by
  intro x hx
  have hd : Inside (delay g.b) x := Inside.trans (Or.inl List.infix_append_left) hx
  have hi : Inside (delay g.inner.b) x := Inside.trans (Or.inl List.infix_append_right) hx
  have hb : g.inner.binary.Begins s (fun b => R (some b)) :=
    g.inner.binary_begins (by rintro (_ | _) <;> assumption)
  have he := g.outer.entry (hd.nonempty (by simp [delay])) hd (inside_nil x) hi
    (h₁.skip g.inner.fresh) (g.invoke hb)
  simp only [device, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
  refine he.trans ?_
  constructor
  · rintro (⟨_, ⟨z, hz, rfl⟩, hw⟩ | ⟨_, ⟨a, z, hz, rfl⟩, hw⟩)
    · exact ⟨none, z, hz, by simpa only [List.append_assoc] using! hw⟩
    · exact ⟨some a, z, hz, by simpa only [List.append_assoc] using! hw⟩
  · rintro ⟨(_ | a), z, hz, hw⟩
    · exact Or.inl ⟨_, ⟨z, hz, rfl⟩, by simpa only [List.append_assoc] using! hw⟩
    · exact Or.inr ⟨_, ⟨a, z, hz, rfl⟩, by simpa only [List.append_assoc] using! hw⟩


end Triple

/-- The second call can finish with a given suffix. This direction suffices
when constructing a sorting path after the first round of tests. -/
def Device.Completes {α : Type} (d : Device α) (a : α) (s t : List ℕ) : Prop :=
  ∀ x, Wins (x ++ d.finalStore ++ t) → Wins (d.stop ++ x ++ d.middle a ++ s)

/-- Select a permitted output of an exact second call. -/
theorem Device.Ends.completes {α : Type} {d : Device α} {a : α} {s t : List ℕ}
    {P : List ℕ → Prop} (h : d.Ends a s P) (ht : P t) : d.Completes a s t :=
  fun x hw => (h x).mpr ⟨t, ht, hw⟩

namespace Triple

variable (g : Triple)

private theorem resume_inner {a : Bool} {t u : List ℕ}
    (h : g.inner.binary.Completes a u t) (x : List ℕ)
    (hw : Wins (x ++ g.device.finalStore ++ t)) :
    Wins (delay g.inner.b ++ x ++ segment g.b 57 ++ (g.inner.pending a ++ u)) := by
  have hh : g.device.finalStore = segment g.b 57 ++ g.inner.binary.finalStore := by
    change segment g.b 114 = segment g.b 57 ++ segment (g.b + 57) 57
    rw [segment_join]
  rw [hh, ← List.append_assoc] at hw
  simpa only [Switch.binary, List.append_assoc] using h _ hw

/-- In the state after the first payload, assume the inner device can
begin according to `R` and finish from a permitted choice `a, u` to
suffix `t`. Then the combined device can complete to `t`. -/
theorem complete_none {s t u : List ℕ} {R : Bool → List ℕ → Prop} {a : Bool}
    (h : g.inner.binary.Begins s R) (ha : R a u)
    (hf : g.inner.binary.Completes a u t) : g.device.Completes none s t := by
  intro x hw
  have hi : Inside (delay g.inner.b) (delay g.inner.b ++ x) := Or.inl List.infix_append_left
  have he := (g.outer.second false hi (g.invoke h)).mpr
    ⟨_, ⟨a, u, ha, rfl⟩, g.resume_inner hf x hw⟩
  simpa only [device, List.append_assoc] using! he

/-- In the state after an inner choice, assume the first payload acts
with no context requirement and permits an output `u` from which the
inner device can finish to `t`. Then the combined device can complete
to `t`. -/
theorem complete_some {s t u : List ℕ} {P : List ℕ → Prop} {a : Bool}
    (h : Acts g.one [] s P) (hu : P u) (hf : g.inner.binary.Completes a u t) :
    g.device.Completes (some a) s t := by
  intro x hw
  have he := (g.outer.second true (inside_nil (delay g.inner.b ++ x))
    (h.skip (g.inner.pending a))).mpr ⟨_, ⟨u, hu, rfl⟩, g.resume_inner hf x hw⟩
  simpa only [device, List.append_assoc] using! he

end Triple


/-- A command with no required subword. Across each nonempty context,
winning is equivalent to `ok` and winning with the specified suffix `t`. -/
def Reads (cmd s t : List ℕ) (ok : Prop) : Prop :=
  Acts cmd [] s (fun u => ok ∧ u = t)

/-- Its equivalence on any nonempty context. -/
theorem Reads.apply {cmd s t : List ℕ} {ok : Prop} (h : Reads cmd s t ok)
    (x : List ℕ) (hx : x ≠ []) :
    Wins (cmd ++ x ++ s) ↔ ok ∧ Wins (x ++ t) := by
  rw [h x hx (inside_nil _)]
  exact ⟨by rintro ⟨_, ⟨ho, rfl⟩, hw⟩; exact ⟨ho, hw⟩,
    fun ⟨ho, hw⟩ => ⟨t, ⟨ho, rfl⟩, hw⟩⟩

/-- Insert an arbitrary prefix before the affected suffix. -/
theorem Reads.skip {cmd s t : List ℕ} {ok : Prop} (h : Reads cmd s t ok)
    (v : List ℕ) : Reads cmd (v ++ s) (v ++ t) ok := by
  intro x hx _
  have he := h.apply (x ++ v) (by simp [hx])
  simp only [List.append_assoc] at he ⊢
  rw [he]
  exact ⟨fun ⟨ho, hw⟩ => ⟨_, ⟨ho, rfl⟩, hw⟩, by
    rintro ⟨_, ⟨ho, rfl⟩, hw⟩
    exact ⟨ho, hw⟩⟩

/-- The empty command leaves the suffix unchanged. -/
theorem reads_nil (s : List ℕ) : Reads [] s s True := by
  intro x _ _
  simp

/-- Two unconditional commands can be applied in succession. -/
theorem Reads.then_do {a b s t u : List ℕ} (ha : Reads a s t True) (hb : Reads b t u True) :
    Reads (a ++ b) s u True := by
  intro x hx _
  have he := ha.apply (b ++ x) (by simp [hx])
  have hf := hb.apply x hx
  simp only [true_and, List.append_assoc] at he hf ⊢
  rw [he, hf]
  simp

/-- State of a receiver before its test. -/
def lamp (b : ℕ) (lit : Bool) : List ℕ := if lit then unlocked b else latch b

/-- Across each nonempty context, winning with the test is equivalent to
the receiver being unlocked and winning after sorting it. -/
theorem reads_test (b : ℕ) (lit : Bool) (s : List ℕ) :
    Reads [b + 7] (lamp b lit ++ s) (segment b 12 ++ s) (lit = true) := by
  intro x hx _
  cases lit
  · have he := blocked b x s hx
    simpa [lamp] using he
  · have he := wins_test b x s hx
    simpa [lamp] using he

/-- The key unlocks a closed receiver. -/
theorem reads_key (b : ℕ) (s : List ℕ) :
    Reads [b + 10] (latch b ++ s) (unlocked b ++ s) True := by
  intro x hx _
  simpa using wins_key b x s hx

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
