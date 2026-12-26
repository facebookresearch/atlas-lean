/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Schedule

/-!
# Routing keys to literal occurrences

Each occurrence has a separate receiver. A request is a Boolean predicate on literals,
so that the same request can unlock several occurrences. Requests may include only
eligible literals whose receivers have not yet been unlocked.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- A request or a record of unlocked literals, indexed by label and polarity. -/
abbrev Signal := ℕ × Bool → Bool

/-- Command generation and store rendering agree on all eligible requests.
The function `emit` lists the keys. The function `store` renders the current state.
The condition `allow` can protect an occurrence whose test has already run. -/
def Routes (emit store : Signal → List ℕ) (allow : Signal) : Prop :=
  ∀ (r o : Signal), (∀ l, r l = true → allow l = true ∧ o l = false) →
    ∀ s, Reads (emit r) (store o ++ s) (store (fun l => o l || r l) ++ s) True

namespace Routes

variable {a b f g : Signal → List ℕ} {m : Signal}

/-- A constant part of a store needs no keys. -/
theorem fixed (w : List ℕ) : Routes (fun _ => []) (fun _ => w) m :=
  fun _ _ _ _ => reads_nil _

/-- Two groups of receivers can process the same request in store order. -/
theorem append (h : Routes a f m) (k : Routes b g m) :
    Routes (fun r => a r ++ b r) (fun o => f o ++ g o) m := by
  intro r o hr s
  simp only [List.append_assoc]
  exact (h r o hr _).then_do ((k r o hr s).skip _)

/-- A fixed prefix can intervene before the receivers. -/
theorem prefix_store (h : Routes a f m) (w : List ℕ) :
    Routes a (fun o => w ++ f o) m :=
  (fixed w).append h

/-- For one occurrence, the requested literal determines whether to send the key. -/
def send (base : ℕ) (l : ℕ × Bool) (r : Signal) : List ℕ :=
  if r l then [base + 10] else []

/-- A receiver for an untested occurrence can always process an eligible request. -/
theorem single (base : ℕ) (l : ℕ × Bool) :
    Routes (send base l) (fun o => lamp base (o l)) m := by
  intro r o hr s
  cases h : r l
  · simp only [send, h, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    exact reads_nil _
  · simp only [send, h, ↓reduceIte, (hr l h).2, Bool.false_or]
    exact reads_key base s

/-- A sorted receiver can be left in place when its literal is ineligible. -/
theorem spent (base : ℕ) (l : ℕ × Bool) (hl : m l = false) :
    Routes (send base l) (fun _ => segment base 12) m := by
  intro r o hr s
  have hn : r l = false := by
    cases h : r l
    · rfl
    · have hm := (hr l h).1
      simp [hl] at hm
  simp only [send, hn, Bool.false_eq_true, ↓reduceIte]
  exact reads_nil _

end Routes

/-- A clause uses two switches followed by three separate receivers. Its base
is the value immediately preceding its interval of 150 numbers. -/
structure Row where
  base : ℕ
  a : ℕ × Bool
  b : ℕ × Bool
  c : ℕ × Bool

namespace Row

variable (r : Row)

/-- Local calls of the clause's three tests. -/
def triple : Triple :=
  ⟨r.base, [r.base + 121], [r.base + 133], [r.base + 145]⟩

/-- Keys selected by a request, in order of occurrence. -/
def keys (req : Signal) :=
  Routes.send (r.base + 114) r.a req ++ Routes.send (r.base + 126) r.b req ++
    Routes.send (r.base + 138) r.c req

/-- Initial pair of switches with the receivers in the indicated state. -/
def ready (o : Signal) :=
  r.triple.device.initial ++
    (lamp (r.base + 114) (o r.a) ++ lamp (r.base + 126) (o r.b) ++
      lamp (r.base + 138) (o r.c))

/-- Literal chosen by the two switches. -/
def selected : Option Bool → ℕ × Bool
  | none => r.a
  | some false => r.b
  | some true => r.c

/-- After the first test, the selected receiver is sorted. -/
def used (a : Option Bool) (o : Signal) :=
  r.triple.device.middle a ++
    ((if a = none then segment (r.base + 114) 12 else lamp (r.base + 114) (o r.a)) ++
     (if a = some false then segment (r.base + 126) 12 else lamp (r.base + 126) (o r.b)) ++
     (if a = some true then segment (r.base + 138) 12 else lamp (r.base + 138) (o r.c)))

/-- Before the first test the row can receive keys for any eligible literals. -/
theorem ready_routes (m : Signal) : Routes r.keys r.ready m :=
  (((Routes.single _ _).append (Routes.single _ _)).append (Routes.single _ _)).prefix_store _

/-- After a successful first test the row can receive keys excluding all literals
that were true in the first round. -/
theorem used_routes (o : Signal) (a : Option Bool) (ha : o (r.selected a)) :
    Routes r.keys (r.used a) (fun l => !o l) := by
  have hn : (!o (r.selected a)) = false := by rw [ha]; rfl
  cases a with
  | none =>
    exact (((Routes.spent _ _ hn).append
      (Routes.single _ _)).append (Routes.single _ _)).prefix_store _
  | some a =>
    cases a
    · exact (((Routes.single _ _).append
        (Routes.spent _ _ hn)).append (Routes.single _ _)).prefix_store _
    · exact (((Routes.single _ _).append (Routes.single _ _)).append
        (Routes.spent _ _ hn)).prefix_store _

end Row

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
