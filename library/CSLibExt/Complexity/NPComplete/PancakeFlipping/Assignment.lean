/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Clause

/-!
# From binary choices to a truth assignment

A column holds one binary switch for a variable. Its first arm sends the keys
for the chosen polarity in every row. Its second arm sends precisely the other
keys. Distinct labels allow a sequence of column choices to be recorded by one
function on natural numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- A variable label and the base of its switch. -/
structure Column where
  label : ℕ
  base : ℕ

namespace Column

variable (c : Column)

/-- Request the specified polarity of this variable. -/
def request (b : Bool) : Signal := fun l => l.1 == c.label && l.2 == b

/-- Emit the negative keys on the left and the positive keys on the right. -/
def gate (rs : List Row) : Switch :=
  ⟨c.base, Rows.keys rs (c.request false), Rows.keys rs (c.request true)⟩

end Column

namespace Columns

/-- Variable labels in header order. -/
def labels (cs : List Column) := cs.map Column.label

/-- First command in each column. -/
def starts (cs : List Column) := cs.map fun c => c.base + 8

/-- Delayed commands and their guards. -/
def stops (cs : List Column) := cs.flatMap fun c => delay c.base

/-- Column bodies before either arm has run. -/
def fresh (rs : List Row) (cs : List Column) :=
  cs.flatMap fun c => (c.gate rs).fresh

/-- Column bodies after choosing the bits of `a`. -/
def middle (rs : List Row) (cs : List Column) (a : ℕ → Bool) :=
  cs.flatMap fun c => (c.gate rs).pending (a c.label)

/-- Column intervals in order, each sorted. -/
def sorted (cs : List Column) := cs.flatMap fun c => segment c.base 57

/-- Deliver the keys for the assignment `a` at all labels in the given list.
All previously delivered keys are retained. -/
def deliver (cs : List Column) (a : ℕ → Bool) (o : Signal) : Signal :=
  fun l => o l || (decide (l.1 ∈ labels cs) && l.2 == a l.1)

/-- Every occurrence in the rows has a column. -/
def Covers (cs : List Column) (rs : List Row) : Prop :=
  ∀ r ∈ rs, ∀ a, (r.selected a).1 ∈ labels cs

variable {rs : List Row} {cs : List Column} {a a' : ℕ → Bool} {o : Signal}

private theorem deliver_cons (c : Column) (cs : List Column) (a : ℕ → Bool) (o : Signal) :
    deliver (c :: cs) a o =
      deliver cs a (fun l => o l || c.request (a c.label) l) := by
  funext l
  by_cases h : l.1 = c.label
  · simp [deliver, labels, Column.request, h]
    grind
  · have hb : (l.1 == c.label) = false := by simpa using h
    simp [deliver, labels, Column.request, h, hb]

private theorem agree (rs : List Row) (o : Signal) (he : ∀ i ∈ labels cs, a i = a' i) :
    middle rs cs a = middle rs cs a' ∧ deliver cs a o = deliver cs a' o := by
  constructor
  · unfold middle
    apply List.flatMap_congr
    intro c hc
    rw [he c.label (List.mem_map_of_mem hc)]
  · funext l
    by_cases hl : l.1 ∈ labels cs
    · simp [deliver, he l.1 hl]
    · simp [deliver, hl]

private theorem enter_one {c : Column} {o : Signal} (ho : ∀ b, o (c.label, b) = false)
    (x s z : List ℕ) (hx : Inside (delay c.base) x) :
    Wins ((c.base + 8) :: (x ++ (c.gate rs).fresh ++ s ++ Rows.ready rs o ++ z)) ↔
      ∃ b, Wins (x ++ (c.gate rs).pending b ++ s ++
        Rows.ready rs (fun l => o l || c.request b l) ++ z) := by
  let R := fun (b : Bool) (t : List ℕ) =>
    True ∧ t = s ++ Rows.ready rs (fun l => o l || c.request b l) ++ z
  have h (b : Bool) : Reads (Rows.keys rs (c.request b)) (s ++ Rows.ready rs o ++ z)
      (s ++ Rows.ready rs (fun l => o l || c.request b l) ++ z) True := by
    have hh := Rows.ready_routes rs (fun _ => true) (c.request b) o (by
      rintro ⟨i, p⟩ hi
      simp [Column.request] at hi
      simp [hi, ho]) z
    simpa only [List.append_assoc] using hh.skip s
  have hr : (c.gate rs).binary.Begins (s ++ Rows.ready rs o ++ z) R :=
    (c.gate rs).binary_begins (by
      rintro (_ | _)
      · exact h false
      · exact h true)
  have he := hr x hx
  simp only [R, Switch.binary, List.append_assoc, List.cons_append, List.nil_append,
    true_and, exists_eq_left] at he ⊢
  exact he


/-- For columns with distinct labels and both polarities initially locked
at each of those labels, the word wins exactly when some assignment
leaves a winning continuation after delivery of its keys. The delay
words lie between the arbitrary context pieces `x` and `v`. -/
theorem enter (cs : List Column) (rs : List Row) (o : Signal) (x v z : List ℕ)
    (hd : (labels cs).Nodup) (ho : ∀ i ∈ labels cs, ∀ b, o (i, b) = false) :
    Wins (starts cs ++ x ++ stops cs ++ v ++ fresh rs cs ++ Rows.ready rs o ++ z) ↔
      ∃ a, Wins (x ++ stops cs ++ v ++ middle rs cs a ++ Rows.ready rs (deliver cs a o) ++ z) := by
  induction cs generalizing o x v with
  | nil =>
    have h (a : ℕ → Bool) : deliver [] a o = o := by funext l; simp [deliver, labels]
    simp [starts, stops, fresh, middle, h]
  | cons c cs ih =>
    rw [show labels (c :: cs) = c.label :: labels cs by rfl] at hd ho
    obtain ⟨hc, hn⟩ := List.nodup_cons.mp hd
    have he := enter_one (rs := rs) (c := c) (ho _ (by simp))
      (starts cs ++ x ++ delay c.base ++ stops cs ++ v) (fresh rs cs) z
      (Or.inl ⟨starts cs ++ x, stops cs ++ v, by simp⟩)
    have ht (b : Bool) := ih (fun l => o l || c.request b l) (x ++ delay c.base)
      (v ++ (c.gate rs).pending b) hn (by
        intro i hi t
        have hne : (i == c.label) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun h => hc (h ▸ hi)
        simp [ho i (by simp [hi]) t, Column.request, hne])
    simp only [starts, stops, fresh, middle, List.flatMap_cons, List.map_cons,
      List.append_assoc, List.cons_append, deliver_cons] at he ht ⊢
    rw [he]
    constructor
    · rintro ⟨b, hw⟩
      obtain ⟨a, ha⟩ := (ht b).mp hw
      let f := fun i => if i = c.label then b else a i
      obtain ⟨hm, hu⟩ := agree (a := f) (a' := a) (cs := cs) rs
        (fun l => o l || c.request b l) (by
          intro i hi
          have hne : i ≠ c.label := fun h => hc (h ▸ hi)
          simp [f, hne])
      refine ⟨f, ?_⟩
      rw [show f c.label = b by simp [f], show cs.flatMap
          (fun c => (c.gate rs).pending (f c.label)) = middle rs cs a from hm, hu]
      exact ha
    · rintro ⟨a, ha⟩
      exact ⟨a c.label, (ht _).mpr ⟨a, ha⟩⟩


private theorem finish_one {c : Column} {f : Signal → List ℕ} {m : Signal}
    (h : Routes (Rows.keys rs) f m) (b : Bool)
    (ha : m (c.label, !b) = true ∧ o (c.label, !b) = false) (x s z : List ℕ)
    (hw : Wins (x ++ segment c.base 57 ++ s ++ f (fun l => o l || c.request (!b) l) ++ z)) :
    Wins (delay c.base ++ x ++ (c.gate rs).pending b ++ s ++ f o ++ z) := by
  have hr := (h (c.request (!b)) o (by
    rintro ⟨i, p⟩ hi
    simp only [Column.request, Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ha) z).skip s
  have he : (if b then (c.gate rs).A else (c.gate rs).B) = Rows.keys rs (c.request (!b)) :=
    by cases b <;> rfl
  rw [← he] at hr
  have hf := ((c.gate rs).binary_ends b hr).completes ⟨trivial, rfl⟩
  simpa only [Switch.binary, Column.gate, List.append_assoc] using
    hf x (by simpa only [Switch.binary, Column.gate, List.append_assoc] using hw)

/-- For distinct labels and stores responding to requests, assume that the
opposite literal at each remaining column is eligible and locked. Then the
delays can sort all columns by sending their opposite keys, provided the
resulting word wins. -/
theorem finish {f : Signal → List ℕ} {m : Signal} (h : Routes (Rows.keys rs) f m)
    (a : ℕ → Bool) (x z : List ℕ) (hd : (labels cs).Nodup)
    (ha : ∀ i ∈ labels cs, m (i, !a i) = true ∧ o (i, !a i) = false)
    (hw : Wins (x ++ sorted cs ++ f (deliver cs (fun i => !a i) o) ++ z)) :
    Wins (stops cs ++ x ++ middle rs cs a ++ f o ++ z) := by
  induction cs generalizing o x with
  | nil =>
    have he : deliver [] (fun i => !a i) o = o := by funext l; simp [deliver, labels]
    simpa [he, sorted, stops, middle] using hw
  | cons c cs ih =>
    rw [show labels (c :: cs) = c.label :: labels cs by rfl] at hd ha
    obtain ⟨hc, hn⟩ := List.nodup_cons.mp hd
    rw [deliver_cons] at hw
    have ht := ih (o := fun l => o l || c.request (!a c.label) l)
      (x ++ segment c.base 57) hn (by
        intro i hi
        have hne : (i == c.label) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => hc (e ▸ hi)
        simpa [Column.request, hne] using ha i (List.mem_cons_of_mem _ hi))
      (by simpa only [sorted, List.flatMap_cons, List.append_assoc] using hw)
    have he := finish_one (c := c) h (a c.label) (ha _ (by simp))
      (stops cs ++ x) (middle rs cs a) z (by simpa only [List.append_assoc] using ht)
    simpa only [stops, middle, List.flatMap_cons, List.append_assoc] using he

end Columns

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
