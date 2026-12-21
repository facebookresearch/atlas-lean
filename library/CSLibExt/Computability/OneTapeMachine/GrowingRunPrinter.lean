/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# A tape printer with increasing gaps between zeros

After `n` blocks, the head is immediately past the printed bits. It sees a divider followed
by `n` tallies (initially it sees a blank instead). The printer emits a zero, adds one tally,
and places a fresh divider after the tallies. It then replaces each tally before that divider
by a one and appends a tally beyond it. The head is now at the divider for the next block.
No transition changes a symbol that already represents a bit.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a one-tape printer whose prefixes eventually stay fixed. The finite
transition table and its proof on a two-sided tape are supplied here.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Printer for growing unary blocks.** Control `0` emits a bit, `3` seeks the end to
add a bonus tally, `4` installs the divider, `5` returns to the latest bit, and `6` seeks
the end to deposit a copied tally. Symbols `3` and `4` are the tally and divider.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the stream, not a transition table. The printer on a two-sided tape with
literal output cells is defined here. -/
def growingRunPrinter : Machine where
  extraSymbols := 2
  extraStates := 4
  transition q s := match q.val, s.val with
    | 0, 3 => (6, 2, .right)
    | 0, 0 | 0, 4 => (3, 1, .right)
    | 3, 0 => (4, 3, .right)
    | 3, _ => (3, s, .right)
    | 4, 0 => (5, 4, .stay)
    | 5, 1 | 5, 2 => (0, s, .right)
    | 5, _ => (5, s, .left)
    | 6, 0 => (5, 3, .stay)
    | 6, _ => (6, s, .right)
    | _, _ => (q, s, .stay)

/-- **Complete initial blocks.** Block number `k`, counting from one, consists of a zero
and then `k` ones. The argument specifies how many such blocks to concatenate.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source specifies a zero before each successive positive-length unary run. The finite
concatenation indexed by the number of complete blocks is defined here. -/
def growingRunPrefix : ℕ → List Bool
  | 0 => []
  | n + 1 => growingRunPrefix n ++ false :: List.replicate (n + 1) true

private abbrev M := growingRunPrinter
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev State := Fin (M.extraStates + 3)
private abbrev Tape := ℤ → Sym

-- Interpret a finite word at the origin, padded by blanks in both directions.
private def cells : List Sym → Tape
  | [], _ => 0
  | a :: s, z => if z = 0 then a else cells s (z - 1)

private theorem read_head (p s : List Sym) (a : Sym) :
    cells (p ++ a :: s) p.length = a := by
  induction p with
  | nil => simp [cells]
  | cons x p ih =>
    simpa [cells, show (p.length : ℤ) + 1 ≠ 0 by omega] using ih

private theorem write_head (p s : List Sym) (a b : Sym) :
    Function.update (cells (p ++ a :: s)) (p.length : ℤ) b = cells (p ++ b :: s) := by
  funext z
  induction p generalizing z with
  | nil => by_cases h : z = 0 <;> simp [Function.update_apply, cells, h]
  | cons x p ih =>
    by_cases h : z = 0
    · subst z; simp [cells, show 0 ≠ (p.length : ℤ) + 1 by omega]
    · have e : z - 1 = (p.length : ℤ) ↔ z = (p.length : ℤ) + 1 := by omega
      simpa [Function.update_apply, cells, h, e] using ih (z - 1)

private theorem blank_end (p : List Sym) : cells (p ++ [0]) = cells p := by
  induction p with
  | nil => funext z; simp [cells]
  | cons a p ih => funext z; simp [cells, ih]

-- A zipper describes a configuration, but is not part of the machine.
private def view (q : State) (l r : List Sym) : Configuration M :=
  ⟨q, l.length, cells (l.reverse ++ r)⟩

private def Seen (q : State) (l r : List Sym) : Prop := ∃ t, run M [] t = view q l r

private theorem tick {q q' : State} {a b : Sym} {d : Move} {l r : List Sym}
    (h : Seen q l (a :: r)) (live : q ≠ 1 ∧ q ≠ 2) (tr : M.transition q a = (q', b, d)) :
    ∃ t, run M [] t = ⟨q', (l.length : ℤ) + d.displacement, cells (l.reverse ++ b :: r)⟩ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t + 1, ?_⟩
  rw [run, Function.iterate_succ_apply', ← run, ht, step]
  have hr := read_head l.reverse r a
  have hw := write_head l.reverse r a b
  simp only [List.length_reverse] at hr hw
  simp [view, live.1, live.2, hr, tr, hw]

private theorem right {q q' : State} {a b : Sym} {l r : List Sym} (h : Seen q l (a :: r))
    (live : q ≠ 1 ∧ q ≠ 2) (tr : M.transition q a = (q', b, .right)) : Seen q' (b :: l) r := by
  simpa [Seen, view, Move.displacement, List.append_assoc] using tick h live tr

private theorem left {q q' : State} {a b c : Sym} {l r : List Sym} (h : Seen q (c :: l) (a :: r))
    (live : q ≠ 1 ∧ q ≠ 2) (tr : M.transition q a = (q', b, .left)) : Seen q' l (c :: b :: r) := by
  have cancel : (l.length : ℤ) + 1 + -1 = l.length := by omega
  simpa [Seen, view, Move.displacement, List.append_assoc, cancel] using tick h live tr

private theorem writeStay {q q' : State} {a b : Sym} {l r : List Sym} (h : Seen q l (a :: r))
    (live : q ≠ 1 ∧ q ≠ 2) (tr : M.transition q a = (q', b, .stay)) : Seen q' l (b :: r) := by
  simpa [Seen, view, Move.displacement] using tick h live tr

private theorem exposeBlank {q : State} {l : List Sym} (h : Seen q l []) : Seen q l [0] := by
  simpa [Seen, view, blank_end] using h

private abbrev Aux (a : Sym) := a = 3 ∨ a = 4
private abbrev Bit (a : Sym) := a = 1 ∨ a = 2
private abbrev tallies (n : ℕ) : List Sym := List.replicate n 3

private theorem sweep {q : State} (hq : q = 3 ∨ q = 6) {s : List Sym} (hs : ∀ a ∈ s, Aux a)
    {l r : List Sym} (h : Seen q l (s ++ r)) : Seen q (s.reverse ++ l) r := by
  induction s generalizing l with
  | nil => simpa using h
  | cons a s ih =>
    have ha := hs a (by simp)
    have tr : M.transition q a = (q, a, .right) := by
      rcases hq with rfl | rfl <;> rcases ha with rfl | rfl <;> rfl
    have live : q ≠ 1 ∧ q ≠ 2 := by rcases hq with rfl | rfl <;> decide
    simpa [List.append_assoc] using ih (fun x hx => hs x (by simp [hx])) (right h live tr)

private theorem rewind {s : List Sym} {a b : Sym} {l r : List Sym}
    (hs : ∀ x ∈ s, Aux x) (ha : Aux a) (hb : Bit b) (h : Seen 5 (s ++ b :: l) (a :: r)) :
    Seen 0 (b :: l) (s.reverse ++ a :: r) := by
  induction s generalizing a r with
  | nil =>
    have tr : M.transition 5 a = (5, a, .left) := by rcases ha with rfl | rfl <;> rfl
    have back := left h (by decide) tr
    have turn : M.transition 5 b = (0, b, .right) := by rcases hb with rfl | rfl <;> rfl
    simpa using right back (by decide) turn
  | cons x s ih =>
    have tr : M.transition 5 a = (5, a, .left) := by rcases ha with rfl | rfl <;> rfl
    simpa [List.append_assoc] using ih (fun y hy => hs y (by simp [hy]))
      (hs x (by simp)) (left h (by decide) tr)

private theorem aux_tallies {n : ℕ} {a : Sym} (h : a ∈ tallies n) : Aux a :=
  Or.inl (List.eq_of_mem_replicate h)

private theorem prepare {n : ℕ} {l : List Sym} (h : Seen 3 (1 :: l) (tallies n)) :
    Seen 0 (1 :: l) (tallies (n + 1) ++ [4]) := by
  have go := sweep (Or.inl rfl) (s := tallies n) (fun _ => aux_tallies) (r := []) (by simpa using h)
  have add := right (exposeBlank go) (by decide) (show M.transition 3 0 = (4, 3, .right) from rfl)
  have cap := writeStay (exposeBlank add) (by decide)
    (show M.transition 4 0 = (5, 4, .stay) from rfl)
  have start : Seen 5 (tallies (n + 1) ++ 1 :: l) [4] := by simpa [List.replicate_succ] using cap
  simpa using rewind (s := tallies (n + 1)) (fun _ => aux_tallies) (Or.inr rfl) (Or.inl rfl) start

private theorem copyOne {m k : ℕ} {l : List Sym}
    (h : Seen 0 l (tallies (m + 1) ++ 4 :: tallies k)) :
    Seen 0 (2 :: l) (tallies m ++ 4 :: tallies (k + 1)) := by
  let s := tallies m ++ 4 :: tallies k
  have hs : ∀ a ∈ s, Aux a := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact aux_tallies h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact aux_tallies h
  have emit : Seen 6 (2 :: l) s :=
    right h (by decide) (show M.transition 0 3 = (6, 2, .right) from rfl)
  have go := sweep (Or.inr rfl) hs (r := []) (by simpa using emit)
  have drop := writeStay (exposeBlank go) (by decide)
    (show M.transition 6 0 = (5, 3, .stay) from rfl)
  have back := rewind (s := s.reverse) (by simpa using hs) (Or.inl rfl) (Or.inr rfl) drop
  simpa [s, List.append_assoc, List.replicate_succ'] using back

private theorem copyAll {m k : ℕ} {l : List Sym} (h : Seen 0 l (tallies m ++ 4 :: tallies k)) :
    Seen 0 (List.replicate m 2 ++ l) (4 :: tallies (k + m)) := by
  induction m generalizing l k with
  | zero => simpa using h
  | succ m ih =>
    have result := ih (copyOne h)
    rw [show k + 1 + m = k + (m + 1) by omega] at result
    simpa only [List.replicate_succ' (n := m) (a := (2 : Sym)), List.append_assoc,
      List.singleton_append] using result

private def past (n : ℕ) : List Sym := ((growingRunPrefix n).map (inputSymbol M)).reverse

private theorem stage (n : ℕ) : Seen 0 (past n) ((if n = 0 then 0 else 4) :: tallies n) := by
  induction n with
  | zero =>
    apply exposeBlank
    refine ⟨0, ?_⟩
    simp [run, initial, past, growingRunPrefix, view, cells]
  | succ n ih =>
    have tr : M.transition 0 (if n = 0 then 0 else 4) = (3, 1, .right) := by split <;> rfl
    have ready := prepare (right ih (by decide) tr)
    have finish := copyAll (k := 0) ready
    simpa [past, growingRunPrefix, inputSymbol, List.append_assoc] using finish

private theorem read_prefix {p : List Bool} {i : ℕ} (hi : i < p.length) (s : List Sym) :
    cells (p.map (inputSymbol M) ++ s) i = inputSymbol M p[i] := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih => cases i with
    | zero => simp [cells]
    | succ i => simpa [cells, show (i : ℤ) + 1 ≠ 0 by omega] using ih (i := i) (by simpa using hi)

private theorem bit_step (c : Configuration M) (z : ℤ) (h : Bit (c.tape z)) :
    (step M c).tape z = c.tape z := by
  have fixed : ∀ (q : State) (s : Sym), Bit s → (M.transition q s).2.1 = s := by decide
  unfold step
  split
  · rfl
  · by_cases hz : z = c.head
    · subst z; simpa using fixed c.state (c.tape c.head) h
    · simp [Function.update_of_ne hz]

/-- **Permanent printing of increasing unary blocks.** From an empty input, for any number
of complete blocks there is a time after which every position in those blocks contains its
specified bit. The equality concerns the tape symbol itself, including during later sweeps.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for permanent correctness of every prefix of the stream. This proof establishes
stabilization on literal tape cells at all sufficiently late times for the machine defined here. -/
theorem growingRunPrinter_stabilizes (n : ℕ) :
    ∃ T, ∀ t ≥ T, ∀ i : Fin (growingRunPrefix n).length,
      (run growingRunPrinter [] t).tape (i.val : ℤ) =
        inputSymbol growingRunPrinter (growingRunPrefix n)[i] := by
  obtain ⟨T, hT⟩ := stage n
  refine ⟨T, ?_⟩
  intro t ht i
  induction t, ht using Nat.le_induction with
  | base => simpa [hT, view, past] using read_prefix i.isLt ((if n = 0 then 0 else 4) :: tallies n)
  | succ t ht ih =>
    rw [run, Function.iterate_succ_apply', ← run, bit_step, ih]
    rw [ih]; cases (growingRunPrefix n)[i] <;> decide

end CSLibExt.Computability.OneTapeMachine
