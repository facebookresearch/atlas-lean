/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# A marker-free one-tape decider for three equal blocks

The first sweep checks the order of the input. A successful reduction erases the first $a$,
changes the first $b$ into an $a$, and erases the last $c$. It returns left and erases one
more $a$ (which always exists because of the recoloring). This leaves a contiguous word
with all three counts reduced by one. No interior gap needs to be shifted away.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §§4.2.3–4.2.4, pp. 143–147,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The first machine uses an extra marking letter. The second keeps only the input letters and
blank, deleting letters and shifting the remaining suffix. The table here uses recoloring rather
than that shift, and its running time is proved here. -/

@[expose] public section

namespace Turing.TM0

/-- **Marker-free ternary block decider.**
A deterministic one-tape machine uses the three letters $a,b,c$ numbered $0,1,2$ and a blank.
Its $17$ labels include initial state $0$, accepting state $15$ and rejecting state $16$.
Starting on the first input cell, it checks letter order, then repeatedly removes one tally
of each kind. Every instruction either writes one cell or moves the single head by one.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §§4.2.3–4.2.4, pp. 143–147,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The book gives one machine with an extra marker and a different marker-free machine using
shifts. The 17-label transition table using recoloring, with a separate write or move at each
step, is defined here. -/
def threeBlockMachine : Machine (Option (Fin 3)) (Fin 17) := fun q s =>
  if q.val < 3 then match s with
    | none => some (3, .move .left)
    | some x => if q.val ≤ x.val then some (x.castLE (by decide), .move .right)
                else some (16, .write s)
  else match q.val, s.map Fin.val with
    | 3, none => some (4, .move .right)
    | 3, _ => some (3, .move .left)
    | 4, none => some (15, .write s)
    | 4, some 0 => some (5, .write none)
    | 5, _ => some (6, .move .right)
    | 6, some 0 => some (6, .move .right)
    | 6, some 1 => some (7, .write (some 0))
    | 7, _ => some (8, .move .right)
    | 8, some 1 => some (8, .move .right)
    | 8, some 2 => some (9, .move .right)
    | 9, some 2 => some (9, .move .right)
    | 9, none => some (10, .move .left)
    | 10, some 2 => some (11, .write none)
    | 11, _ => some (12, .move .left)
    | 12, none => some (13, .move .right)
    | 12, _ => some (12, .move .left)
    | 13, some 0 => some (14, .write none)
    | 14, _ => some (4, .move .right)
    | 15, _ | 16, _ => none
    | _, _ => some (16, .write s)

private abbrev M := threeBlockMachine
private abbrev A := Fin 3
private abbrev Q := Fin 17
private abbrev C := Cfg (Option A) Q
private abbrev tick (x : Option C) := x.bind (step M)
private def Within (budget : ℕ) (a b : C) := ∃ t ≤ budget, tick^[t] (some a) = some b
private theorem Within.single {a b} (h : step M a = some b) : Within 1 a b := ⟨1, le_rfl, h⟩
private theorem Within.trans {a b c n m} (h : Within n a b) (g : Within m b c) :
    Within (m + n) a c := by
  obtain ⟨i, hi, p⟩ := h
  obtain ⟨j, hj, q⟩ := g
  exact ⟨j + i, by omega, by rw [Function.iterate_add_apply, p, q]⟩
private theorem Within.weaken {a b n m} (h : Within n a b) (hm : n ≤ m) : Within m a b := by
  obtain ⟨t, ht, p⟩ := h
  exact ⟨t, ht.trans hm, p⟩
private abbrev half (l : List A) := ListBlank.mk (l.map some)
private def focus (q : Q) (s : Option A) (l r : List A) : C := ⟨q, s, half l, half r⟩
private abbrev F (q : Q) (l r : List A) := focus q r.head? l r.tail
private abbrev B (q : Q) (l r : List A) := focus q l.head? l.tail r

-- The lists face away from a gap: F scans the cell just to its right, B the cell just
-- to its left. A blank written at an exterior cell vanishes in the native tape quotient.
private theorem blankEdge : (half []).cons (none : Option A) = half [] :=
  ListBlank.cons_head_tail (half [])
private theorem headHalf (l : List A) : (half l).head = l.head? := by cases l <;> rfl
private theorem tailHalf (l : List A) : (half l).tail = half l.tail := by cases l <;> rfl

private theorem right {q q' a l r} (tr : M q (some a) = some (q', .move .right)) :
    Within 1 (F q l (a :: r)) (F q' (a :: l) r) := by
  apply Within.single
  change (M q (some a)).map _ = some _
  rw [tr]; cases r <;> rfl
private theorem left {q q' a l r} (tr : M q (some a) = some (q', .move .left)) :
    Within 1 (B q (a :: l) r) (B q' l (a :: r)) := by
  apply Within.single
  change (M q (some a)).map _ = some _
  rw [tr]; cases l <;> rfl
private theorem westBlank {q q' l} (tr : M q none = some (q', .move .left)) :
    Within 1 (F q l []) (B q' l []) := by
  apply Within.single
  change (M q none).map _ = some _
  rw [tr]
  change some (Cfg.mk q' ⟨(half l).head, (half l).tail, (half []).cons none⟩) = _
  rw [headHalf, tailHalf, blankEdge]
  rfl
private theorem eastBlank {q q' r} (tr : M q none = some (q', .move .right)) :
    Within 1 (B q [] r) (F q' [] r) := by
  apply Within.single
  change (M q none).map _ = some _
  rw [tr]
  change some (Cfg.mk q' ⟨(half r).head, (half []).cons none, (half r).tail⟩) = _
  rw [headHalf, tailHalf, blankEdge]
  rfl
private theorem writeCell {q q' s s' l r} (tr : M q s = some (q', .write s')) :
    Within 1 (focus q s l r) (focus q' s' l r) := by
  apply Within.single
  simp [focus, step, tr]

private theorem east {q l r} (s : List A) (go : ∀ a ∈ s, M q (some a) = some (q, .move .right)) :
    Within s.length (F q l (s ++ r)) (F q (s.reverse ++ l) r) := by
  induction s generalizing l with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons a s ih =>
    apply (right (go a (by simp))).trans
    simpa using ih (l := a :: l) (fun x hx => go x (by simp [hx]))
private theorem west {q l r} (s : List A) (go : ∀ a ∈ s, M q (some a) = some (q, .move .left)) :
    Within s.length (B q (s ++ l) r) (B q l (s.reverse ++ r)) := by
  induction s generalizing r with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons a s ih =>
    apply (left (go a (by simp))).trans
    simpa using ih (r := a :: r) (fun x hx => go x (by simp [hx]))

private abbrev rep (i : ℕ) (a : A) := List.replicate i a
private abbrev blocks (i j k : ℕ) := rep i 0 ++ (rep j 1 ++ rep k 2)
private abbrev scan (p : A) : Q := p.castLE (by decide)
private abbrev ordered (w : List A) := w.IsChain (· ≤ ·)

-- Validate before reduction. No bad ordering can become invisible after a recoloring.
private theorem validate (p : A) (l r : List A) :
    if ordered (p :: r) then Within (r.length + 1) (F (scan p) l r) (B 3 (r.reverse ++ l) [])
    else ∃ c : C, Within (r.length + 1) (F (scan p) l r) c ∧ c.q = 16 := by
  induction r generalizing p l with
  | nil => simpa [ordered] using westBlank (l := l) (q := scan p) (q' := 3) (by fin_cases p <;> rfl)
  | cons a r ih =>
    by_cases ok : p ≤ a
    · have go := right (l := l) (r := r) (q := scan p) (q' := scan a) (a := a)
        (by fin_cases p <;> fin_cases a <;> first | rfl | exact False.elim (by revert ok; decide))
      by_cases tail : ordered (a :: r)
      · have rest := ih a (a :: l)
        simp only [tail, ite_true] at rest
        simpa [ordered, List.isChain_cons_cons, ok, tail, List.append_assoc] using go.trans rest
      · have rest := ih a (a :: l)
        simp only [tail, ite_false] at rest
        obtain ⟨c, hc, eq⟩ := rest
        simpa [ordered, List.isChain_cons_cons, ok, tail] using
          (show ∃ c : C, Within (r.length + 1 + 1) (F (scan p) l (a :: r)) c ∧ c.q = 16 from
            ⟨c, go.trans hc, eq⟩)
    · have tr : M (scan p) (some a) = some (16, .write (some a)) := by
        fin_cases p <;> fin_cases a <;> first | rfl | exact False.elim (by revert ok; decide)
      simp only [ordered, List.isChain_cons_cons, ok, false_and, ite_false]
      exact ⟨_, (writeCell tr).weaken (by simp), rfl⟩

private theorem ordered_blocks (i j k : ℕ) : ordered (0 :: blocks i j k) := by
  apply List.Pairwise.isChain
  simp [blocks, List.pairwise_append, List.pairwise_cons, List.pairwise_replicate]

private theorem normal {w : List A} (h : ordered (0 :: w)) :
    w = blocks (w.count 0) (w.count 1) (w.count 2) := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h.tail.pairwise
    (ordered_blocks _ _ _).tail.pairwise
  apply List.perm_iff_count.mpr
  intro a; fin_cases a <;> simp [blocks, List.count_replicate]

private theorem equal_counts {i j k : ℕ} :
    (∃ n, blocks i j k = blocks n n n) ↔ i = j ∧ j = k := by
  constructor
  · rintro ⟨n, eq⟩
    have a := congrArg (List.count (0 : A)) eq
    have b := congrArg (List.count (1 : A)) eq
    have c := congrArg (List.count (2 : A)) eq
    simp [blocks, List.count_replicate] at a b c; omega
  · rintro ⟨rfl, rfl⟩; exact ⟨_, rfl⟩

private theorem slide (n : ℕ) (a : A) (l : List A) :
    List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons a) ih

private theorem peel (i j k : ℕ) :
    Within (2 * (i + j + k) + 12) (F 4 [] (blocks (i + 1) (j + 1) (k + 1)))
      (F 4 [] (blocks i j k)) := by
  let remA := rep i 0
  let remB := rep j 1
  let remC := rep k 2
  let front := remC.reverse ++ (remB.reverse ++ 0 :: remA.reverse)
  refine Within.weaken (n := 1 + 1 + 1 + front.length + 1 + 1 + 1 + remC.length + 1 +
    remB.length + 1 + 1 + remA.length + 1 + 1) ?_ (by simp [front, remA, remB, remC]; omega)
  apply (writeCell (s := some 0) (s' := none) (q := 4) (q' := 5) rfl).trans
  apply (eastBlank (q := 5) (q' := 6) rfl).trans
  apply (east (q := 6) remA (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)).trans
  apply (writeCell (q := 6) (q' := 7) (s := some 1) (s' := some 0) rfl).trans
  apply (right (q := 7) (q' := 8) (a := 0) rfl).trans
  apply (east (q := 8) remB (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)).trans
  apply (right (q := 8) (q' := 9) (a := 2) rfl).trans
  have walkC := east (q := 9) (r := []) (l := 2 :: (remB.reverse ++ 0 :: remA.reverse)) remC
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)
  simp only [List.append_nil] at walkC ⊢
  apply walkC.trans
  apply (westBlank (q := 9) (q' := 10) rfl).trans
  have same : remC.reverse ++ 2 :: (remB.reverse ++ 0 :: remA.reverse) = 2 :: front := by
    simpa [remC, front] using slide k 2 (remB.reverse ++ 0 :: remA.reverse)
  rw [same]
  apply (writeCell (q := 10) (q' := 11) (s := some 2) (s' := none) rfl).trans
  apply (westBlank (q := 11) (q' := 12) rfl).trans
  have home := west (q := 12) (l := []) (r := []) front (fun _ _ => rfl)
  simp only [List.append_nil] at home
  apply home.trans
  apply (eastBlank (q := 12) (q' := 13) rfl).trans
  have restored : front.reverse = 0 :: blocks i j k := by
    simpa [front, remA, remB, remC, blocks, List.append_assoc] using slide i 0 (remB ++ remC)
  rw [restored]
  apply (writeCell (q := 13) (q' := 14) (s := some 0) (s' := none) rfl).trans
  exact eastBlank (q := 14) (q' := 4) rfl

-- A round costs at most twice the original length plus six; each successful round
-- lowers the first count. The final rejecting (or empty) round uses the same allowance.
private theorem verdict (N i j k : ℕ) (size : i + j + k ≤ N) :
    ∃ c : C, Within ((i + 1) * (2 * N + 6)) (F 4 [] (blocks i j k)) c ∧
      (c.q = 15 ∨ c.q = 16) ∧ (c.q = 15 ↔ i = j ∧ j = k) := by
  induction i generalizing j k with
  | zero =>
    have enough : 1 ≤ (0 + 1) * (2 * N + 6) := by omega
    cases j with
    | zero =>
      cases k with
      | zero => exact ⟨_, (writeCell (q := 4) (q' := 15) (s := none) rfl).weaken enough,
                       Or.inl rfl, by decide⟩
      | succ k => exact ⟨_, (writeCell (q := 4) (q' := 16) (s := some 2) rfl).weaken enough,
                        Or.inr rfl, by simp [focus]⟩
    | succ j => exact ⟨_, (writeCell (q := 4) (q' := 16) (s := some 1) rfl).weaken enough,
                      Or.inr rfl, by simp [focus]⟩
  | succ i ih =>
    have enough : 2 * N + 6 ≤ (i + 1 + 1) * (2 * N + 6) := by
      rw [Nat.succ_mul (i + 1)]; omega
    cases j with
    | zero =>
      have go : Within (i + 2) (F 4 [] (blocks (i + 1) 0 k)) (F 6 (rep i 0) (rep k 2)) := by
        apply (writeCell (q := 4) (q' := 5) (s := some 0) rfl).trans
        apply (eastBlank (q := 5) (q' := 6) rfl).trans
        simpa [blocks] using east (q := 6) (l := []) (r := rep k 2) (rep i 0)
          (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)
      have bound := Nat.le_trans (show 1 + (i + 2) ≤ 2 * N + 6 by omega) enough
      cases k with
      | zero => exact ⟨_, (go.trans (writeCell (q' := 16) (s' := none) rfl)).weaken bound,
                       Or.inr rfl, by simp [focus]⟩
      | succ k => exact ⟨_, (go.trans (writeCell (q' := 16) (s' := some 2) rfl)).weaken bound,
                         Or.inr rfl, by simp [focus]⟩
    | succ j =>
      cases k with
      | zero =>
        have go : Within ((rep j 1).length + 1 + 1 + (rep i 0).length + 1 + 1)
            (F 4 [] (blocks (i + 1) (j + 1) 0))
            (F 8 (rep j 1 ++ 0 :: rep i 0) []) := by
          apply (writeCell (q := 4) (q' := 5) (s := some 0) rfl).trans
          apply (eastBlank (q := 5) (q' := 6) rfl).trans
          apply (east (q := 6) (rep i 0)
            (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)).trans
          apply (writeCell (q := 6) (q' := 7) (s := some 1) (s' := some 0) rfl).trans
          apply (right (q := 7) (q' := 8) (a := 0) rfl).trans
          simpa using east (q := 8) (rep j 1) (r := [])
            (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)
        simp only [List.length_replicate] at go
        have bound := Nat.le_trans (show 1 + (j + 1 + 1 + i + 1 + 1) ≤ 2 * N + 6 by omega) enough
        exact ⟨_, (go.trans (writeCell (q' := 16) (s' := none) rfl)).weaken bound,
          Or.inr rfl, by simp [focus]⟩
      | succ k =>
        obtain ⟨c, run, halt, eq⟩ := ih j k (by omega)
        have combined := (peel i j k).trans run
        exact ⟨c, combined.weaken (by rw [Nat.succ_mul (i + 1)]; omega), halt, by simpa using eq⟩

/-- **Decision of three equal consecutive blocks on one tape.**
For every finite word over the three distinct letters $a,b,c$ (numbered $0,1,2$), this deterministic
one-tape machine reaches a terminal configuration within $(m+2)(2m+6)$ single steps, where $m$ is
the input length. Its label is $15$ for acceptance or $16$ for rejection. It accepts precisely
a concatenation $a^n b^n c^n$ with $n\in\mathbb N$, including the empty word.
The input begins under the head, extends to the right, and is surrounded by
blanks. Each input letter occupies a single cell; there is no binary encoding.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §§4.2.3–4.2.4, pp. 143–147,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The book gives one-tape Turing machines accepting the same ternary block language, first with a
marker and then by shifting without a marker. Correctness and the $(m+2)(2m+6)$ step bound are
proved here for the distinct recoloring table and its write-or-move step model. -/
theorem threeBlockMachine_correct (w : List (Fin 3)) :
    ∃ t ≤ (w.length + 2) * (2 * w.length + 6), ∃ c,
      (fun x : Option (Cfg (Option (Fin 3)) (Fin 17)) => x.bind (step threeBlockMachine))^[t]
        (some (init (w.map some))) = some c ∧ step threeBlockMachine c = none ∧
      (c.q = 15 ∨ c.q = 16) ∧ (c.q = 15 ↔ ∃ n : ℕ,
        w = List.replicate n 0 ++ (List.replicate n 1 ++ List.replicate n 2)) := by
  have start : (init (Λ := Q) (w.map some)) = F 0 [] w := by cases w <;> rfl
  rw [start]
  have first := validate 0 [] w
  by_cases ok : ordered (0 :: w)
  · simp only [ok, ite_true, List.append_nil] at first
    have home := west (q := 3) (l := []) (r := []) w.reverse (fun _ _ => rfl)
    simp only [List.append_nil, List.reverse_reverse] at home
    have begin := first.trans (home.trans (eastBlank (q := 3) (q' := 4) rfl))
    have lens := congrArg List.length (normal ok)
    simp only [blocks, List.length_append, List.length_replicate] at lens
    obtain ⟨c, steps, last, ans⟩ := verdict w.length (w.count 0) (w.count 1) (w.count 2) (by omega)
    have route := begin.trans (show Within ((w.count 0 + 1) * (2 * w.length + 6)) (F 4 [] w) c by
      conv => arg 2; rw [normal ok]
      exact steps)
    obtain ⟨t, ht, visited⟩ := route
    refine ⟨t, ?_, c, visited, ?_, last, ans.trans ?_⟩
    · have room := Nat.mul_le_mul_right (2 * w.length + 6)
        (show w.count 0 + 1 ≤ w.length + 1 by omega)
      rw [Nat.succ_mul (w.length + 1)]
      simp only [List.length_reverse] at ht; omega
    · obtain ⟨q, t⟩ := c
      change q = 15 ∨ q = 16 at last
      rcases last with rfl | rfl <;> rfl
    · conv_rhs => rw [normal ok]
      exact equal_counts.symm
  · simp only [ok, ite_false] at first
    obtain ⟨c, steps, last⟩ := first
    obtain ⟨t, ht, visited⟩ := steps
    refine ⟨t, ?_, c, visited, ?_, Or.inr last, ?_⟩
    · rw [Nat.succ_mul (w.length + 1)]; omega
    · cases c with | mk q t => change q = 16 at last; subst q; rfl
    · constructor
      · intro yes; rw [last] at yes; contradiction
      · rintro ⟨n, rfl⟩; exact (ok (ordered_blocks n n n)).elim

end Turing.TM0
