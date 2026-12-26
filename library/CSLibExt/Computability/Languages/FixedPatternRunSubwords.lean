/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Finite
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Destutter

/-!
# Scattered subwords with a fixed binary run pattern

Without fixing the pattern, an embedding can skip whole runs. With the same pattern on
both sides, even one extra unmatched letter of the preceding color prevents an embedding.
-/

@[expose] public section

namespace Cslib.Language.BinaryRuns

open List
open scoped Computability

/-- **Binary word with prescribed run lengths.**
Given a bit $b$ and a list of positive lengths, write the first run in $b$ and switch bits
at each run boundary. A nonempty list of $k+1$ lengths gives a word starting with $b$ and
changing bit exactly $k$ times. The empty list denotes the empty word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.7 and the displayed comparison in the proof of Lemma
2.10.8, pp. 80–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text studies binary words of one initial bit and fixed change count and illustrates the
run-coordinate argument using four runs. The positive-list spelling, including the empty
spelling, is defined here. -/
def spell (b : Bool) : List ℕ+ → List Bool
  | [] => []
  | p :: ps => replicate p.val b ++ spell (!b) ps

private theorem skip {a b : Bool} (h : a ≠ b) (n : ℕ) (u v : List Bool) :
    (a :: u <+ replicate n b ++ v) ↔ a :: u <+ v := by
  induction n with
  | zero => simp
  | succ n ih => simp [replicate_succ, cons_sublist_cons', h, ih]

private theorem uncons (n : ℕ+) (b : Bool) (r : List Bool) :
    ∃ s, replicate n.val b ++ r = b :: s := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero n.pos.ne'
  rw [hm, replicate_succ]; exact ⟨_, rfl⟩

private theorem represent (a : Bool) (w : List Bool) : ∃ p ps, a :: w = spell a (p :: ps) := by
  induction w generalizing a with
  | nil => exact ⟨1, [], rfl⟩
  | cons b w ih =>
    obtain ⟨p, ps, h⟩ := ih b
    by_cases eq : a = b
    · subst b
      exact ⟨p + 1, ps, by rw [h]; simp [spell, replicate_succ]⟩
    · have flip : (!a) = b := by cases a <;> cases b <;> simp_all
      refine ⟨1, p :: ps, ?_⟩
      change a :: b :: w = a :: spell (!a) (p :: ps)
      rw [flip, h]

private theorem discard (b : Bool) (n : ℕ) (w : List Bool) :
    (replicate n b ++ w).destutter' (· ≠ ·) b = w.destutter' (· ≠ ·) b := by
  induction n with
  | zero => simp
  | succ n ih => simpa [replicate_succ] using ih

private theorem runCount (b : Bool) (ps : List ℕ+) :
    ((spell b ps).destutter (· ≠ ·)).length = ps.length := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero p.pos.ne'
    simp only [spell, hn, replicate_succ, cons_append, destutter_cons', discard, length_cons]
    cases ps with
    | nil => rfl
    | cons q qs =>
      obtain ⟨s, hs⟩ := uncons q (!b) (spell b qs)
      have he : spell (!b) (q :: qs) = (!b) :: s := by simpa [spell] using hs
      have tail := ih (!b)
      rw [he] at tail ⊢
      simpa [destutter_cons', show b ≠ !b by cases b <;> decide] using congrArg Nat.succ tail

/-- **Alternating lengths describe every word of a prescribed pattern.**
For a finite binary word $w$, bit $b$, and natural number $k$, starting with $b$ and changing
letter exactly $k$ times is equivalent to having a spelling by $k+1$ positive alternating run
lengths. The run count on the word itself is the length after adjacent repetitions are merged.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.7 and the displayed comparison in the proof of Lemma
2.10.8, pp. 80–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text studies binary words of one initial bit and fixed change count and illustrates the
run-coordinate argument using four runs. The characterization for every change count using
adjacent-repeat compression is proved here. -/
theorem pattern_iff (b : Bool) (k : ℕ) (w : List Bool) :
    (w.head? = some b ∧ (w.destutter (· ≠ ·)).length = k + 1) ↔
      ∃ ps, ps.length = k + 1 ∧ w = spell b ps := by
  constructor
  · rintro ⟨head, cnt⟩
    cases w with
    | nil => contradiction
    | cons a w =>
      obtain rfl : a = b := Option.some.inj head
      obtain ⟨p, ps, h⟩ := represent a w
      rw [h, runCount] at cnt
      exact ⟨_, cnt, h⟩
  · rintro ⟨ps, hl, rfl⟩
    refine ⟨?_, (runCount b ps).trans hl⟩
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      obtain ⟨s, hs⟩ := uncons p b (spell (!b) ps)
      simp [spell, hs]

private theorem keepOne {n : ℕ} (hn : 0 < n) (b : Bool) (r : List Bool) :
    b :: r <+ replicate n b ++ r :=
  (replicate_sublist_replicate b).mpr (show 1 ≤ n from hn) |>.append (Sublist.refl r)

-- A leading letter of the wrong color would need a run of its own. Strip a target run
-- and retain one source letter from the corresponding positive run to propagate this obstruction.
private theorem noSpare (b : Bool) (ps qs : List ℕ+) (len : ps.length = qs.length) :
    ¬ ((!b) :: spell b ps <+ spell b qs) := by
  induction ps generalizing b qs with
  | nil => cases qs <;> simp_all [spell]
  | cons p ps ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      intro h
      have ne : (!b) ≠ b := by cases b <;> decide
      have small := (skip ne q.val _ _).mp h
      have embed := (keepOne p.pos b (spell (!b) ps)).trans ((sublist_cons_self _ _).trans small)
      exact ih (!b) qs (by simpa using len) (by simpa using embed)

private theorem necessity (b : Bool) (ps qs : List ℕ+) (len : ps.length = qs.length)
    (h : spell b ps <+ spell b qs) : Forall₂ (· ≤ ·) ps qs := by
  induction ps generalizing b qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      have tailLen : ps.length = qs.length := by simpa using len
      change replicate p.val b ++ spell (!b) ps <+ replicate q.val b ++ spell (!b) qs at h
      have bound : p.val ≤ q.val := by
        by_contra! bad
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le bad.le
        rw [hd, replicate_add, append_assoc] at h
        have residual := (append_sublist_append_left _).mp h
        apply noSpare (!b) ps qs tailLen
        simpa using (keepOne (by omega : 0 < d) b _).trans residual
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le bound
      rw [hd, replicate_add, append_assoc] at h
      have residual := (append_sublist_append_left _).mp h
      refine Forall₂.cons (show p ≤ q from bound) (ih (!b) qs tailLen ?_)
      cases ps with
      | nil => simp [spell]
      | cons p ps =>
        obtain ⟨s, hs⟩ := uncons p (!b) (spell b ps)
        have eq : spell (!b) (p :: ps) = (!b) :: s := by simpa [spell] using hs
        rw [eq] at residual ⊢
        exact (skip (by cases b <;> decide) d _ _).mp residual

/-- **Coordinatewise subword order within a binary run pattern.**
Fix an initial bit $b$ and two equal-length lists of positive run lengths. Write each word by
alternating the bit after each run. The first word is a scattered subword of the second
(obtained by deleting positions without reordering) exactly when every first run length is
at most the corresponding second length. The common number of runs is arbitrary.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.7 and the displayed comparison in the proof of Lemma
2.10.8, pp. 80–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text studies binary words of one initial bit and fixed change count and illustrates the
run-coordinate argument using four runs. The two directions for arbitrary equal-length
positive run vectors, including length zero, are proved here. -/
theorem sublist_iff (b : Bool) (ps qs : List ℕ+) (hlen : ps.length = qs.length) :
    (spell b ps <+ spell b qs) ↔ Forall₂ (· ≤ ·) ps qs := by
  refine ⟨necessity b ps qs hlen, fun h => ?_⟩
  clear hlen
  induction h generalizing b with
  | nil => exact .refl _
  | cons hp _ ih => exact ((replicate_sublist_replicate b).mpr hp).append (ih (!b))

private abbrev ray (b : Bool) (p : ℕ+) : Language Bool :=
  {w | ∃ q : ℕ+, p ≤ q ∧ w = replicate q.val b}

/-- **Product of unary run-length rays.**
For an initial bit $b$ and a list of positive lower bounds, concatenate one unary language
per bound in order. The ray at bound $p$ contains just the runs of its assigned bit of
length at least $p$; the bit assignment alternates starting at $b$. The empty product
contains only the empty word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.7 and the displayed comparison in the proof of Lemma
2.10.8, pp. 80–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text studies binary words of one initial bit and fixed change count and illustrates the
run-coordinate argument using four runs. The alternating product of unary rays for an
arbitrary list of positive lower bounds is defined here. -/
@[no_expose] def rayProduct (b : Bool) : List ℕ+ → Language Bool
  | [] => 1
  | p :: ps => ray b p * rayProduct (!b) ps

private theorem mem_rays (b : Bool) (ps : List ℕ+) (w : List Bool) :
    w ∈ rayProduct b ps ↔ ∃ qs, Forall₂ (· ≤ ·) ps qs ∧ w = spell b qs := by
  induction ps generalizing b w with
  | nil => simp [rayProduct, spell]
  | cons p ps ih =>
    rw [rayProduct, Language.mem_mul]
    constructor
    · rintro ⟨_, ⟨q, hp, rfl⟩, t, ht, rfl⟩
      obtain ⟨qs, hps, rfl⟩ := (ih (!b) t).mp ht
      exact ⟨q :: qs, .cons hp hps, rfl⟩
    · rintro ⟨_ | ⟨q, qs⟩, h, rfl⟩
      · cases h
      · obtain ⟨hp, hs⟩ := forall₂_cons.mp h
        exact ⟨_, ⟨q, hp, rfl⟩, _, (ih (!b) _).mpr ⟨qs, hs, rfl⟩, rfl⟩

/-- **Exact upward language inside a fixed run pattern.**
Fix a binary word specified by its starting bit and positive run lengths. Among words with
the same starting bit and number of runs, those containing it as a scattered subword form
exactly the concatenation of the alternating unary rays with these lower bounds. For zero
runs both languages consist only of the empty word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.7 and the displayed comparison in the proof of Lemma
2.10.8, pp. 80–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text studies binary words of one initial bit and fixed change count and illustrates the
run-coordinate argument using four runs. The exact product equality for every anchor, not just
a minimal excluded word, and for the empty pattern is proved here. -/
theorem pattern_upward_eq (b : Bool) (ps : List ℕ+) :
    ({w | (∃ qs, ps.length = qs.length ∧ w = spell b qs) ∧ spell b ps <+ w} : Language Bool) =
      rayProduct b ps := by
  apply Language.ext
  intro w
  rw [mem_rays]
  constructor
  · rintro ⟨⟨qs, hl, rfl⟩, h⟩
    exact ⟨qs, (sublist_iff b ps qs hl).mp h, rfl⟩
  · rintro ⟨qs, h, rfl⟩
    exact ⟨⟨qs, h.length_eq, rfl⟩, (sublist_iff b ps qs h.length_eq).mpr h⟩

private theorem unaryStar (b : Bool) (w : List Bool) :
    w ∈ ({[b]} : Language Bool)∗ ↔ ∃ n, w = replicate n b := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨s, rfl, h⟩
    refine ⟨s.length, ?_⟩
    induction s with
    | nil => rfl
    | cons a s ih =>
      have e : a = [b] := h a mem_cons_self
      subst a
      have hs : ∀ y ∈ s, y ∈ ({[b]} : Language Bool) :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      simpa [replicate_succ] using congrArg (List.cons b) (ih hs)
  · rintro ⟨n, rfl⟩
    use replicate n [b]
    constructor
    · induction n <;> simp_all [replicate_succ]
    · exact fun _ h => List.eq_of_mem_replicate h

private theorem rayRegular (b : Bool) (p : ℕ+) : (ray b p).IsRegular := by
  have eq : ray b p = {replicate p.val b} * ({[b]} : Language Bool)∗ := by
    ext w
    rw [Language.mem_mul]
    constructor
    · rintro ⟨q, h, rfl⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show p.val ≤ q.val from h)
      exact ⟨_, rfl, _, (unaryStar b _).mpr ⟨n, rfl⟩, by rw [hn, replicate_add]⟩
    · rintro ⟨v, hv, t, ht, rfl⟩
      obtain rfl : v = replicate p.val b := hv
      obtain ⟨n, rfl⟩ := (unaryStar b t).mp ht
      exact ⟨⟨p.val + n, by have := p.pos; omega⟩, by change p.val ≤ p.val + n; omega,
        (replicate_add ..).symm⟩
  rw [eq]
  exact IsRegular.mul (IsRegular.singleton_word _) (IsRegular.kstar (IsRegular.char b))

/-- **Regularity of the same-pattern subword language.**
For any bit $b$ and list of positive lengths, the binary words of that alternating run pattern
which contain the specified word as a scattered subword form a regular language, recognized by
a finite deterministic automaton. Here “same pattern” fixes the initial letter and run count,
not the lengths; the zero-run case means the empty word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.7 and the displayed comparison in the proof of Lemma
2.10.8, pp. 80–81,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text studies binary words of one initial bit and fixed change count and illustrates the
run-coordinate argument using four runs. Lemma 2.10.7 assumes a minimal excluded anchor;
regularity without that hypothesis and the zero-run case are proved here. -/
theorem pattern_upward_regular (b : Bool) (ps : List ℕ+) :
    Language.IsRegular ({w | (∃ qs : List ℕ+, ps.length = qs.length ∧ w = spell b qs) ∧
      spell b ps <+ w} : Language Bool) := by
  rw [pattern_upward_eq]
  induction ps generalizing b with
  | nil => exact IsRegular.one
  | cons p ps ih => exact IsRegular.mul (rayRegular b p) (ih (!b))

end Cslib.Language.BinaryRuns
