/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Computability.MyhillNerode
import Mathlib.Order.Preorder.Finite
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Set.Insert

/-!
# Equal or reversed borders with a nonempty gap

On binary words consisting of two zero runs, each terminated by a one, a repeated border
uses up both ones. The first run then determines the border and the second determines whether
any gap remains. Reversing the second copy changes the problem: one matching pair of endpoint
letters already suffices when there is a letter between them.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercises 4(i) and 4(j), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercises ask for classifications; the two-run restriction is used here in the proof.
-/

@[expose] public section

namespace Language

/-- **Repeated binary border with a gap.** The prefix `w` occurs again, in the same order, at
the end. Both `w` and the intervening word `x` must contain at least one letter.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(i), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question specifies identical ends with a nonempty gap over two letters. This definition
encodes that language. -/
def gappedBorder : Language Bool :=
  {s | ∃ w x : List Bool, w ≠ [] ∧ x ≠ [] ∧ s = w ++ x ++ w}

/-- **Forced border on two marked runs.** In `0ⁱ1 0ʲ1`, a nonempty word occurring on both
ends with disjoint copies must be `0ⁱ1`. Here `false` denotes zero, `true` denotes one, and
either zero run or the intervening word may be empty.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(i), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This uniqueness statement is a lemma for the classification, not part of the exercise. -/
theorem border_eq_of_two_marked_runs {i j : ℕ} {w x : List Bool} (hw : w ≠ [])
    (h : (List.replicate i false ++ [true]) ++ (List.replicate j false ++ [true]) = w ++ x ++ w) :
    w = List.replicate i false ++ [true] := by
  obtain ⟨u, b, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  simp only [List.concat_eq_append] at h ⊢
  have hb := congrArg List.getLast? h
  simp only [← List.append_assoc, List.getLast?_concat, Option.some.injEq] at hb
  subst b
  have hc := congrArg (List.count true) h
  simp [List.count_replicate] at hc
  have hnot : true ∉ u := List.count_eq_zero.mp (by omega)
  have hu : u = List.replicate u.length false := List.eq_replicate_of_mem fun a ha ↦ by
    cases a with
    | false => rfl
    | true => exact (hnot ha).elim
  have hlen : i = u.length := by
    simpa [List.append_assoc, List.idxOf_append, List.mem_replicate, hnot] using
      congrArg (List.idxOf true) h
  rw [hu, hlen]

/-- **Strict comparison on the two-run slice.** With `false` read as zero and `true` as one,
`0ⁱ1 0ʲ1` admits two identical nonempty ends separated by a nonempty gap exactly when `i < j`.
The criterion also covers runs of length zero.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(i), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise poses only the classification; this slice criterion, which supplies distinguishing
suffixes for it, is derived here. -/
theorem two_marked_runs_mem_gappedBorder_iff (i j : ℕ) :
    (List.replicate i false ++ [true]) ++ (List.replicate j false ++ [true]) ∈ gappedBorder ↔
      i < j := by
  constructor
  · rintro ⟨w, x, hw, hx, h⟩
    obtain rfl := border_eq_of_two_marked_runs hw h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr hx
    omega
  · intro hij
    refine ⟨List.replicate i false ++ [true], List.replicate (j - i) false, by simp,
      fun h ↦ ?_, ?_⟩
    · have := (List.replicate_eq_nil_iff false).mp h
      omega
    · have hj : j = (j - i) + i := by omega
      conv_lhs => rw [hj, List.replicate_add]
      simp only [List.append_assoc]

/-- **Separated equal borders are not regular.** No finite-state DFA recognizes exactly the
binary words `w ++ x ++ w` with `w` and `x` both nonempty.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(i), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks whether the binary language with repeated ends and a nonempty gap is regular.
Nonregularity is proved here. -/
theorem not_isRegular_gappedBorder : ¬ gappedBorder.IsRegular := by
  intro h
  let p (n : ℕ) := List.replicate n false ++ [true]
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n ↦ gappedBorder.leftQuotient (p n)) (t := Set.range gappedBorder.leftQuotient)
    (fun _ ↦ ⟨_, rfl⟩) h.finite_range_leftQuotient
  have hi : p j ∈ gappedBorder.leftQuotient (p i) :=
    (two_marked_runs_mem_gappedBorder_iff i j).2 hij
  rw [heq] at hi
  exact (lt_irrefl j) ((two_marked_runs_mem_gappedBorder_iff j j).1 hi)

/-- **Reversed binary border with a gap.** A word starts with a nonempty `w`, continues with
a nonempty `x`, and finishes with the letters of `w` in reverse order.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(j), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question specifies reversed ends with a nonempty gap over two letters. This definition
encodes that language. -/
def gappedReverseBorder : Language Bool :=
  {s | ∃ w x : List Bool, w ≠ [] ∧ x ≠ [] ∧ s = w ++ x ++ w.reverse}

/-- **One matching endpoint pair suffices for reversed borders.** A binary word admits a
nonempty reversed border and a nonempty gap exactly when it consists of a bit `b`, a nonempty
interior and another `b`: its endpoints agree and its length is at least three.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(j), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a regularity classification of the binary reversed-border language. The
endpoint-and-length characterization is proved here. -/
theorem mem_gappedReverseBorder_iff {s : List Bool} :
    s ∈ gappedReverseBorder ↔ ∃ b y, y ≠ [] ∧ s = b :: (y ++ [b]) := by
  constructor
  · rintro ⟨w, x, hw, hx, rfl⟩
    obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hw
    exact ⟨b, u ++ x ++ u.reverse, by simp [hx], by simp [List.append_assoc]⟩
  · rintro ⟨b, y, hy, rfl⟩
    exact ⟨[b], y, by simp, hy, by simp⟩

/-- **Separated reversed borders are regular.** Some finite-state DFA recognizes the binary
words `w ++ x ++ w.reverse` with neither `w` nor `x` empty.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 4(j), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks whether this binary reversed-border language is regular. The regularity proof
is given here. -/
theorem isRegular_gappedReverseBorder : gappedReverseBorder.IsRegular := by
  let piece (b : Bool) : Language Bool := {[b]} * (1 : Language Bool)ᶜ * {[b]}
  have hp (b : Bool) (s : List Bool) : s ∈ piece b ↔ ∃ y, y ≠ [] ∧ s = b :: (y ++ [b]) := by
    simp only [piece, mem_mul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨_, rfl, y, hy, rfl⟩, _, rfl, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨[b] ++ y, ⟨[b], rfl, y, hy, rfl⟩, [b], rfl, rfl⟩
  have heq : gappedReverseBorder = piece false + piece true := by
    ext s
    rw [mem_gappedReverseBorder_iff, mem_add, hp, hp]
    constructor
    · rintro ⟨b, h⟩
      cases b <;> simp_all
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  have hreg (b : Bool) : (piece b).IsRegular :=
    Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char b)
      Cslib.Language.IsRegular.one.compl) (Cslib.Language.IsRegular.char b)
  exact heq ▸ (hreg false).add (hreg true)

end Language
