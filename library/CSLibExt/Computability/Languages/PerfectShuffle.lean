/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Interleave
public import Mathlib.Computability.NFA
import Mathlib.Data.List.Induction
import CSLibExt.Computability.Automata.Transducers.Sequential

/-!
# Perfect shuffle and even-position projection of regular languages
-/

@[expose] public section

namespace Cslib.Language

open Cslib.Automata

variable {α : Type*}

/-- **The perfect shuffle** of two languages consists of the words $x_1y_1\cdots x_ny_n$, with
letters $x_i,y_i$, such that $x_1\cdots x_n$ is in the first language and $y_1\cdots y_n$ in the
second.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(d), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines alternating interleaving on equal-length binary words and asks for closure.
The operation on arbitrary alphabets is defined here. -/
def perfectShuffle (L K : Language α) : Language α :=
  {w | ∃ x ∈ L, ∃ y ∈ K, x.length = y.length ∧ x.interleave y = w}

/-- **Even-position projection** keeps the letters in positions $2,4,6,\ldots$, counting from one.
An unpaired final letter is discarded.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 4 (Nondeterministic Automata), p. 19 (PDF p. 78), Exercise 6(n),
for finite alphabets; the operation here is defined over any alphabet. -/
def evenPositions : List α → List α
  | _ :: b :: w => b :: evenPositions w
  | _ => []

private def pick : Bool → List α → List α
  | false, w => evenPositions w
  | true, [] => []
  | true, a :: w => a :: evenPositions w

private theorem pick_nil (keep : Bool) : pick keep ([] : List α) = [] := by cases keep <;> rfl

private theorem pick_cons (keep : Bool) (a : α) (w : List α) :
    pick keep (a :: w) = (if keep then a :: pick false w else pick true w) := by
  cases keep <;> cases w <;> rfl

-- A selector emits at every other step. Its start bit chooses the first position to emit;
-- the set of final bits can require complete pairs or allow a final unpaired letter.
private def selector (start : Bool) (final : Set Bool) : SequentialTransducer Bool α α where
  step b a := (!b, if b then [a] else [])
  start := start
  accept := final
  initOut := []
  finalOut _ := []

private theorem selector_run (start keep : Bool) (final : Set Bool) (w : List α) :
    (selector start final).runFrom keep w =
      (if w.length % 2 = 0 then keep else !keep, pick keep w) := by
  induction w generalizing keep with
  | nil => simp [SequentialTransducer.runFrom, pick_nil]
  | cons a w ih =>
    have hp : (a :: w).length % 2 = 0 ↔ ¬w.length % 2 = 0 := by
      simp only [List.length_cons]; omega
    cases keep
    · change (selector start final).runFrom true w = _
      simp only [ih, hp]
      by_cases h : w.length % 2 = 0 <;> simp [h, pick_cons]
    · change (((selector start final).runFrom false w).1, a ::
        ((selector start final).runFrom false w).2) = _
      simp only [ih, hp]
      by_cases h : w.length % 2 = 0 <;> simp [h, pick_cons]

private theorem mem_selector_preimage (start : Bool) (final : Set Bool) (L : Language α)
    (w : List α) : w ∈ (selector start final).preimage L ↔
      (if w.length % 2 = 0 then start else !start) ∈ final ∧ pick start w ∈ L := by
  change (∃ y ∈ L, ((selector start final).runFrom start w).1 ∈ final ∧
    ([] ++ ((selector start final).runFrom start w).2) ++ [] = y) ↔ _
  rw [selector_run]
  simp [and_comm]

private theorem pick_interleave {x y : List α} (h : x.length = y.length) :
    pick true (x.interleave y) = x ∧ pick false (x.interleave y) = y := by
  induction x generalizing y with
  | nil => obtain rfl : y = [] := List.length_eq_zero_iff.mp h.symm; simp [pick_nil]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨hx, hy⟩ := ih (y := y) (by simpa using h)
      simp [pick_cons, hx, hy]

private theorem interleave_pick (w : List α) (h : w.length % 2 = 0) :
    (pick true w).length = (pick false w).length ∧ (pick true w).interleave (pick false w) = w := by
  induction w using List.twoStepInduction with
  | nil => simp [pick_nil]
  | singleton => simp at h
  | cons_cons a b w ih _ =>
    have hw : w.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    simp [pick_cons, (ih hw).1, (ih hw).2]

/-- **Regular languages are closed under perfect shuffle.** Over any alphabet, alternating the
letters of equal-length words from two regular languages, starting with the first word, gives a
regular language.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 4 (Nondeterministic Automata), p. 19 (PDF p. 78), Exercise 7(d),
which asks for the binary case; the arbitrary-alphabet closure is proved here. -/
theorem IsRegular.perfectShuffle {L K : Language α} (hL : L.IsRegular) (hK : K.IsRegular) :
    (Cslib.Language.perfectShuffle L K).IsRegular := by
  have heq : Cslib.Language.perfectShuffle L K = (selector true {true}).preimage L ⊓
      (selector false Set.univ).preimage K := by
    ext w
    change w ∈ Cslib.Language.perfectShuffle L K ↔ w ∈ (selector true {true}).preimage L ∧
      w ∈ (selector false Set.univ).preimage K
    simp only [mem_selector_preimage, Set.mem_singleton_iff, Set.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, y, hy, h, rfl⟩
      have hp := pick_interleave h
      simpa [List.length_interleave, h, ← two_mul, hp.1, hp.2] using And.intro hx hy
    · rintro ⟨⟨hf, hx⟩, hy⟩
      have h : w.length % 2 = 0 := by simpa using hf
      exact ⟨_, hx, _, hy, interleave_pick w h⟩
  rw [heq]
  exact Language.IsRegular.inf ((selector true {true}).isRegular_preimage hL)
    ((selector false Set.univ).isRegular_preimage hK)

/-- **Inverse even-position projection preserves regularity.** For a regular language $L$, the words
whose subsequence of letters in positions $2,4,6,\ldots$ belongs to $L$ form a regular language.
The words may have even or odd length.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(o), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of the inverse image of even-position projection. The proof here
works on arbitrary alphabets, including odd-length inputs. -/
theorem IsRegular.evenPositions_preimage {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular (evenPositions ⁻¹' L) := by
  have h : evenPositions ⁻¹' L = (selector false Set.univ).preimage L := by
    ext w
    change evenPositions w ∈ L ↔ w ∈ (selector false Set.univ).preimage L
    rw [mem_selector_preimage]
    exact ⟨fun hw => ⟨Set.mem_univ _, hw⟩, And.right⟩
  rw [h]
  exact (selector false Set.univ).isRegular_preimage hL

private def projectionNFA {σ : Type*} (M : DFA α σ) : NFA α σ where
  start := {M.start}
  step q b := {r | ∃ a, M.step (M.step q a) b = r}
  accept := {q | q ∈ M.accept ∨ ∃ a, M.step q a ∈ M.accept}

private theorem projectionNFA_spec {σ : Type*} (M : DFA α σ) (S : Set σ) (v : List α) :
    v ∈ (projectionNFA M).acceptsFrom S ↔
      ∃ q ∈ S, ∃ w ∈ M.acceptsFrom q, evenPositions w = v := by
  induction v generalizing S with
  | nil =>
    rw [NFA.nil_mem_acceptsFrom]
    constructor
    · rintro ⟨q, hq, h | ⟨a, ha⟩⟩
      · exact ⟨q, hq, [], h, rfl⟩
      · exact ⟨q, hq, [a], ha, rfl⟩
    · rintro ⟨q, hq, w, hw, h⟩
      refine ⟨q, hq, ?_⟩
      match w with
      | [] => exact Or.inl hw
      | [a] => exact Or.inr ⟨a, hw⟩
      | a :: b :: w => cases h
  | cons b v ih =>
    rw [NFA.cons_mem_acceptsFrom, ih]
    constructor
    · rintro ⟨r, hr, w, hw, h⟩
      obtain ⟨q, hq, a, rfl⟩ := NFA.mem_stepSet.mp hr
      exact ⟨q, hq, a :: b :: w, hw, congrArg (b :: ·) h⟩
    · rintro ⟨q, hq, w, hw, h⟩
      match w with
      | [] | [_] => cases h
      | a :: c :: w =>
        change c :: evenPositions w = b :: v at h
        obtain ⟨rfl, htail⟩ := List.cons.inj h
        exact ⟨_, NFA.mem_stepSet.mpr ⟨q, hq, a, rfl⟩, w, hw, htail⟩

/-- **Even-position projection preserves regularity.** The subsequences of letters in positions
$2,4,6,\ldots$ of the words of a regular language form a regular language, including the projections
of words of odd length.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(n), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of the even-position image. The proof here works on arbitrary
alphabets and includes odd-length inputs. -/
theorem IsRegular.evenPositions_image {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular (evenPositions '' L) := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine ⟨Set σ, inferInstance, (projectionNFA M).toDFA, ?_⟩
  rw [NFA.toDFA_correct, NFA.accepts_eq_acceptsFrom_start]
  ext v
  rw [projectionNFA_spec]
  change (∃ q ∈ ({M.start} : Set σ), ∃ w ∈ M.acceptsFrom q, evenPositions w = v) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rfl

end Cslib.Language
