/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.Fin.VecNotation

/-! # A worked subset construction with four unreachable subsets -/

@[expose] public section

namespace ReachableSubsets

private abbrev has (s : Fin 8) (q : Fin 3) : Prop := s.val.testBit q.val = true

/-- **Successor masks for a three-state automaton with one silent edge.**
Number the states $0,1,2$, and encode a subset by assigning weight $2^q$ to state $q$. A silent
step is available only from zero to one. On $a$ (false) the successors of the three states are
respectively two, zero, and one; on $b$ (true) only state two moves, to either one or two.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, example following Theorem 2.5.2, pp. 44–45, displays the nondeterministic
table with states numbered one through three. We store its targets as zero-based bit masks. -/
def targets (q : Fin 3) : Option Bool → Fin 8
  | none => ![2,0,0] q
  | some false => ![4,1,2] q
  | some true => ![0,0,6] q

/-- **Nondeterministic source of the eight-row subset table.**
The binary epsilon-NFA starts at zero and accepts at one, with $a$ false and $b$ true. Its
single silent edge goes from zero to one, so the empty word is accepted although the start and
final states are different.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, pp. 44–45. The three-state example is represented with the native epsilon
closure and a zero-based renumbering rather than its one-based labels. -/
def source : εNFA Bool (Fin 3) where
  step q c := {t | (targets q c).val.testBit t.val = true}
  start := {0}
  accept := {1}

/-- **The displayed deterministic transition on all eight subset masks.**
From an arbitrary subset of the three original states, consume $a$ (false) or $b$ (true) and
take the silent closure of the result. The input subset is not silently closed first. Bit $q$
of the returned mask records membership of state $q$. This includes the four unreachable rows.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, p. 46, displays both columns of the subset transition table. We order its
rows by the binary mask, not by the order of the subsets on the printed page. -/
def next (s : Fin 8) (b : Bool) : Fin 8 :=
  if b then ![0,0,0,0,6,6,6,6] s else ![0,4,3,7,2,6,3,7] s

private theorem silent (q t : Fin 3) : t ∈ source.step q none ↔ q = 0 ∧ t = 1 := by
  change (targets q none).val.testBit t.val = true ↔ _
  decide +revert

private theorem closed (S : Set (Fin 3)) (t : Fin 3) :
    t ∈ source.εClosure S ↔ t ∈ S ∨ t = 1 ∧ 0 ∈ S := by
  constructor
  · apply source.εClosure_min (T := {i | i ∈ S ∨ i = 1 ∧ 0 ∈ S}) (fun _ h => Or.inl h) _
    rintro i (hi | ⟨hi,h₀⟩) j hj
    · obtain ⟨rfl,rfl⟩ := (silent i j).mp hj
      exact Or.inr ⟨rfl, hi⟩
    · obtain ⟨hij,_⟩ := (silent i j).mp hj
      omega
  · rintro (h | ⟨rfl,h⟩)
    · exact source.subset_εClosure S h
    · exact source.mem_εClosure_of_mem_step ((silent 0 1).mpr ⟨rfl,rfl⟩)
        (source.subset_εClosure S h)

/-- **Every table entry computes the native one-symbol transition.**
For each of the eight three-bit masks and either input letter, the decoded next mask equals
the union of the silent closures of the one-letter successors of the states already present.
No reachable-state or closure hypothesis is imposed on the mask.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, p. 46, displayed subset construction and its worked sixteen entries.
Here each is checked against the actual epsilon-NFA step rather than a second copy of the table. -/
theorem table_correct (s : Fin 8) (b : Bool) : source.stepSet {q | s.val.testBit q.val} b =
    {q | (next s b).val.testBit q.val} := by
  ext t
  simp only [εNFA.mem_stepSet_iff, closed, Set.mem_ofPred_eq]
  change (∃ q, has s q ∧ (has (targets q (some b)) t ∨ t = 1 ∧ has (targets q (some b)) 0)) ↔ _
  decide +revert

/-- **Reachable states of the determinization.**
On a word over $a,b$ (false,true), start the subset machine at mask three and fold the two
transition columns from left to right. Its mask represents exactly the native epsilon-NFA
reachable set. The masks reached by some word are precisely zero, three, six, and seven;
these are reached already by $b$, the empty word, $ab$, and $a$, respectively.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, pp. 45–48, starts at the silent closure, gives the transition table and
removes four unreachable subsets. Here the set equality is proved on arbitrary finite words. -/
theorem reachable_masks :
    (∀ w : List Bool, source.eval w = {q | (w.foldl next 3).val.testBit q.val}) ∧
    (∀ s : Fin 8, (∃ w : List Bool, w.foldl next 3 = s) ↔ s = 0 ∨ s = 3 ∨ s = 6 ∨ s = 7) := by
  constructor
  · intro w
    induction w using List.reverseRecOn with
    | nil =>
      ext q
      rw [εNFA.eval_nil, closed]
      change (q = 0 ∨ q = 1 ∧ (0 : Fin 3) = 0) ↔ has 3 q
      decide +revert
    | append_singleton w b ih =>
      rw [εNFA.eval_append_singleton, ih, table_correct, List.foldl_append]
      rfl
  · intro s
    let R (i : Fin 8) := i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 7
    have step : ∀ i b, R i → R (next i b) := by unfold R; decide
    constructor
    · rintro ⟨w,rfl⟩
      change R _
      induction w using List.reverseRecOn with
      | nil => exact Or.inr (Or.inl rfl)
      | append_singleton w b ih => simpa using step _ b ih
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨[true],rfl⟩
      · exact ⟨[],rfl⟩
      · exact ⟨[false,true],rfl⟩
      · exact ⟨[false],rfl⟩

/-- **The trimmed deterministic automaton.**
Keep only the reachable subsets, numbered zero, one, two, three for masks $3,7,6,0$ respectively.
State zero starts and all states except the last accept. The last state traps both letters.
The other states follow the restricted subset table, with false meaning $a$ and true $b$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, pp. 47–48, displays the remaining four-state deterministic diagram. We
encode its states by four indices, keeping the empty subset rather than dropping the trap. -/
def trimmed : DFA Bool (Fin 4) where
  step q b := if b then ![3,2,2,3] q else ![1,1,0,3] q
  start := 0
  accept := {q | q ≠ 3}

/-- **Removing the four unreachable subsets preserves exactly the accepted language.**
For every finite binary input, the four-state trimmed DFA accepts if and only if the original
three-state epsilon-NFA accepts. Furthermore, any two distinct trimmed states have different
future acceptance behavior, witnessed by the empty word, $b$, or $ab$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.5, pp. 47–48, asserts language preservation for the four retained subsets.
The short distinguishing suffixes and pairwise distinguishability are verified here. -/
theorem trimmed_correct : trimmed.accepts = source.accepts ∧
    ∀ p q : Fin 4, p ≠ q → ∃ w ∈ [[],[true],[false,true]],
      ¬ (w ∈ trimmed.acceptsFrom p ↔ w ∈ trimmed.acceptsFrom q) := by
  let mask (q : Fin 4) : Fin 8 := ![3,7,6,0] q
  have move : ∀ q b, mask (trimmed.step q b) = next (mask q) b := by decide
  have run (w : List Bool) : mask (trimmed.eval w) = w.foldl next 3 := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih => simp [DFA.eval_append_singleton, move, ih]
  constructor
  · ext w
    change trimmed.eval w ≠ 3 ↔ ∃ t ∈ ({1} : Set (Fin 3)), t ∈ source.eval w
    rw [reachable_masks.1, ← run]
    simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
    exact (by decide : ∀ q : Fin 4, q ≠ 3 ↔ (mask q).val.testBit 1) _
  · change ∀ p q : Fin 4, p ≠ q → ∃ w ∈ [[],[true],[false,true]],
        ¬ (trimmed.evalFrom p w ≠ 3 ↔ trimmed.evalFrom q w ≠ 3)
    decide

end ReachableSubsets
