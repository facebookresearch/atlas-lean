/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Dedup

/-! # Detecting repeated fields in a delimited word -/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Reading delimited fields.** Split a tagged word at its delimiters, starting with a
reversed partial field in the accumulator. Keep the final field even when it is empty.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3 (Spring 2018),
Exercise 3(v), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question concerns repeated binary fields separated by a distinct symbol, including empty
fields. This accumulator-based parser is defined here. -/
def scanDelimitedFields (acc : List α) : List (Option α) → List (List α)
  | [] => [acc.reverse]
  | none :: w => acc.reverse :: scanDelimitedFields [] w
  | some a :: w => scanDelimitedFields (a :: acc) w

/-- **Repeated fields.** A delimiter is represented by `none`; each ordinary letter is tagged
with `some`. A record belongs to this language when two different field positions hold the
same word. Empty fields count, including at either end of a record.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3 (Spring 2018),
Exercise 3(v), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about nonregularity with binary field contents and a distinct separator. The
tagged language for an arbitrary content alphabet is defined here. -/
def repeatedFields (α : Type*) : Language (Option α) :=
  {w | ¬ (scanDelimitedFields [] w).Nodup}

private def fieldPrefix (xs : List (List α)) : List (Option α) :=
  xs.flatMap fun x => x.map some ++ [none]

private theorem scan_letters (x a : List α) (w : List (Option α)) :
    scanDelimitedFields a (x.map some ++ w) = scanDelimitedFields (x.reverse ++ a) w := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    simpa only [List.map_cons, List.cons_append, scanDelimitedFields, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nil_append] using ih (b :: a)

private theorem scan_prefix (xs : List (List α)) (w : List (Option α)) :
    scanDelimitedFields [] (fieldPrefix xs ++ w) = xs ++ scanDelimitedFields [] w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change scanDelimitedFields [] ((x.map some ++ [none]) ++ fieldPrefix xs ++ w) = _
    rw [List.append_assoc, List.append_assoc, scan_letters]
    simp [scanDelimitedFields, ih]

private theorem finishField (xs : List (List α)) (y : List α) :
    fieldPrefix xs ++ y.map some ∈ repeatedFields α ↔ ¬ (xs ++ [y]).Nodup := by
  change (¬ (scanDelimitedFields [] _).Nodup) ↔ _
  rw [scan_prefix]
  have he := scan_letters y ([] : List α) ([] : List (Option α))
  simpa [scanDelimitedFields] using congrArg (fun zs => ¬(xs ++ zs).Nodup) he |> Iff.of_eq

private theorem prefix_detect (xs : List (List α)) (hx : xs.Nodup) (y : List α) :
    fieldPrefix xs ++ y.map some ∈ repeatedFields α ↔ y ∈ xs := by
  classical
  rw [finishField, List.nodup_append]
  simp [hx]

/-- **State cost of remembering distinct fields.** Suppose a DFA with finitely many states
recognizes records that have a repeated field. For any catalogue of $n$ distinct possible
field words, at least $2^n$ states are necessary.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3 (Spring 2018),
Exercise 3(v), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary nonregularity by repeated fields. The exponential catalogue bound
for arbitrary content alphabets is proved here. -/
theorem card_le_of_recognizes_repeatedFields {Q : Type*} [Fintype Q] (D : DFA (Option α) Q)
    (hD : D.accepts = repeatedFields α) (n : ℕ) (f : Fin n ↪ List α) :
    2 ^ n ≤ Fintype.card Q := by
  classical
  let pre (S : Finset (Fin n)) := fieldPrefix (S.toList.map f)
  have probe (S : Finset (Fin n)) (i : Fin n) :
      pre S ++ (f i).map some ∈ D.accepts ↔ i ∈ S := by
    rw [hD]
    change fieldPrefix _ ++ _ ∈ repeatedFields α ↔ _
    rw [prefix_detect _ (S.nodup_toList.map f.injective)]
    simp
  have inject : Function.Injective (fun S => D.eval (pre S)) := by
    intro S T he
    ext i
    rw [← probe S i, ← probe T i, DFA.mem_accepts, DFA.mem_accepts, DFA.eval,
      DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    exact Iff.of_eq (congrArg (fun q => D.evalFrom q ((f i).map some) ∈ D.accept) he)
  simpa using Fintype.card_le_of_injective _ inject

/-- **Repeated fields cannot be recognized by finite state.** A single available content
letter suffices for nonregularity: field lengths alone allow arbitrarily many different fields.
The delimiter is distinct from every content letter.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3 (Spring 2018),
Exercise 3(v), p. 23 of Lecture 3 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The binary case is posed as an exercise; the result for every nonempty content alphabet is
proved here. -/
theorem not_isRegular_repeatedFields [Nonempty α] : ¬ (repeatedFields α).IsRegular := by
  rintro ⟨Q, _, D, hD⟩
  let n := Fintype.card Q
  let f : Fin n ↪ List α := {
    toFun := fun i => List.replicate i.val (Classical.arbitrary α)
    inj' := fun i j he => Fin.ext (by simpa using congrArg List.length he) }
  exact (Nat.not_le_of_lt n.lt_two_pow_self) (card_le_of_recognizes_repeatedFields D hD n f)

end Cslib.Language
