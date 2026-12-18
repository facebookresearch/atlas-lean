/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SearchProblems

/-!
# Search relations of decoded instances

`decodedSearch Valid Sol` turns a search problem whose instances and answers are codes, values of
types with canonical bitstring encodings (`MetaMathlibExt.BitstringEncoding`), into a search
relation on all bitstrings (`Cslib.SearchProblemsWanted.SearchRel`): a bitstring that decodes to
a valid instance code has as answers the encodings of its answer codes, and every other bitstring
has exactly one answer, the empty bitstring.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.SearchProblemsWanted (SearchRel)

open Classical in
/-- **Search relations of decoded instances.** Let instances and answers be coded by the values of
two types, each with a canonical bitstring encoding; let $V$ be a predicate on instance codes
and $\mathrm{Sol}(s, I, c)$ a predicate on a bitstring $s$, an instance code $I$ and an answer
code $c$. In the search relation of decoded instances for $V$ and $\mathrm{Sol}$, a bitstring
$s$ that decodes to an instance code $I$ with $V(I)$ has as answers exactly the encodings of the
answer codes $c$ with $\mathrm{Sol}(s, I, c)$, and every other bitstring has exactly one answer,
the empty bitstring.

Source: derived here. -/
noncomputable def decodedSearch {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (Valid : α → Prop) (Sol : List Bool → α → β → Prop) : SearchRel := fun s y =>
  match bitDecode (α := α) s with
  | some I => if Valid I then decide (∃ c : β, y = bitEncode c ∧ Sol s I c) else decide (y = [])
  | none => decide (y = [])

section decodedSearch

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
  {Valid : α → Prop} {Sol : List Bool → α → β → Prop}

/-- **Answers of a valid instance.** If a bitstring $s$ decodes to an instance code $I$ with
$V(I)$, the answers of $s$ in the search relation of decoded instances for $V$ and $\mathrm{Sol}$
are exactly the encodings of the answer codes $c$ with $\mathrm{Sol}(s, I, c)$.

Source: derived here. -/
theorem decodedSearch_eq_true_iff_of_valid {s : List Bool} {I : α} (hs : bitDecode s = some I)
    (hI : Valid I) (y : List Bool) :
    decodedSearch Valid Sol s y = true ↔ ∃ c : β, y = bitEncode c ∧ Sol s I c := by
  simp [decodedSearch, hs, hI]

/-- **Answers of an invalid bitstring.** If a bitstring $s$ decodes to no instance code $I$ with
$V(I)$, its only answer in the search relation of decoded instances for $V$ and $\mathrm{Sol}$ is
the empty bitstring.

Source: derived here. -/
theorem decodedSearch_eq_true_iff_of_not_valid {s : List Bool}
    (hs : ∀ I : α, bitDecode s = some I → ¬ Valid I) (y : List Bool) :
    decodedSearch Valid Sol s y = true ↔ y = [] := by
  unfold decodedSearch
  rcases h : bitDecode (α := α) s with _ | I
  · simp
  · simp [hs I h]

end decodedSearch

end Cslib.Complexity
