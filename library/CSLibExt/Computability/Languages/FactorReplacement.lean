/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegularShuffle
import CSLibExt.Computability.Languages.Finite

/-! # Replacing one contiguous factor in a regular language -/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **One factor replacement.** For input language $L$, a removal language $U$, and an insertion
language $V$, the results are all words $xvy$ for which some $xuy$ lies in $L$, with $u\in U$
and $v\in V$. Either chosen factor can be empty if its language contains the empty word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(c,d), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise specifies insertion or deletion of one designated letter and asks for regularity.
Replacement between two arbitrary factor languages is defined here. -/
def replaceOneFactor (L U V : Language α) : Language α :=
  {w | ∃ x u v y : List α, u ∈ U ∧ v ∈ V ∧ x ++ u ++ y ∈ L ∧ w = x ++ v ++ y}

open RegularShuffle in
private theorem replace_eq {σ : Type*} (M : DFA α σ) (U V : Language α) :
    replaceOneFactor M.accepts U V = ⨆ p ∈ ({p : σ × σ | ∃ u ∈ U, M.evalFrom p.1 u = p.2}),
      fromTo M M.start {p.1} * (V * fromTo M p.2 M.accept) := by
  ext w
  simp only [Language.mem_iSup, Language.mem_mul, mem_fromTo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, u, v, y, hu, hv, hxy, rfl⟩
    refine ⟨(M.eval x, M.evalFrom (M.eval x) u), ?_, x, rfl, v ++ y, ⟨v, hv, y, ?_, rfl⟩,
      List.append_assoc .. |>.symm⟩
    · exact ⟨u, hu, rfl⟩
    · simpa only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] using hxy
  · rintro ⟨⟨p, q⟩, ⟨u, hu, hq⟩, x, hx, _, ⟨v, hv, y, hy, rfl⟩, rfl⟩
    refine ⟨x, u, v, y, hu, hv, ?_, (List.append_assoc ..).symm⟩
    simpa only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hx, hq] using hy

/-- **A regular insertion language suffices.** Replacing a single factor from $U$ by one from
$V$ preserves regularity of $L$ whenever $V$ is regular. No regularity or decidability is
assumed for $U$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(c,d), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about the single-letter marker edits. Closure for arbitrary removal sets and
regular insertion languages is proved here. -/
theorem IsRegular.replaceOneFactor {L V : Language α} (hL : L.IsRegular) (U : Language α)
    (hV : V.IsRegular) : (Cslib.Language.replaceOneFactor L U V).IsRegular := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  rw [replace_eq]
  exact IsRegular.iSup fun _ _ => IsRegular.mul (RegularShuffle.fromTo_isRegular _ _ _)
    (IsRegular.mul hV (RegularShuffle.fromTo_isRegular _ _ _))

/-- **Inserting a marker once.** Given a letter $a$ and a regular language $L$, inserting $a$
at one position of any word of $L$ yields a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(c), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity after inserting one designated marker. The proof here works with
any alphabet and designated letter. -/
theorem IsRegular.insertMarkerOnce {L : Language α} (hL : L.IsRegular) (a : α) :
    Language.IsRegular {w : List α | ∃ x y, x ++ y ∈ L ∧ w = x ++ a :: y} := by
  refine (congrArg _root_.Language.IsRegular ?_).mpr
    (IsRegular.replaceOneFactor hL ({[]} : Language α) (IsRegular.singleton_word [a]))
  ext w
  change (∃ x y, x ++ y ∈ L ∧ w = x ++ a :: y) ↔ ∃ x u v y : List α,
    u = [] ∧ v = [a] ∧ x ++ u ++ y ∈ L ∧ w = x ++ v ++ y
  simp [List.append_assoc]

/-- **Deleting a marker once.** Given a letter $a$ and a regular language $L$, delete one
occurrence of $a$ in a word of $L$. The set of all resulting words is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(d), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity after deleting one occurrence of the designated marker. The
proof here works with any alphabet and designated letter. -/
theorem IsRegular.deleteMarkerOnce {L : Language α} (hL : L.IsRegular) (a : α) :
    Language.IsRegular {w : List α | ∃ x y, x ++ a :: y ∈ L ∧ w = x ++ y} := by
  refine (congrArg _root_.Language.IsRegular ?_).mpr
    (IsRegular.replaceOneFactor hL ({[a]} : Language α) (IsRegular.singleton_word []))
  ext w
  change (∃ x y, x ++ a :: y ∈ L ∧ w = x ++ y) ↔ ∃ x u v y : List α,
    u = [a] ∧ v = [] ∧ x ++ u ++ y ∈ L ∧ w = x ++ v ++ y
  simp [List.append_assoc]

end Cslib.Language
