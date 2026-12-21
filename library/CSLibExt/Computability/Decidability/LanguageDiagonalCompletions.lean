/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # Enumerability and diagonal completions of binary languages -/

public section

namespace BinaryLanguageDiagonal

open Encodable Nat.Partrec

private abbrev Word := List Bool
private abbrev Lang := Set Word

private def languageOf (c : Code) : Lang := {w | (c.eval (encode w)).Dom}

private theorem covered {L : Lang} (h : REPred (· ∈ L)) : ∃ c, languageOf c = L := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp h
  refine ⟨c, ?_⟩
  ext w
  change (c.eval (encode w)).Dom ↔ _
  rw [hc]
  simp only [encodek, Part.coe_some, Part.bind_some, Part.map, Part.assert, Part.some_dom,
    exists_prop, and_true]

/-- **Countability of the enumerable binary languages.**
Among all subsets of the finite binary words, those with a partial-recursive membership
recognizer form a countable set. Recognition means halting on the words in the language, with
no decision required for other words. It does not mean merely that the words can be put into
set-theoretic correspondence with natural numbers.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.6.1, Lemma 5.6.1, pp. 180–181, counts finite descriptions of recognizers
for binary languages. Here the count uses partial-recursive program codes on encoded bit lists. -/
theorem countable_recognizable : {L : Set (List Bool) | REPred (· ∈ L)}.Countable :=
  (Set.countable_range languageOf).mono fun _ h => covered h

private def row (n : ℕ) := languageOf (Denumerable.ofNat Code n)

private theorem row_covers {L : Lang} (h : REPred (· ∈ L)) : ∃ n, row n = L := by
  obtain ⟨c, rfl⟩ := covered h
  exact ⟨encode c, by simp [row, Denumerable.ofNat_encode]⟩

private def completion (b : ℕ) (P : Lang) (T : Set ℕ) : Lang := {w |
  if w.length ≤ b then w ∈ P else
    let k := w.length - (b + 1)
    if k % 3 = 0 then w ∉ row (k / 3)
    else if k % 3 = 1 then w ∈ row (k / 3) else k / 3 ∈ T}

private def witness (b i tag : ℕ) : Word := List.replicate (b + 1 + 3 * i + tag) false

private theorem witness_spec (b i tag : ℕ) (ht : tag < 3) (P : Lang) (T : Set ℕ) :
    witness b i tag ∈ completion b P T ↔
      (if tag = 0 then witness b i tag ∉ row i else if tag = 1 then witness b i tag ∈ row i
        else i ∈ T) := by
  simp only [completion, Set.mem_ofPred_eq, witness, List.length_replicate]
  rw [ite_eq_right (by omega)]
  have hmod : (b + 1 + 3 * i + tag - (b+1)) % 3 = tag := by omega
  have hdiv : (b + 1 + 3 * i + tag - (b+1)) / 3 = i := by omega
  rw [hmod, hdiv]

private theorem both_escape (b : ℕ) (P : Lang) (T : Set ℕ) :
    ¬ REPred (· ∈ completion b P T) ∧ ¬ REPred (· ∉ completion b P T) := by
  constructor
  · intro hr
    obtain ⟨i, hi⟩ := row_covers hr
    have hw := witness_spec b i 0 (by decide) P T
    rw [hi] at hw
    simp at hw
  · intro hr
    obtain ⟨i, hi⟩ := row_covers (L := (completion b P T)ᶜ) hr
    have hw := witness_spec b i 1 (by decide) P T
    rw [hi] at hw
    simp at hw

/-- **Continuum many nonenumerable completions after any bounded observations.**
Prescribe answers $P(w)$ for every binary word of length at most $b$, where $b$ is any natural
number. Exactly continuum many languages agree with those answers while neither membership
nor nonmembership is recognizable by a partial-recursive program on encoded binary words.
Here continuum is the cardinality of all sets of natural numbers; the prescription may be
arbitrary and the empty word is among the fixed observations.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §§5.6.2–5.6.3, Lemma 5.6.2 and Theorem 5.6.3, pp. 181–184, and §5.8,
Theorem 5.8.1, p. 186 (not read; unverified). The book proves uncountability of all binary
languages and existence of a nonenumerable one, and Theorem 5.8.1 gives one language such that
neither it nor its complement is enumerable. The prescribed answers and the exact cardinality
are proved here. -/
theorem continuum_completions (b : ℕ) (P : Set (List Bool)) :
    Cardinal.mk {L : Set (List Bool) // (∀ w : List Bool, w.length ≤ b → (w ∈ L ↔ w ∈ P)) ∧
      ¬ REPred (· ∈ L) ∧ ¬ REPred (· ∉ L)} = Cardinal.continuum := by
  let C := {L : Lang // (∀ w : Word, w.length ≤ b → (w ∈ L ↔ w ∈ P)) ∧
    ¬ REPred (· ∈ L) ∧ ¬ REPred (· ∉ L)}
  let inject (T : Set ℕ) : C := ⟨completion b P T, fun w hw => by simp [completion, hw],
    both_escape b P T⟩
  have hinj : Function.Injective inject := by
    intro S T he
    ext i
    have hh := congrArg (fun z : C => witness b i 2 ∈ z.val) he
    have hs := witness_spec b i 2 (by decide) P S
    have ht := witness_spec b i 2 (by decide) P T
    change (witness b i 2 ∈ completion b P S) = (witness b i 2 ∈ completion b P T) at hh
    simpa using hs.symm.trans ((iff_of_eq hh).trans ht)
  apply le_antisymm
  · calc _ ≤ Cardinal.mk (Set Word) := Cardinal.mk_subtype_le _
         _ = Cardinal.continuum := by
           rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0]
  · rw [← Cardinal.mk_set_nat]
    exact Cardinal.mk_le_of_injective hinj

/-- **Existence of a binary language with no recognizer.**
There is a set of finite binary words whose membership predicate is not recursively enumerable.
In fact the same language may be chosen so that nonmembership is not recursively enumerable
either, despite each word having a finite binary representation.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 5.6.3, p. 184, asserts existence of a nonenumerable language, and §5.8,
Theorem 5.8.1, p. 186 (not read; unverified), gives a language such that neither it nor its
complement is enumerable. Here recognizability is expressed by partial recursiveness, and the
proof is a diagonal argument over program codes. -/
theorem exists_neither_recognizable : ∃ L : Set (List Bool), ¬ REPred (· ∈ L) ∧ ¬ REPred (· ∉ L) :=
  ⟨_, both_escape 0 ∅ ∅⟩

end BinaryLanguageDiagonal
