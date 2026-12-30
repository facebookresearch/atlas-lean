/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import CSLibExt.ComputerScience.ConjunctiveQueryAnswers

/-!
# Enumeration with linear preprocessing and constant delay

An enumeration emits a sequence of answers and then signals the end. The word-RAM trace
records intermediate outputs before the exact halt time. For a fixed conjunctive query,
the input is the database and the output set is the query's answer set.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.Enumeration

open Cslib.Computability.Machines.WordRAM
open Cslib.Databases.ConjunctiveQueries (Assign DB)
open Cslib.Databases.ConjunctiveQueries.WithConstants

variable {X Y : Type*}

/-- The timed answers and the mandatory end signal of one enumeration call.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
structure Transcript (Y : Type*) where
  /-- Answer times and values in output order. -/
  entries : List (ℕ × Y)
  /-- Time of the end signal, even for an empty result. -/
  finish : ℕ

/-- The transcript lists precisely the requested answers, each once.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
def Transcript.Exact (h : Transcript Y) (ys : Set Y) : Prop :=
  (h.entries.map Prod.snd).Nodup ∧ ∀ y, y ∈ h.entries.map Prod.snd ↔ y ∈ ys

/-- The first event occurs within `first` steps of `start`. Consecutive events occur
in strictly increasing time order, at most `delay` steps apart. The end signal is an
event, including when it is the only one.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
def Transcript.Within (h : Transcript Y) (start first delay : ℕ) : Prop :=
  let times := h.entries.map Prod.fst ++ [h.finish]
  (∀ t ∈ times.head?, start ≤ t ∧ t ≤ start + first) ∧
    times.IsChain (fun i j ↦ i < j ∧ j ≤ i + delay)

/-- For a dynamic call after preprocessing and the latest update, the first event
has the same delay bound from invocation as each later event has from its predecessor.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
def Transcript.Dynamic (h : Transcript Y) (invocation delay : ℕ) : Prop :=
  h.Within invocation delay delay

/-- With no answers, the end signal alone must meet the first deadline. -/
theorem Transcript.within_nil_iff (start first delay t : ℕ) :
    (Transcript.mk (Y := Y) [] t).Within start first delay ↔
      start ≤ t ∧ t ≤ start + first := by
  simp [Within]

/-- The end signal follows the last answer within one delay bound.
This is the boundary condition of `List.isChain_append` for the final singleton. -/
theorem Transcript.Within.finish_le {h : Transcript Y} {start first delay t : ℕ}
    {y : Y} {l : List (ℕ × Y)} (hb : h.Within start first delay)
    (he : h.entries = l ++ [(t, y)]) : h.finish ≤ t + delay :=
  ((List.isChain_append.mp hb.2).2.2 t (by simp [he]) _ rfl).2

/-- A fixed input and output representation for a unit-cost word RAM. The input size
counts words. Each answer has a fixed, injective representation as a list of word values.
The length of the list can vary with the answer.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
structure Encoding (X Y : Type*) where
  /-- Input length in words. -/
  size : X → ℕ
  /-- Bits per word at each input length. -/
  width : ℕ → ℕ
  /-- Memory cells at each input length. -/
  space : ℕ → ℕ
  /-- The input fits, and all memory cells are addressable. -/
  addressable : ∀ n, n ≤ space n ∧ space n ≤ 2 ^ width n
  /-- The word width is logarithmically bounded. -/
  logarithmic : FineGrainedWidth width
  /-- Input words occupying the initial segment of memory. -/
  input : ∀ x, Fin (size x) → BitVec (width (size x))
  /-- The word sequence required for each answer, independent of the input size. -/
  output : Y ↪ List ℕ

/-- The states through a halt after `n` unit-cost steps on the given input.
The counter, registers and unused cells start at zero. Each step must fetch and
execute an instruction successfully. -/
def Encoding.Executes (E : Encoding X Y) (p : List Instruction) (x : X) (n : ℕ)
    (s : ℕ → State (E.width (E.size x)) (E.space (E.size x))) : Prop :=
  s 0 = { pc := 0, reg := fun _ ↦ 0,
          mem := fun a ↦ if h : a.val < E.size x then E.input x ⟨a.val, h⟩ else 0 } ∧
    p.length ≤ (s n).pc ∧
    ∀ t < n, (p[(s t).pc]?).bind (fun i ↦ step i (s t)) = some (s (t + 1))

private theorem runExact_iff_trace {w S : ℕ} (p : List Instruction) (n : ℕ)
    (a b : State w S) :
    runExact p n a = some b ↔
      ∃ s : ℕ → State w S, s 0 = a ∧ s n = b ∧ p.length ≤ (s n).pc ∧
        ∀ t < n, (p[(s t).pc]?).bind (fun i ↦ step i (s t)) = some (s (t + 1)) := by
  induction n generalizing a with
  | zero =>
    rw [runExact_zero]
    constructor
    · split
      · intro e
        exact ⟨fun _ ↦ a, rfl, Option.some.inj e, by assumption, by simp⟩
      · simp
    · rintro ⟨s, rfl, rfl, h, _⟩
      simp [h]
  | succ n ih =>
    rw [runExact_succ]
    constructor
    · intro h
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a', ha', h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, rfl, hb, halt, hs⟩ := (ih a').mp h
      refine ⟨fun t ↦ Nat.casesOn t a s, rfl, hb, halt, ?_⟩
      rintro (_ | t) ht
      · exact Option.bind_eq_some_iff.mpr ⟨i, hi, ha'⟩
      · exact hs t (Nat.lt_of_succ_lt_succ ht)
    · rintro ⟨s, rfl, hb, halt, hs⟩
      obtain ⟨i, hi, ht⟩ := Option.bind_eq_some_iff.mp (hs 0 (Nat.zero_lt_succ _))
      refine Option.bind_eq_some_iff.mpr ⟨i, hi, Option.bind_eq_some_iff.mpr ⟨_, ht, ?_⟩⟩
      exact (ih _).mpr ⟨fun t ↦ s (t + 1), rfl, hb, halt, fun t h ↦ hs _ (Nat.succ_lt_succ h)⟩

/-- A word-RAM run ends in the specified state at exactly time `n` if and only if
there is an execution trace with that state at time `n`. -/
theorem Encoding.runsIn_iff_exists_trace (E : Encoding X Y) (p : List Instruction)
    (x : X) (n : ℕ) (b : State (E.width (E.size x)) (E.space (E.size x))) :
    RunsIn p E.width E.space (E.input x) n b ↔ ∃ s, E.Executes p x n s ∧ s n = b := by
  rw [runsIn_iff, and_iff_right E.addressable, runExact_iff_trace]
  constructor
  · rintro ⟨s, h0, hb, hh, hs⟩
    exact ⟨s, ⟨h0, hh, hs⟩, hb⟩
  · rintro ⟨s, ⟨h0, hh, hs⟩, hb⟩
    exact ⟨s, h0, hb, hh, hs⟩

/-- Each execution of instruction `write` outputs one word from register zero. Instruction
`emit` marks the completion of an answer at that time. Both cost one step. The entire
output stream up to the halt must equal the answer codes and their timed delimiters in
order, with no missing or extra words. The halt signals the end. -/
def Encoding.Produces (E : Encoding X Y) (p : List Instruction) (write emit : ℕ)
    (x : X) (h : Transcript Y) : Prop :=
  write ≠ emit ∧ ∃ s, E.Executes p x h.finish s ∧
    (List.range h.finish).filterMap (fun t ↦
      if (s t).pc = write then some (Sum.inl ((s t).reg 0).toNat)
      else if (s t).pc = emit then some (Sum.inr t) else none) =
    h.entries.flatMap fun e ↦ (E.output e.2).map Sum.inl ++ [Sum.inr e.1]

/-- **Enumeration with linear preprocessing and constant delay.** For a fixed encoding,
one unit-cost word-RAM program with logarithmically bounded word width lists exactly
`R x` without repetition on every input `x`, writing one word per output step and marking
the end of each answer in a separate step. For fixed constants `C` and `delay`, the
first answer or the empty result's end signal takes at most `C * (E.size x + 1)` steps.
Each later answer and the final signal take at most `delay` steps from the previous answer.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
def DelayClin (E : Encoding X Y) (R : X → Set Y) : Prop :=
  ∃ (p : List Instruction) (write emit C delay : ℕ), ∀ x, ∃ h : Transcript Y,
    h.Exact (R x) ∧ E.Produces p write emit x h ∧ h.Within 0 (C * (E.size x + 1)) delay

/-- Membership in `DelayClin` of the problem of listing `answers D Q` for each database `D`.
The schema and query are fixed, so the program and constants may depend on both.
Admissibility restricts the query to the given schema even though `answers` is defined
for arbitrary queries.

Source: N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with
functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880
<https://arxiv.org/abs/1712.07880>, Section 2 (enumeration complexity, the class
$\mathrm{DelayC}_{\mathrm{lin}}$) (not read; unverified)

Source: C. Berkholz, J. Keppeler and N. Schweikardt, "Answering conjunctive queries under
updates", *Proceedings of the 36th ACM PODS*, 2017, pp. 303–318; arXiv:1702.06370
<https://arxiv.org/abs/1702.06370>, Section 2 (RAM model, preprocessing time and delay)
(not read; unverified) -/
def QueryDelayClin (E : Encoding DB (List ℕ)) (S : Schema) (Q : Query)
    (_hQ : Q.Admissible S) : Prop :=
  DelayClin E (fun D ↦ answers D Q)

/-- An exact enumeration for an admissible query lists the head tuples of satisfying
active-domain assignments without repetition. This uses the first equivalence of
`mem_answers_iff_databaseActiveDomain`. -/
theorem Transcript.exact_answers_iff (h : Transcript (List ℕ)) (S : Schema) (Q : Query)
    (hQ : Q.Admissible S) (D : DB) :
    h.Exact (answers D Q) ↔
      (h.entries.map Prod.snd).Nodup ∧ ∀ y, y ∈ h.entries.map Prod.snd ↔
        ∃ σ : Assign, (∀ v ∈ Q.varOrder, σ v ∈ databaseActiveDomain D) ∧
          Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = y := by
  unfold Exact
  exact and_congr_right fun _ ↦ forall_congr' fun y ↦
    iff_congr Iff.rfl (mem_answers_iff_databaseActiveDomain S Q hQ D y).1

end Cslib.Databases.Enumeration
