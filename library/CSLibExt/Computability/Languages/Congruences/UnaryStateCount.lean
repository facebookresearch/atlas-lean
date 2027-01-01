/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Reductions
import CSLibExt.Computability.Languages.Congruences.Minimality
import Mathlib.Data.Nat.Find

/-!
# Minimum state count for a unary language

For an ultimately periodic set of lengths, the smallest complete unary DFA accepting exactly
those lengths has as many states as the least threshold plus the least positive period there.
-/

namespace Cslib.Language

open Cslib.Decidability (unaryLang)

private def unaryQuotient (S : Set ℕ) (i : ℕ) : Set.range (unaryLang S).leftQuotient :=
  ⟨(unaryLang S).leftQuotient (List.replicate i ()), _, rfl⟩

private theorem unaryQuotient_eq_iff {S : Set ℕ} {i d : ℕ} :
    unaryQuotient S i = unaryQuotient S (i + d) ↔ ∀ n ≥ i, (n ∈ S ↔ n + d ∈ S) := by
  rw [Subtype.ext_iff]
  change nerodeRel (unaryLang S) (List.replicate i ()) (List.replicate (i + d) ()) ↔ _
  rw [nerodeRel_iff]
  change (∀ w : List Unit, (List.replicate i () ++ w).length ∈ S ↔
    (List.replicate (i + d) () ++ w).length ∈ S) ↔ _
  simp only [List.length_append, List.length_replicate, Nat.add_right_comm i d]
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [List.length_replicate] using h (List.replicate k ())
  · exact fun h w ↦ h (i + w.length) (Nat.le_add_right ..)

/-- **Minimum state count for a unary language.** Let $S$ be a set of nonnegative integers.
For an integer $i\ge 0$, a period from $i$ is an integer $d>0$ such that for every integer
$n\ge i$, we have $n\in S$ if and only if $n+d\in S$.
Suppose $b$ is the least such threshold admitting any period, and $p$ is the least period from $b$.
Then $b+p$ is the least number of states of a complete deterministic finite automaton over a
one-letter alphabet accepting precisely the words whose lengths belong to $S$.

Source: M. Chrobak, *Finite automata and unary languages*, Theoretical Computer Science 47
(1986), 149–158. -/
public theorem isLeast_unaryLang_stateCount {S : Set ℕ} {b p : ℕ}
    (hb : IsLeast {i : ℕ | ∃ d : ℕ, 0 < d ∧ ∀ n ≥ i, (n ∈ S ↔ n + d ∈ S)} b)
    (hp : IsLeast {d : ℕ | 0 < d ∧ ∀ n ≥ b, (n ∈ S ↔ n + d ∈ S)} p) :
    IsLeast {m : ℕ | ∃ M : DFA Unit (Fin m), M.accepts = unaryLang S} (b + p) := by
  obtain ⟨hpos, hper⟩ := hp.1
  let f (i : Fin (b + p)) := unaryQuotient S i.val
  have separate (i j : ℕ) (hij : i < j) (hj : j < b + p) :
      unaryQuotient S i ≠ unaryQuotient S j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    intro he
    have hd : 0 < d := by omega
    have hshift := unaryQuotient_eq_iff.mp he
    have hi : b ≤ i := hb.2 ⟨d, hd, hshift⟩
    -- A shift by p takes every n ≥ b past i, where the collision gives period d.
    have hpd : p ≤ d := by
      apply hp.2
      refine ⟨hd, ?_⟩
      intro n hn
      calc
        n ∈ S ↔ n + p ∈ S := hper n hn
        _ ↔ n + p + d ∈ S := hshift _ (by omega)
        _ ↔ n + d ∈ S := by
          rw [Nat.add_right_comm]
          exact (hper _ (by omega)).symm
    omega
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (separate _ _ hij j.isLt he).elim
    · exact Fin.ext hij
    · exact (separate _ _ hij i.isLt he.symm).elim
  have hsurj : Function.Surjective f := by
    classical
    intro q
    have hex : ∃ i, unaryQuotient S i = q := by
      obtain ⟨w, hw⟩ := q.property
      refine ⟨w.length, Subtype.ext ?_⟩
      exact (congrArg (unaryLang S).leftQuotient
        (List.length_injective List.length_replicate)).trans hw
    -- A representative of length at least b + p can be shortened by p.
    let i := Nat.find hex
    have hi : unaryQuotient S i = q := Nat.find_spec hex
    refine ⟨⟨i, ?_⟩, hi⟩
    by_contra! h
    apply Nat.find_min hex (show i - p < i by omega)
    have step : unaryQuotient S (i - p) = unaryQuotient S (i - p + p) :=
      unaryQuotient_eq_iff.mpr fun n hn ↦ hper n (by omega)
    rwa [Nat.sub_add_cancel (by omega : p ≤ i), hi] at step
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨⟨DFA.reindex e.symm (unaryLang S).toDFA, ?_⟩, ?_⟩
  · rw [DFA.accepts_reindex, Language.accepts_toDFA]
  · rintro m ⟨M, hM⟩
    simpa only [← Nat.card_congr e, Nat.card_fin] using
      natCard_range_leftQuotient_le_natCard_state M hM

end Cslib.Language
