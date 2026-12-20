/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowth

import MathlibExt.GroupTheory.GroupGrowthGenerators
import Mathlib.Data.Fintype.Card

/-!
# The free-group upper bound for growth

For a group with a finite generating family indexed by `ι`, evaluation maps the free word ball
onto the group's word ball of the same radius. A word of length at most `r` can be encoded with
`r` slots, each containing a signed letter or a padding symbol, giving an exponential bound.

## References

* Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf),
  Universität Regensburg, summer semester 2022, version of July 29, 2022,
  Proposition 5.1.3(3), pp. 127–128.
-/

public section

namespace Group.Generators

variable {G ι : Type*} [Group G]

private theorem exists_padded_word {α : Type*} {r : ℕ} {w : List α} (hw : w.length ≤ r) :
    ∃ a : Fin r → Option α, (List.ofFn a).filterMap id = w := by
  induction r generalizing w with
  | zero =>
    have hw' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact ⟨Fin.elim0, by simp⟩
  | succ r ih =>
    cases w with
    | nil => exact ⟨fun _ => none, by simp⟩
    | cons x w =>
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le_succ hw)
      refine ⟨Fin.cons (some x) a, ?_⟩
      simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.filterMap_cons,
        id_eq, Option.elim_some, List.cons.injEq, true_and] using congrArg (List.cons x) ha

private theorem growth_le_padded_word_count [Finite ι] (P : Generators G ι) (r : ℕ) :
    P.growth r ≤ (2 * Nat.card ι + 1) ^ r := by
  classical
  let _ := Fintype.ofFinite ι
  let eval (a : Fin r → Option (ι × Bool)) : {g : G // P.wordLength g ≤ r} :=
    ⟨P.wordProd ((List.ofFn a).filterMap id),
      (P.wordLength_wordProd_le _).trans (by simpa using List.length_filterMap_le id (List.ofFn a))⟩
  have h : Function.Surjective eval := by
    rintro ⟨g, hg⟩
    obtain ⟨w, hw, rfl⟩ := (P.wordLength_le_iff g).mp hg
    obtain ⟨a, ha⟩ := exists_padded_word hw
    exact ⟨a, Subtype.ext (congrArg P.wordProd ha)⟩
  calc
    P.growth r ≤ Nat.card (Fin r → Option (ι × Bool)) := Nat.card_le_card_of_surjective eval h
    _ = (2 * Nat.card ι + 1) ^ r := by
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- **Growth is bounded by the free group on the generators.** For a group `G` with a generating
family `P` indexed by a finite type `ι`, and any natural radius `r`, the size of the closed word
ball for `P` is at most that of the radius-`r` ball in `FreeGroup ι` for its free basis. The latter
is at most `(2 * Nat.card ι + 1) ^ r`, where the alphabet has two signs per index and one padding
symbol. Thus in particular a finite generating set gives an at-most-exponential bound. The bounds
include radius zero and the empty generating family. See Clara Löh, *Geometric Group Theory*,
Proposition 5.1.3(3). -/
theorem growth_le_freeGroup_growth [Finite ι] (P : Generators G ι) (r : ℕ) :
    let Q := ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
    P.growth r ≤ Q.growth r ∧ Q.growth r ≤ (2 * Nat.card ι + 1) ^ r := by
  dsimp only
  let Q := ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
  change P.growth r ≤ Q.growth r ∧ Q.growth r ≤ _
  have heval (w : List (ι × Bool)) : P.lift (Q.wordProd w) = P.wordProd w := by
    simp [Q, wordProd]
  let eval (x : {x : FreeGroup ι // Q.wordLength x ≤ r}) : {g : G // P.wordLength g ≤ r} :=
    ⟨P.lift x, by
      obtain ⟨w, hw, he⟩ := (Q.wordLength_le_iff x.val).mp x.property
      exact (P.wordLength_le_iff _).mpr ⟨w, hw, (heval w).symm.trans (congrArg P.lift he)⟩⟩
  have hs : Function.Surjective eval := by
    rintro ⟨g, hg⟩
    obtain ⟨w, hw, he⟩ := (P.wordLength_le_iff g).mp hg
    exact ⟨⟨Q.wordProd w, (Q.wordLength_wordProd_le w).trans hw⟩,
      Subtype.ext ((heval w).trans he)⟩
  let _ := finite_wordLength_le Q r
  exact ⟨Nat.card_le_card_of_surjective eval hs, growth_le_padded_word_count Q r⟩

end Group.Generators
