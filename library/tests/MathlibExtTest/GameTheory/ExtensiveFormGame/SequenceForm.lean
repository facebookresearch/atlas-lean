/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.SequenceForm

/-!
**Sharing a predecessor is not sharing a budget.** Two information sets follow the same empty
sequence. Each distributes mass $1$ among its own actions, even when chance never visits it.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, (5.5)–(5.7), p. 138, for the constraints per information set;
the chance-tree checks are proved here. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.SequenceForm

open MathlibExt.GameTheory ExtensiveFormGame Finset

private abbrev Act := fun (_ : Unit) (_ : Bool) => Bool

private noncomputable def fork : ExtensiveFormGame Unit (fun _ => Bool) Act :=
  .chance (PMF.pure (0 : Fin 2)) fun k => .decision () (decide (k = 1)) fun a =>
    .terminal fun _ => if a then 4 else 1

private theorem at_empty (h : Bool) : OccursAfter () h fork [] := by
  cases h
  · exact .chance (0 : Fin 2) .here
  · exact .chance (1 : Fin 2) .here

private theorem fork_perfectRecall : fork.PerfectRecall () := by
  have len (l : fork.Leaf) : (fork.trace () l).length = 1 := by
    obtain ⟨k, a, u⟩ := l
    simp [fork, trace]
  intro l l' p q p' q' h a a' e e'
  have hl := len l
  have hl' := len l'
  rw [e] at hl
  rw [e'] at hl'
  simp only [List.length_append, List.length_cons] at hl hl'
  rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0),
    List.eq_nil_of_length_eq_zero (by omega : p'.length = 0)]

-- The unused chance branch still contributes its two distinct legal sequences.
example : (fork.sequenceSet ()).card = 5 := by
  classical
  rw [card_sequenceSet_eq _ _ fork_perfectRecall]
  have allH (h : Bool) : ∃ p, OccursAfter () h fork p := ⟨[], at_empty h⟩
  simp [allH, Act]

example (x : fork.sequenceSet () → ℝ) (hx : fork.IsSequenceFlow () x) (h : Bool) :
    fork.sequenceWeight () x [⟨h,true⟩] + fork.sequenceWeight () x [⟨h,false⟩] = 1 := by
  simpa only [Fintype.sum_bool, List.nil_append] using (hx.2.2 h [] (at_empty h)).trans hx.1

-- Distinct behavior off the path of chance changes the realization vector there, but that
-- change cannot create objective weight for either terminal payoff on the impossible branch.
example (σ : ∀ i, BehaviorStrategy Act i) (a : Bool) (s : fork.sequenceSet ())
    (hs : s.val = [⟨true,a⟩]) : fork.sequenceCoefficient () σ s = 0 := by
  classical
  simp only [sequenceCoefficient, sum_filter]
  refine sum_eq_zero fun l _ => ?_
  split_ifs with eq
  · obtain ⟨k,b,u⟩ := l
    rw [hs] at eq
    fin_cases k
    · simp [fork, trace] at eq
    · simp [fork, otherReach, PMF.pure_apply]
  · rfl

-- Zero *own* mass has a different effect from zero chance probability: it forces every
-- extension at that information set to be zero in any feasible vector.
example (t : ExtensiveFormGame Unit (fun _ => Bool) Act) (x : t.sequenceSet () → ℝ)
    (hx : t.IsSequenceFlow () x) {p h} (ho : OccursAfter () h t p)
    (hz : t.sequenceWeight () x p = 0) (a : Bool) :
    t.sequenceWeight () x (p ++ [⟨h, a⟩]) = 0 := by
  classical
  have nn (s : List (OwnMove Act ())) : 0 ≤ t.sequenceWeight () x s := by
    unfold sequenceWeight
    split <;> first | exact hx.2.1 _ | exact le_rfl
  exact (sum_eq_zero_iff_of_nonneg fun b _ => nn (p ++ [⟨h, b⟩])).mp
    ((hx.2.2 h p ho).trans hz) a (mem_univ a)

end MathlibExtTest.GameTheory.ExtensiveFormGame.SequenceForm
