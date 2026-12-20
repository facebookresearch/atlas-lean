/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace InformationTheory

/-- **Distinguishability of zero-error block codes.** Fix a channel $W$ with discrete input and
output alphabets, a nonempty message set and a deterministic encoder assigning an $n$-letter
input word to each message. In $n$ independent uses of $W$, a decoder can recover every message
on every output word of positive conditional probability precisely when each distinct message
pair has a coordinate where the two input symbols have disjoint output supports. Thus the
zero-error codebooks without feedback depend only on which input pairs share a possible output,
not on the transition probabilities themselves.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §23.3.1, Remark 23.2(1), p. 451, defines the one-use confusability graph and
states that it determines zero-error capacity without feedback. This formalization proves the
coordinatewise disjoint-support criterion for a decoder at each fixed blocklength.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem zero_error_confusability {X Y M : Type*} [Nonempty M] (W : X → PMF Y)
    {n : ℕ} (c : M → Fin n → X) :
    (∃ d : (Fin n → Y) → M, ∀ m y, (∏ i, W (c m i) (y i)) ≠ 0 → d y = m) ↔
      ∀ m m', m ≠ m' → ∃ i, Disjoint (W (c m i)).support (W (c m' i)).support := by
  classical
  have poss (m : M) (y : Fin n → Y) : (∏ i, W (c m i) (y i)) ≠ 0 ↔
      ∀ i, y i ∈ (W (c m i)).support := by simp [PMF.mem_support_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨d, hd⟩ m m' hne
    by_contra! h
    have both (i) := Set.not_disjoint_iff.mp (h i)
    choose y hy hy' using both
    exact hne ((hd m y ((poss m y).mpr hy)).symm.trans (hd m' y ((poss m' y).mpr hy')))
  · intro sep
    let d := fun y : Fin n → Y => if h : ∃ m, (∏ i, W (c m i) (y i)) ≠ 0
      then h.choose else Classical.arbitrary M
    refine ⟨d, ?_⟩
    intro m y hy
    have h : ∃ j, (∏ i, W (c j i) (y i)) ≠ 0 := ⟨m, hy⟩
    dsimp only [d]; rw [dite_eq_left h]; by_contra hne
    obtain ⟨i, hi⟩ := sep h.choose m hne
    exact Set.disjoint_left.mp hi ((poss _ _).mp h.choose_spec i) ((poss _ _).mp hy i)

end InformationTheory
