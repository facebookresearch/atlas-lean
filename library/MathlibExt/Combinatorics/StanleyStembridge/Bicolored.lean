/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-!
# Matching probabilities for bicolored graphs

A maximum matching in a complete bipartite graph is encoded by an injection of the smaller
vertex class into the larger one. The number of hits in a fixed edge set gives a probability
distribution, which is deterministic on a union of complete rows.

## References

* [M. Guay-Paquet, *A modular relation for the chromatic symmetric functions of (3+1)-free
  posets* (Proposition 4.1)][guayPaquet2013modular].
-/

namespace StanleyStembridge.Bicolored

variable {m n : ℕ}

/-- Number of edges of the matching `M` that belong to the bicolored graph `G`. -/
@[expose] public def hits (G : Finset (Fin m × Fin n)) (M : Fin m ↪ Fin n) : ℕ :=
  (Finset.univ.filter fun v => (v, M v) ∈ G).card

/-- Fraction of injections from `Fin m` to `Fin n` that meet `G` in exactly `k` edges.
When `m ≤ n` the matching is uniform among the maximum matchings of the complete bipartite graph. -/
@[expose] public noncomputable def matchingProbability (G : Finset (Fin m × Fin n)) (k : ℕ) : ℚ :=
  ((Finset.univ.filter fun M : Fin m ↪ Fin n => hits G M = k).card : ℚ) /
    Fintype.card (Fin m ↪ Fin n)

private theorem embedding_card_pos (h : m ≤ n) : (0 : ℚ) < Fintype.card (Fin m ↪ Fin n) := by
  exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro (Fin.castLEEmb h))

/-- The chance of any specified intersection size is nonnegative. -/
public theorem matchingProbability_nonneg (G : Finset (Fin m × Fin n)) (k : ℕ) :
    0 ≤ matchingProbability G k := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When the first class is no larger than the second, the matching probabilities sum to one. -/
public theorem sum_matchingProbability (h : m ≤ n) (G : Finset (Fin m × Fin n)) :
    ∑ k ∈ Finset.range (m + 1), matchingProbability G k = 1 := by
  have hh (M : Fin m ↪ Fin n) : hits G M ∈ Finset.range (m + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    simpa only [hits, Finset.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun v => (v, M v) ∈ G)
  have hf := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m ↪ Fin n))
    (Finset.range (m + 1)) (hits G)
  simp [hh] at hf
  simp only [matchingProbability, ← Finset.sum_div, ← Nat.cast_sum, hf,
    div_self (embedding_card_pos h).ne']

/-- For a union of complete rows indexed by `S`, every maximum matching hits exactly `S.card`
edges, provided the row class is no larger than the column class. -/
public theorem matchingProbability_rows (h : m ≤ n) (S : Finset (Fin m)) (k : ℕ) :
    matchingProbability (S ×ˢ (Finset.univ : Finset (Fin n))) k = if S.card = k then 1 else 0 := by
  have hh (M : Fin m ↪ Fin n) : hits (S ×ˢ Finset.univ) M = S.card := by
    unfold hits
    congr 1
    ext v
    simp
  by_cases hk : S.card = k <;> simp [matchingProbability, hh, hk, (embedding_card_pos h).ne']

private theorem hits_erase_of_missed (G : Finset (Fin m × Fin n)) (M : Fin m ↪ Fin n)
    (e : Fin m × Fin n) (he : M e.1 ≠ e.2) : hits (G.erase e) M = hits G M := by
  unfold hits
  congr 1
  ext i
  have hne : (i, M i) ≠ e := fun h => he (by rw [← h])
  simp [hne]

/-- The matching probability obeys the four-term deletion relation for any two distinct edges
sharing either endpoint, for every specified number of hits. -/
public theorem matchingProbability_modular (G : Finset (Fin m × Fin n))
    {a b : Fin m × Fin n} (hab : a ≠ b) (hshare : a.1 = b.1 ∨ a.2 = b.2) (k : ℕ) :
    matchingProbability G k + matchingProbability ((G.erase a).erase b) k =
      matchingProbability (G.erase a) k + matchingProbability (G.erase b) k := by
  unfold matchingProbability
  rw [← add_div, ← add_div]
  congr 1
  norm_cast
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro M _
  by_cases ha : M a.1 = a.2
  · have hb : M b.1 ≠ b.2 := by
      intro hb
      apply hab
      rcases hshare with h | h
      · exact Prod.ext h (ha ▸ hb ▸ congrArg M h)
      · exact Prod.ext (M.injective (ha.trans (h.trans hb.symm))) h
    rw [hits_erase_of_missed _ _ _ hb, hits_erase_of_missed _ _ _ hb, add_comm]
  · rw [Finset.erase_right_comm, hits_erase_of_missed _ _ _ ha, hits_erase_of_missed _ _ _ ha]

/-- An additive invariant of labeled bicolored graphs is modular if deleting one, the other,
or both of any two distinct incident edges gives the four-term relation. -/
@[expose] public def IsModular {α β A : Type*} [DecidableEq α] [DecidableEq β] [Add A]
    (F : Finset (α × β) → A) : Prop :=
  ∀ G, ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a.1 = b.1 ∨ a.2 = b.2) →
    F G + F ((G.erase a).erase b) = F (G.erase a) + F (G.erase b)

/-- Two modular invariants in a right-cancellative additive type agree on every bicolored graph
if they agree on matchings, where both endpoint projections are injective. -/
public theorem eq_of_agree_on_matchings {α β A : Type*} [DecidableEq α] [DecidableEq β]
    [Add A] [IsRightCancelAdd A] {F H : Finset (α × β) → A} (hF : IsModular F) (hH : IsModular H)
    (hM : ∀ G : Finset (α × β), Set.InjOn Prod.fst (G : Set (α × β)) →
      Set.InjOn Prod.snd (G : Set (α × β)) → F G = H G) : F = H := by
  funext G
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases he : ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)
    · obtain ⟨a, ha, b, hb, hn, hs⟩ := he
      have ha' := Finset.erase_ssubset ha
      have hb' := Finset.erase_ssubset hb
      have hab' := Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset b _) ha'
      apply add_right_cancel (b := H ((G.erase a).erase b))
      rw [hH G a ha b hb hn hs, ← ih _ hab', hF G a ha b hb hn hs, ih _ ha', ih _ hb']
    · apply hM G
      · intro a ha b hb h
        exact Classical.byContradiction fun hn => he ⟨a, ha, b, hb, hn, Or.inl h⟩
      · intro a ha b hb h
        exact Classical.byContradiction fun hn => he ⟨a, ha, b, hb, hn, Or.inr h⟩

end StanleyStembridge.Bicolored
