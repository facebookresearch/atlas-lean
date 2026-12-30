/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.CaroWei
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Independent sets from collision counts

The reciprocal-degree bound and Cauchy–Schwarz convert the number of colliding pairs to an
independent set of pairwise distinct values.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Every finite graph on `n` vertices with `e` edges has an independent set of size at least
`n² / (2 e + n)` (zero in the empty graph). -/
public theorem independent_of_edge_count {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      (Fintype.card V : ℝ) ^ 2 / (2 * G.edgeFinset.card + Fintype.card V) ≤ S.card := by
  obtain ⟨S, hS, hs⟩ := G.exists_isIndepSet_caroWei
  refine ⟨S, hS, le_trans ?_ hs⟩
  have hsum : (∑ v, ((G.degree v : ℝ) + 1)) = 2 * G.edgeFinset.card + Fintype.card V := by
    rw [sum_add_distrib, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    simp
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow, hsum] using
    sq_sum_div_le_sum_sq_div (univ : Finset V) (fun _ => (1 : ℝ))
      (g := fun v => (G.degree v : ℝ) + 1)
      (fun v _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg (G.degree v)) zero_lt_one)

/-- If each member of a finite set has at most `b` conflicts in that set and conflict is
symmetric, a pairwise conflict-free subset has size at least `F.card / (b + 1)`, expressed
without division. Self-conflicts are allowed and ignored in the conclusion. -/
public theorem select_few_conflicts {V : Type*} (F : Finset V) (r : V → V → Prop) [DecidableRel r]
    (hs : ∀ ⦃u v⦄, r u v → r v u) (b : ℕ) (hb : ∀ v ∈ F, (F.filter (r v)).card ≤ b) :
    ∃ M ⊆ F, F.card ≤ M.card * (b + 1) ∧ (M : Set V).Pairwise (fun u v => ¬r u v) := by
  classical
  let H : SimpleGraph ↥F := {
    Adj := fun u v => u ≠ v ∧ r u.val v.val
    symm := ⟨fun _ _ h => ⟨h.1.symm, hs h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hdeg (v : F) : H.degree v ≤ b := by
    rw [← H.card_neighborFinset_eq_degree]
    apply le_trans _ (hb v v.property)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro u hu
    exact mem_filter.mpr ⟨u.property, ((H.mem_neighborFinset v u).mp hu).2⟩
  obtain ⟨I, hi, hc⟩ := H.exists_isIndepSet_caroWei
  refine ⟨I.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact i.property
  · have hsum : (F.card : ℝ) / (b + 1 : ℝ) ≤ I.card := by
      apply le_trans _ hc
      calc
        _ = ∑ _v : F, (1 : ℝ) / (b + 1) := by simp [div_eq_mul_inv]
        _ ≤ _ := sum_le_sum fun v _ => one_div_le_one_div_of_le
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
          (by exact_mod_cast Nat.add_le_add_right (hdeg v) 1)
    rw [card_image_of_injective _ Subtype.val_injective]
    have hpos : (0 : ℝ) < b + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    exact_mod_cast (div_le_iff₀ hpos).mp hsum
  · intro u hu v hv hne huv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have haz : a ≠ z := fun h => hne (congrArg Subtype.val h)
    exact hi ha hz haz ⟨haz, huv⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
