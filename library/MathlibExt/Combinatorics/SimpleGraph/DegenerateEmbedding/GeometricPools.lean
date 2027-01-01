/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GreedyChoice
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint position pools with summable charges

For layer `i` and each colour, reserve `B * 2 ^ T * 2 ^ i` positions. The total
number of positions grows like the last layer's size, and the total charge of
all vertices is bounded by `4 / B`, independently of the number of layers.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

variable {V : Type*} {d T B : ℕ}

private abbrev Slots (d T B : ℕ) :=
  Σ i : Fin (T + 1), Fin (d + 1) × Fin (B * 2 ^ T * 2 ^ i.val)

/-- Sum the geometric series by `Fin.sum_univ_eq_sum_range` and `Nat.geomSum_eq`. -/
private lemma geom_le (T : ℕ) : (∑ i : Fin (T + 1), 2 ^ i.val) ≤ 2 * 2 ^ T := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i), Nat.geomSum_eq (by decide),
    pow_succ, Nat.div_one]
  omega

private lemma slot_size (d T B : ℕ) :
    B ≤ Fintype.card (Slots d T B) ∧
      Fintype.card (Slots d T B) ≤ 2 * (d + 1) * B * 4 ^ T := by
  simp only [Slots, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  constructor
  · refine le_trans ?_ (single_le_sum (s := univ)
      (f := fun i : Fin (T + 1) => (d + 1) * (B * 2 ^ T * 2 ^ i.val))
      (fun _ _ => Nat.zero_le _) (mem_univ 0))
    simp only [Fin.val_zero, pow_zero, mul_one]
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_left _ (by omega))
  · rw [← mul_sum, ← mul_sum, show 4 ^ T = (2 : ℕ) ^ T * 2 ^ T from mul_pow 2 2 T]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (geom_le T))).trans
    exact le_of_eq (by ring)

private def slotsFor (B : ℕ) (i : Fin (T + 1)) (c : Fin (d + 1)) :
    Fin (B * 2 ^ T * 2 ^ i.val) ↪ Fin (Fintype.card (Slots d T B)) :=
  (⟨fun k => ⟨i, c, k⟩, by intro x y h; simpa using h⟩ :
    Fin (B * 2 ^ T * 2 ^ i.val) ↪ Slots d T B).trans (Fintype.equivFin _).toEmbedding

variable [Fintype V] {l : V → Fin (T + 1)}

private lemma sum_charge {X : Type*} (hB : 0 < B)
    (size : ∀ i, (univ.filter fun v => l v = i).card ≤ 4 ^ i.val)
    {pool : V → Finset X} (hp : ∀ v, (pool v).card = B * 2 ^ T * 2 ^ (l v).val) :
    ∑ v, charge pool v ≤ 4 / (B : ℝ) := by
  have hb : (0 : ℝ) < B := by positivity
  rw [← sum_fiberwise univ l]
  calc
    _ ≤ ∑ i : Fin (T + 1), 2 / ((B : ℝ) * 2 ^ T) * 2 ^ i.val := by
      refine sum_le_sum fun i _ => ?_
      let A := univ.filter fun v => l v = i
      calc
        _ = ∑ _v ∈ A, 2 / ((B : ℝ) * 2 ^ T * 2 ^ i.val) := by
          refine sum_congr rfl fun v hv => ?_
          rw [charge, hp, (mem_filter.mp hv).2]
          push_cast
          rfl
        _ ≤ (4 : ℝ) ^ i.val * (2 / ((B : ℝ) * 2 ^ T * 2 ^ i.val)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast size i) (by positivity)
        _ = _ := by
          rw [show (4 : ℝ) ^ i.val = 2 ^ i.val * 2 ^ i.val by
            rw [← mul_pow]; norm_num]
          field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      have hg : (∑ i : Fin (T + 1), (2 : ℝ) ^ i.val) ≤ 2 * 2 ^ T := by
        exact_mod_cast geom_le T
      apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 / ((B : ℝ) * 2 ^ T))).trans
      exact le_of_eq (by field_simp; ring)

/-- For layers `0,…,T` with at most `4 ^ i` vertices in layer `i`, a labelling by
`d + 1` colours and a positive integer `B`, choose nonempty pools of positions
among `N` slots. Distinct layer-colour pairs have disjoint pools, the total charge
is at most `4 / B`, and `B ≤ N ≤ 2 * (d + 1) * B * 4 ^ T`. -/
theorem pools (hB : 0 < B) (size : ∀ i, (univ.filter fun v => l v = i).card ≤ 4 ^ i.val)
    (a : V → Fin (d + 1)) :
    ∃ N, B ≤ N ∧ N ≤ 2 * (d + 1) * B * 4 ^ T ∧ ∃ pool : V → Finset (Fin N),
      (∀ v, (pool v).Nonempty) ∧
      (∀ v u, toLex (l v, a v) ≠ toLex (l u, a u) → Disjoint (pool v) (pool u)) ∧
      (∑ v, charge pool v) ≤ 4 / (B : ℝ) := by
  let pool := fun v => univ.map (slotsFor B (l v) (a v))
  have hp (v) : (pool v).card = B * 2 ^ T * 2 ^ (l v).val := by simp [pool]
  refine ⟨_, (slot_size d T B).1, (slot_size d T B).2, pool,
    fun v => card_pos.mp (by rw [hp]; positivity), ?_, sum_charge hB size hp⟩
  intro v u h
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i, _, hi⟩ := mem_map.mp hx
  obtain ⟨j, _, hj⟩ := mem_map.mp hy
  have e : (⟨l v, a v, i⟩ : Slots d T B) = ⟨l u, a u, j⟩ :=
    (Fintype.equivFin _).injective (hi.trans hj.symm)
  exact h (congrArg (fun p : Slots d T B => toLex (p.1, p.2.1)) e)

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
