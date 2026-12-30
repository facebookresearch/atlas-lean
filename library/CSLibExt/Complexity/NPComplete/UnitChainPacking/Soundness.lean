/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Alignment

/-!
# Recovering completed sets from a bounded slot schedule

Apply saturation to the actual job population. The interface between flat job
labels and chain positions is equality of sums for every function of weight and slot.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] {a : α → ℕ} {x : α → ℕ → ℕ}
  {g : ℕ → ℕ} {w u : β → ℕ} {P B M W U L T m : ℕ}

/-- At full cardinality and capacity, a sum of completion times at most the
full cost fixes the sum of any natural-valued function of the slot. -/
theorem Fits.full_sum (h : Fits m u) (hn : Fintype.card β = m * T)
    (hc : ∑ j, (u j + 1) ≤ fullCost m T) (f : ℕ → ℕ) :
    ∑ j, f (u j) = m * ∑ t ∈ range T, f t := by
  obtain ⟨he, ht, _⟩ := h.saturated hn hc
  rw [mul_sum]
  calc
    _ = ∑ j, if u j < T then f (u j) else 0 := sum_congr rfl fun j _ => by simp [ht j]
    _ = _ := by
      rw [← count_slots]
      exact sum_congr rfl fun t h₁ => by rw [he t (mem_range.mp h₁)]

/-- With the stated guard and item weights, a weighted cost below or equal to the
threshold implies an unweighted cost at most `U`, without assuming full occupancy. -/
theorem unweighted_bound
    (hc : tally P B (baseline P U L) a g x (fun w t => w * (t + 1)) ≤ threshold P U L) :
    tally P B (baseline P U L) a g x (fun _ t => t + 1) ≤ U := by
  by_contra! h
  have he := lt_of_lt_of_le (baseline_dominates P U L)
    (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h))
  refine (not_lt_of_ge hc) (he.trans_le ?_)
  unfold tally
  rw [mul_add, mul_sum, mul_sum]
  apply Nat.add_le_add
  · exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (guardWeight_lower _ _ _ _)
  · apply sum_le_sum
    intro j _
    rw [mul_sum]
    exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (itemWeight_lower _ _ _ _)

/-- A guard with the full two-place slot distribution uses no slot beyond the horizon. -/
theorem guard_early
    (hf : ∀ f : ℕ → ℕ, tally P B W a g x (fun _ => f) =
      2 * ∑ t ∈ range (horizon P B), f t) :
    ∀ k < guardSize P B, g k < horizon P B := by
  intro k hk
  have he := hf (fun t => if g k = t then 1 else 0)
  simp only [sum_ite_eq _ _ (fun _ => 1), mem_range] at he
  have hl := single_le_sum (s := range (guardSize P B))
    (f := fun i => if g k = g i then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  simp only [↓reduceIte] at hl
  unfold tally at he
  by_contra hn
  simp only [hn, ↓reduceIte, mul_zero, Nat.add_eq_zero_iff] at he
  have := he.1
  omega

/-- A bounded schedule yields exact completed item prefixes at each interior cut.
There are two places per slot and exactly twice the horizon many jobs. The positive
bin length `B ≥ 3` and all item lengths are multiples of `M > 2*P`, each item is
longer than `P`, and guard and items respect their order. The sum identity identifies
the job weights and slots with those of these chains, using the given full cost and
total minimal span. -/
theorem completed_prefixes (hb : 3 ≤ B) (hm : 2 * P < M) (hd : M ∣ B)
    (hl : ∀ j, P < a j) (ha : ∀ j, M ∣ a j)
    (hg : Steps (guardSize P B) g) (hx : ∀ j, Steps (a j) (x j))
    (hU : U = fullCost 2 (horizon P B)) (hL : L = ∑ j, (a j - 1))
    (hn : Fintype.card β = 2 * horizon P B) (hu : Fits 2 u)
    (he : ∀ f : ℕ → ℕ → ℕ, (∑ j, f (w j) (u j)) = tally P B (baseline P U L) a g x f)
    (hc : ∑ j, w j * (u j + 1) ≤ threshold P U L) :
    (∀ k < guardSize P B, g k < horizon P B) ∧
      ∀ i < P, (∑ j ∈ finished a (fun j => x j 0) (g (mark B i + 1)), a j) = (i + 1) * B := by
  subst U L
  rw [he (fun w t => w * (t + 1))] at hc
  have hbnd : ∑ j, (u j + 1) ≤ fullCost 2 (horizon P B) := by
    rw [he (fun _ t => t + 1)]
    exact unweighted_bound hc
  have hf := fun f : ℕ → ℕ => (he (fun _ => f)).symm.trans (hu.full_sum hn hbnd f)
  have hp : 0 < fullCost 2 (horizon P B) := by
    unfold fullCost
    apply Nat.mul_pos (by decide)
    exact sum_pos (fun _ _ => Nat.succ_pos _) ⟨0, mem_range.mpr (by
      unfold horizon guardSize
      omega)⟩
  have ht := guard_early hf
  have hc' := (cost_iff hg hx (fun j => Nat.lt_of_le_of_lt (Nat.zero_le _) (hl j))
    hp _ (hf (fun t => t + 1))).mp hc
  obtain ⟨hcont, hr⟩ := force_contiguous (hg.pauses hb ht) hx
    (fun j => Nat.lt_of_le_of_lt (Nat.zero_le _) (hl j)) hc'
  exact ⟨ht, aligned hb hm hd hl ha hg ht (prefix_work hcont hf) hr⟩

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
