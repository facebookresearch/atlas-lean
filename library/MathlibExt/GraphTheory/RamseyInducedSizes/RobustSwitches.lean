/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SwitchSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Separation after cumulative switching errors

A lower bound on consecutive gaps need not survive every perturbation separately. Subtracting
the cumulative absolute error gives a lower comparison sequence whose upward jumps are bounded.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Suppose a sequence satisfies `p(i + 1) - p(i) ≥ u - err(i)` through `t ≥ 100`, with `u > 0`
and nonnegative errors totalling at most `t u/100`. If at least one tenth of the indices are
good, at least `t/20` good indices can be kept with successive gaps at least `u/100`. -/
public theorem robust_good_switches (p err : ℕ → ℝ) (t : ℕ) (G : Finset ℕ) {u : ℝ} (hu : 0 < u)
    (ht : 100 ≤ t) (hG : G ⊆ range (t + 1)) (hgood : t + 1 ≤ 10 * G.card)
    (he : ∀ i < t, 0 ≤ err i) (hstep : ∀ i < t, u - err i ≤ p (i + 1) - p i)
    (hcost : ∑ i ∈ range t, err i ≤ t * u / 100) :
    ∃ J ⊆ G, t ≤ 20 * J.card ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → p i + u / 100 ≤ p j := by
  let f (i : ℕ) := i * u - ∑ k ∈ range i, err k
  have h0 : f 0 = 0 := by simp [f]
  have hδ (i : ℕ) : f (i + 1) - f i = u - err i := by
    dsimp only [f]
    rw [sum_range_succ]
    push_cast
    ring
  have ht' : (100 : ℝ) ≤ t := by exact_mod_cast ht
  have hspan : f 0 + u/100 ≤ f t := by
    rw [h0]; dsimp only [f]; nlinarith only [hcost,hu,mul_le_mul_of_nonneg_right ht' hu.le]
  obtain ⟨H,hH,_,_,hsep,hm⟩ := separated_switches f t hu.le (by positivity : 0 < u/100) hspan
  have hc : (∑ i ∈ range t, (if u < f (i + 1) - f i then f (i + 1) - f i else 0)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hδ i, ite_eq_right (by linarith only [he i (mem_range.mp hi)] : ¬u < u - err i)]
  rw [h0,sub_zero,hc,add_zero] at hm
  have hcount : 99*t ≤ 101*H.card := by
    have hz : (99 * (t : ℝ)) * u ≤ (101 * (H.card : ℝ)) * u := by
      dsimp only [f] at hm
      linarith only [hm,hcost]
    exact_mod_cast le_of_mul_le_mul_right hz hu
  let J := G ∩ H
  have hmax : (G ∪ H).card ≤ t + 1 := (card_le_card (union_subset hG hH)).trans (by simp)
  have hcnt := card_union_add_card_inter G H
  have hJ : t ≤ 20 * J.card := by dsimp only [J]; omega
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ t) : p i - f i ≤ p j - f j := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      apply (ih (by omega)).trans
      linarith only [hδ j, hstep j (by omega)]
  refine ⟨J, inter_subset_left, hJ, ?_⟩
  intro i hi j hj hij
  have hiH := (mem_inter.mp hi).2
  have hjH := (mem_inter.mp hj).2
  have htj := mem_range.mp (hH hjH)
  linarith only [hsep i hiH j hjH hij, hmono i j hij.le (by omega)]

end MathlibExt.GraphTheory.RamseyInducedSizes
