/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Infra-marginal rent from a quantity cut in a uniform-price market -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DemandReductionRent

open Finset

/-- **Utility at a requested quantity.** A buyer can request $k$ identical units for
$0≤k≤m$. Given the other submitted bids, winning $k$ units costs $k$ times a common
clearing price $p_k$. For instance, in a highest-rejected-bid auction with nonnegative bids and
unit-demand rivals, the price is the highest losing rival bid when this buyer bids high on $k$ units
and zero on its remaining units, provided some rival loses.
The buyer's marginal value at unit $j+1$ is $v_j$; utility subtracts the entire charge
from the sum of its first $k$ values. At zero units the price convention is immaterial.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.5.1, p. 275, describes a uniform price with
unit-demand bidders. This multi-unit buyer's quantity menu is defined here. -/
def utility (v p : ℕ → ℝ) (k : ℕ) := (∑ j ∈ range k, v j) - (k : ℝ) * p k

/-- **Sharp demand-reduction rent.** Suppose every marginal value through target quantity
$m$ is at least the price $p_m$ and prices do not decrease with quantity. Cutting demand
to $k≤m$ gains $k(p_m-p_k)$ on the units retained, less the sum of $v_j-p_m$ over dropped
units. Across all such buyers and all cuts the largest gain is exactly the maximum of
$k(p_m-p_k)$. The buyer with every $v_j=p_m$ gains exactly the cut's own saving $k(p_m-p_k)$ at each
cut $k$, and so attains the maximum at a cut that maximizes it. A given buyer and cut realize the
global maximum exactly when the cut maximizes this retained-unit saving and every dropped unit is
valued at $p_m$. In particular no buyer in the class can gain from reducing demand if and only if
$p_k=p_m$ for every positive $k≤m$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.5.1, p. 275, concerns a single clearing
price. The multi-unit demand-reduction envelope and its equality cases are proved here. -/
theorem maximum (m : ℕ) (p : ℕ → ℝ) (order : Monotone p) :
    let fits := fun v : ℕ → ℝ => ∀ j < m, p m ≤ v j
    let saving := fun k : ℕ => (k : ℝ) * (p m - p k)
    let M := univ.sup' univ_nonempty (fun k : Fin (m + 1) => saving k)
    IsGreatest {z : ℝ | ∃ v k, fits v ∧ k ≤ m ∧ utility v p k - utility v p m=z} M ∧
      (∀ v, fits v → ∀ k ≤ m, utility v p k - utility v p m =
        saving k - (∑ j ∈ Ico k m, (v j - p m)) ∧ (utility v p k - utility v p m=M ↔
          saving k=M ∧ ∀ j ∈ Ico k m, v j=p m)) ∧
      (M=0 ↔ ∀ k, 0 < k → k ≤ m → p k=p m) := by
  classical
  intro fits saving M
  have lower (k) (km : k ≤ m) : saving k ≤ M :=
    le_sup' (fun j : Fin (m + 1) => saving j) (mem_univ (⟨k, by omega⟩ : Fin (m + 1)))
  obtain ⟨best, _, hit⟩ :=
    exists_mem_eq_sup' (s := univ) univ_nonempty (fun j : Fin (m + 1) => saving j)
  change M=saving best.val at hit
  have eq (v : ℕ → ℝ) (k) (km : k ≤ m) : utility v p k - utility v p m =
      saving k-∑ j ∈ Ico k m, (v j - p m) := by
    dsimp [utility, saving]
    rw [sum_sub_distrib, sum_Ico_eq_sub v km, sum_const, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_sub km]
    ring
  have bound (v) (fit : fits v) (k) (km : k ≤ m) : utility v p k - utility v p m ≤ saving k := by
    rw [eq _ _ km]
    exact sub_le_self _ (sum_nonneg fun j hj => sub_nonneg.mpr (fit _ (mem_Ico.mp hj).2))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ => p m, best.val, fun _ _ => le_rfl, by omega, ?_⟩
    rw [eq _ _ (by omega), hit]; simp
  · rintro _ ⟨v, k, fit, km, rfl⟩; exact (bound v fit k km).trans (lower k km)
  · intro v fit k km; refine ⟨eq _ _ km, ?_⟩
    have sub (j) (hj : j ∈ Ico k m) : 0 ≤ v j - p m := sub_nonneg.mpr (fit j (mem_Ico.mp hj).2)
    have b := bound v fit k km; have l := lower k km; rw [eq v k km] at b ⊢
    constructor
    · intro win; have zero : (∑ j ∈ Ico k m, (v j - p m))=0 := by linarith
      exact ⟨by linarith, fun j hj => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg sub).1 zero j hj)⟩
    · rintro ⟨top, all⟩; rw [sum_eq_zero (fun i hi => sub_eq_zero.mpr (all _ hi)), sub_zero, top]
  · constructor
    · intro zero k pos km; have l := lower k km; rw [zero] at l; dsimp [saving] at l
      have ap : (0 : ℝ)<k := by exact_mod_cast pos
      by_contra ne; have gap := sub_pos.mpr (lt_of_le_of_ne (order km) ne)
      linarith [mul_pos ap gap]
    · intro all; rw [hit]; dsimp [saving]; by_cases e : best.val=0
      · simp [e]
      · rw [all best.val (Nat.pos_of_ne_zero e) (by omega), sub_self, mul_zero]

end MathlibExt.GameTheory.DemandReductionRent
