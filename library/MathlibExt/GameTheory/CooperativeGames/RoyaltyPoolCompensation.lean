/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Can a partial pool of complementary licensors pay all its members? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RoyaltyPoolCompensation
open Finset

/-- **Surplus available after a royalty pool makes its members whole.** Every final sale
requires each essential license. In the affine market with intercept $A>0$, unit demand
slope and zero costs, the symmetric active royalty with $m$ independent setters is
$A/(m+1)$ and sales volume is the same. Take that active pricing rule as given. Let $k$
merging owners replace their charges by one charge, with $a-1$ other owners. The new
pool earns one post-merger royalty profit; each member gives up one pre-merger profit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.7, p. 209, compares shares of
trade surplus. The essential-license settlement and compensation bill are defined here. -/
def surplus (A k a : ℝ) := (A / (a + 1)) ^ 2 - k * (A / (k + a)) ^ 2

/-- **A royalty pool breaks even at the square of one plus the outsider count.** Let the
pool contain $k≥2$ named owners and leave $n$ outsiders, with positive market intercept
$A$. Per-setter royalty income increases, but unrestricted transfers can make each
member weakly whole exactly when $(n+1)^2≤k$. Strict gains for all are possible exactly
at strict inequality. The aggregate gain factors as $(k-1)(k-(n+1)^2)$ times a strictly
positive scale. At equality every individually rational division is forced to reimburse
each member exactly its old profit. These comparisons concern a re-priced active market,
not a coalition restarting sales from a prohibitive fixed royalty stack.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.7, p. 209, describes dividing
trade gains. The compensation threshold for an essential-license pool is derived here. -/
theorem transfer (k n : ℕ) (many : 2 ≤ k) (A : ℝ) (demand : 0 < A) :
    let a := (n : ℝ) + 1; let old := (A / ((k : ℝ) + a)) ^ 2; let pool := (A / (a + 1)) ^ 2
    let fits := fun x : Fin k → ℝ => ∑ i, x i=pool
    old < pool ∧ surplus A k a=A ^ 2 * ((k : ℝ) - 1) * (k - a ^ 2)/
        (((k : ℝ) + a) ^ 2 * (a + 1) ^ 2) ∧
      ((∃ x, fits x ∧ ∀ i, old ≤ x i) ↔ (n + 1) ^ 2 ≤ k) ∧
      ((∃ x, fits x ∧ ∀ i, old < x i) ↔ (n + 1) ^ 2 < k) ∧
      (k=(n + 1) ^ 2 → ∀ x, fits x → (∀ i, old ≤ x i) → ∀ i, x i=old) := by
  classical
  intro a old pool fits
  have kn : 1 < k := by omega
  have kp : (1 : ℝ) < k := by exact_mod_cast kn
  have ap : 0 < a := by dsimp [a]; positivity
  have d1 : 0 < (k : ℝ) + a := by linarith
  have d2 : 0 < a + 1 := by linarith
  have win : old < pool := (sq_lt_sq₀ (div_pos demand d1).le (div_pos demand d2).le).2
    ((div_lt_div_iff_of_pos_left demand d1 d2).2 (by linarith only [kp]))
  have fac : surplus A k a=
      A ^ 2 * ((k : ℝ) - 1) * (k - a ^ 2) / (((k : ℝ) + a) ^ 2 * (a + 1) ^ 2) := by
    dsimp [surplus]; field_simp; ring
  let scale := A ^ 2 * ((k : ℝ) - 1) / (((k : ℝ) + a) ^ 2 * (a + 1) ^ 2)
  have sp : 0 < scale := div_pos (mul_pos (sq_pos_of_pos demand) (sub_pos.mpr kp))
    (mul_pos (sq_pos_of_pos d1) (sq_pos_of_pos d2))
  have difference : pool - (k : ℝ) * old=scale * (k - a ^ 2) := by
    change surplus A k a=_; rw [fac]; dsimp [scale]; ring
  have weak : (k : ℝ) * old ≤ pool ↔ (n + 1) ^ 2 ≤ k := by
    rw [← sub_nonneg, difference, mul_nonneg_iff_of_pos_left sp, sub_nonneg]
    dsimp [a]; exact_mod_cast Iff.rfl
  have strict : (k : ℝ) * old < pool ↔ (n + 1) ^ 2 < k := by
    rw [← sub_pos, difference, mul_pos_iff_of_pos_left sp, sub_pos]
    dsimp [a]; exact_mod_cast Iff.rfl
  have pos : 0 < (k : ℝ) := by linarith only [kp]
  let equal := fun _ : Fin k => pool / (k : ℝ)
  have budget : fits equal := by dsimp [fits, equal]; simp; field_simp
  have sumOld : (∑ _ : Fin k, old)=(k : ℝ) * old := by simp
  have nonempty : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨win, fac,⟨?_, ?_⟩,⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, bill, ir⟩; apply weak.1; rw [← sumOld,← bill]
    exact sum_le_sum (fun i _ => ir i)
  · intro h; exact ⟨equal, budget, fun _ => (le_div_iff₀ pos).2 (by linarith only [weak.2 h])⟩
  · rintro ⟨x, bill, ir⟩; apply strict.1; rw [← sumOld,← bill]
    exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ir i)
  · intro h; exact ⟨equal, budget, fun _ => (lt_div_iff₀ pos).2 (by linarith only [strict.2 h])⟩
  · intro eq x bill ir i
    have same := le_antisymm (weak.2 eq.ge) (le_of_not_gt (fun h => eq.symm.not_lt (strict.1 h)))
    have sumEq : (∑ _ : Fin k, old)=∑ j, x j := by rw [sumOld, bill, same]
    exact ((sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => ir j)).1 sumEq i (mem_univ i)).symm

end MathlibExt.GameTheory.RoyaltyPoolCompensation
