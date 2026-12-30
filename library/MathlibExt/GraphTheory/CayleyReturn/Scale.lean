/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.PowerGrowth
import MathlibExt.GraphTheory.CayleyReturn.Scaling
import MathlibExt.GraphTheory.CayleyReturn.ShortCosets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform one-scale alternative for Cayley graphs

There are natural numbers `p > 0` and `n₀`, independent of the group and generators, for which
the following holds. For `n ≥ n₀` put `t = 2^(n*p)`. If a finite inverse-closed generating set
`S` contains the identity and `|S ^ (t^12)| ≤ t^30`, there is a constant `K` with
`|S ^ r| ≤ K * (r + 1)^2` at every natural radius `r`.
-/

public section

open Finset Filter
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

private lemma at_scale {d p h q t m : ℕ} (D : Dimensions d p h)
    (M : Margins d p h q t (31 * m)) (ht : t = 2 ^ m) (hm : 0 < m)
    (hs : Steps S) (hgen : spanSteps S = ⊤) (hcard : #(S ^ (t ^ 12)) ≤ t ^ 30) :
    Quadratic S := by
  have hq := M.base
  have hqt := M.le D
  have ht2 : 2 ≤ t := by omega
  have ht1 : 1 < t := by omega
  have hsupp : S ^ t * S ^ (t + h*t^2) ⊆ S ^ (t^3) := by
    rw [← pow_add]
    apply pow_subset_pow_right hs.one
    have ha : h+2 ≤ t := M.depth.trans hqt
    nlinarith [Nat.mul_le_mul_right (t^2) ha]
  have hmid : S ^ t * S ^ (h*t^2) ⊆ S ^ (t + h*t^2) := by rw [pow_add]
  have hbd : (((2:ℝ)^80)^d)^2 ≤ d.factorial := by exact_mod_cast D.factorial
  have hL : 0 ≤ allowance q h 0 := by unfold allowance; positivity
  obtain ⟨code,hcode⟩ := translation_code (hs.pow _) hm hsupp (hs.pow t) hmid hL
    (by positivity) hbd (by positivity) (M.minor D ht)
  let B := matchesOf (S ^ t) code
  have hb : Steps B := (hs.pow t).matchesOf code
  have hmv : ∀ g ∈ B, Moves (S ^ (t^3)) m (S ^ (h*t^2)) (allowance q h 0)
      (1 / (2*(q:ℝ))) g := by
    intro g hg f hf h1 x
    obtain ⟨a,ha,b,hb,he,rfl⟩ := mem_matchesOf.mp hg
    exact (hcode a ha b hb he f hf h1 x).trans M.error
  have hbound : (S ^ (t^3)) ^ (2^m) * (S ^ (t^3)) ^ (2^m) ⊆ S ^ (t^12) := by
    rw [← ht, ← pow_mul, ← pow_add]
    apply pow_subset_pow_right hs.one
    calc
      _ ≤ t^5 := by nlinarith [Nat.mul_le_mul_right (t^4) ht2]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hcount : t^30 < 2^(31*m) := by
    rw [mul_comm 31, pow_mul, ← ht]
    exact Nat.pow_lt_pow_right ht1 (by decide)
  have hcost : 2*t * (4 + 2*(31*m))^(h+1) ≤ t^2 := by
    nlinarith [Nat.mul_le_mul_left t M.conjugators]
  have hbox : NoBox (G := G) ↑(S ^ (2*t * (4 + 2*(31*m))^h) : Finset G) := by
    have hr : 3 * (2*t * (4 + 2*(31*m))^h) ≤ t^2 := by
      rw [pow_succ, ← mul_assoc] at hcost
      exact le_trans (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)) hcost
    apply noBox_of_card (m := t^10) (N := t^12) hs
    · convert Nat.mul_le_mul_right (t^10) hr using 1 <;> ring
    · apply hcard.trans_lt
      rw [show t^30 = (t^10)^3 by ring]
      exact Nat.pow_lt_pow_left (by omega) (by decide)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp := chain_cover hs (hs.pow _) hb hq1 (matches_cost hs code t) hcard hcount
    hbound hcost (Nat.pow_le_pow_right (by omega) (by decide)) hbox (M.displacement D) hmv
  have hcov := covered_matches hs code (M.codes D)
  rw [hgen] at hcov
  exact quadratic_of_pair (hp.lift hcov) S

/-- There exist natural numbers `p > 0` and `n₀` such that for every `n ≥ n₀`, every group, and
every finite inverse-closed generating set `S` containing the identity, the following
implication holds. With `t = 2^(n*p)`, if `|S ^ (t^12)| ≤ t^30`, then there exists a natural
number `K` such that `|S ^ r| ≤ K * (r + 1)^2` for every natural number `r`. -/
theorem one_scale : ∃ p n₀ : ℕ, 0 < p ∧ ∀ n ≥ n₀,
    ∀ {G : Type*} [Group G] [DecidableEq G] (S : Finset G), Steps S → spanSteps S = ⊤ →
      #(S ^ ((2 ^ (n * p)) ^ 12)) ≤ (2 ^ (n * p)) ^ 30 → Quadratic S := by
  obtain ⟨d,p,h,D⟩ := exists_dimensions
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (D.eventually.and (eventually_ge_atTop 1))
  refine ⟨p,n₀,D.p_pos,?_⟩
  intro n hn G _ _ S
  obtain ⟨M,h1⟩ := hn₀ n hn
  exact at_scale D M rfl (Nat.mul_pos h1 D.p_pos)

end MathlibExt.GraphTheory.CayleyReturn
