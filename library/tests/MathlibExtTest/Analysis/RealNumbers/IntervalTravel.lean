/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.IntervalTravel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Tail estimates and optimal travel examples -/

open Set Finset Filter Topology

namespace IntervalTravelTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.4, Exercise 2.4.4, p. 86, https://www.jirka.org/ra/.
-- Order the two indices; the earlier index supplies the bound for their distance.
example (x y : ℕ → ℝ) (hy : Tendsto y atTop (𝓝 0))
    (h : ∀ k m, k ≤ m → |x m - x k| ≤ y k) : CauchySeq x := by
  apply Metric.cauchySeq_iff.mpr; intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hy.eventually_lt_const hε)
  refine ⟨N,fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]; rcases le_total n m with H | H
  · exact (h n m H).trans_lt (hN n hn)
  · rw [abs_sub_comm]; exact (h m n H).trans_lt (hN m hm)

open Real

private def l : ℕ → ℝ | 0 => 2 | 1 => 5 | _ => 1
private def u : ℕ → ℝ | 0 => 4 | 1 => 7 | _ => 2
private lemma hl (k : ℕ) : l k ≤ u k := by rcases k with _ | (_ | k) <;> norm_num [l,u]

-- From zero the three successive projections are 2,5,2. Reaching 1 afterwards costs
-- one additional unit; this endpoint correction is essential to the value nine.
example : IsLeast {d : ℝ | ∃ v : ℕ → ℝ, v 0 = 0 ∧ (∀ k < 3, v (k+1) ∈ Icc (l k) (u k)) ∧
    d = (∑ k ∈ range 3, |v (k+1) - v k|) + |1-v 3|} 9 := by
  let p := intervalFollower l u hl 0
  have hc : (∑ k ∈ range 3, |p (k+1) - p k|) + |1 - p 3| = 9 := by
    norm_num [p, intervalFollower, coe_projIcc, sum_range_succ, l, u]
  rw [← hc]; exact isLeast_interval_travel l u hl 0 1 3

-- An optimal path need not take the projected first step. Visiting 4,5,1 has cost nine
-- to destination 1, the same as visiting 2,5,2 and then paying the terminal unit.
example : ∃ v : ℕ → ℝ, v 0 = 0 ∧ (∀ k < 3, v (k+1) ∈ Icc (l k) (u k)) ∧
    (∑ k ∈ range 3, |v (k+1) - v k|) + |1 - v 3| = 9 ∧ v 1 ≠ intervalFollower l u hl 0 1 := by
  let v : ℕ → ℝ | 0 => 0 | 1 => 4 | 2 => 5 | _ => 1
  refine ⟨v,rfl,?_,?_,?_⟩
  · intro k hk; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      norm_num [v,l,u]
  · norm_num [v,sum_range_succ]
  · norm_num [v,l,u,intervalFollower,coe_projIcc]

-- Two disjoint early intervals erase all differences between starting positions, even before
-- any of the later constraints are visited. No singleton interval is involved.
example (n : ℕ) (hn : 2 ≤ n) (s t : ℝ) :
    intervalFollower l u hl s n = intervalFollower l u hl t n := by
  apply (intervalFollower_constant_iff l u hl n).mpr _ s t
  intro x hx _ _; have h₀ := (hx 0 (by omega)).2; have h₁ := (hx 1 (by omega)).1
  norm_num [l,u] at h₀ h₁; linarith

-- Conversely two common feasible values prevent complete loss of the initial position.
-- For [2,4] the separation of the extreme starters is exactly the interior (2,4).
example : (¬ ∀ s t, intervalFollower l u hl s 1 = intervalFollower l u hl t 1) ∧
    Ioo (intervalFollower l u hl (-10) 1) (intervalFollower l u hl 10 1) = Set.Ioo (2 : ℝ) 4 := by
  constructor
  · intro hc; have H := (intervalFollower_constant_iff l u hl 1).mp hc
    have h (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) 4) : ∀ k < 1, x ∈ Icc (l k) (u k) := by
      intro k hk; have h₀ : k = 0 := by omega
      simpa [h₀,l,u] using hx
    have hh := H (h 2 (by norm_num)) (h 4 (by norm_num)); norm_num at hh
  · rw [intervalFollower_open_interval]; ext x
    simp only [Set.mem_Ioo, mem_inter_iff, mem_ofPred_eq, Nat.lt_one_iff, forall_eq, l, u]
    constructor
    · exact fun h ↦ h.2
    · rintro ⟨h₂,h₄⟩; exact ⟨⟨by linarith, by linarith⟩,h₂,h₄⟩

-- A singleton intersection is enough: [0,1] followed by [1,3] forces all endpoints to one
-- even though neither constraint is a singleton.
example : let a (k : ℕ) : ℝ := if k = 0 then 0 else 1
    let b (k : ℕ) : ℝ := if k = 0 then 1 else 3
    ∀ h : ∀ k, a k ≤ b k, ∀ s, intervalFollower a b h s 2 = 1 := by
  intro a b h s
  have hh := (intervalFollower_constant_iff a b h 2).mpr (by
    intro x hx y hy
    have h₀ := (hx 0 (by decide)).2; have h₁ := (hx 1 (by decide)).1
    have h₂ := (hy 0 (by decide)).2; have h₃ := (hy 1 (by decide)).1
    norm_num [a,b] at h₀ h₁ h₂ h₃; linarith) s 1
  rw [hh]; norm_num [intervalFollower,coe_projIcc,a,b]

private noncomputable def f (n : ℕ) : ℝ := 1 - (1/2:ℝ)^n
private lemma step (n : ℕ) : f n ≤ f (n+1) := by
  dsimp [f]; rw [pow_succ]; linarith [show 0 ≤ (1/2:ℝ)^n by positivity]
private lemma cap (n : ℕ) : f (n+1) ≤ 1 := by
  dsimp [f]; linarith [show 0 ≤ (1/2:ℝ)^(n+1) by positivity]

-- The constant path at one certifies finite travel from another start. From zero the
-- least total travel is exactly one; every finite prefix travels strictly less than one.
example : let p := intervalFollower (fun k ↦ f (k+1)) (fun _ ↦ 1) cap 0
    (∀ n, (∑ k ∈ range n, |p (k+1) - p k|) < 1) ∧
    IsLeast {r : ℝ | ∃ v : ℕ → ℝ, v 0 = 0 ∧ (∀ k, v (k+1) ∈ Icc (f (k+1)) 1) ∧
      Summable (fun k ↦ |v (k+1) - v k|) ∧ r = ∑' k, |v (k+1) - v k|} 1 := by
  intro p
  have he (n : ℕ) : p n = f n := by
    induction n with
    | zero => norm_num [p,intervalFollower,f]
    | succ n ih =>
      change (projIcc _ _ (cap n) (p n) : ℝ) = f (n+1)
      rw [ih,projIcc_of_le_left (cap n) (step n)]
  have hh (n : ℕ) : ∑ k ∈ range n, |p (k+1) - p k| = f n := by
    simp only [he,abs_of_nonneg (sub_nonneg.mpr (step _)), sum_range_sub,
      show f 0 = 0 by norm_num [f], sub_zero]
  have hm := (isLeast_infinite_interval_travel (fun k ↦ f (k+1)) (fun _ ↦ 1) cap 0
    ⟨fun _ ↦ 1, fun k ↦ ⟨cap k,le_rfl⟩,by simp⟩).2
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hs : HasSum (fun k ↦ |p (k+1) - p k|) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ abs_nonneg _) _).mpr
    simp only [hh]; simpa [f] using hz.const_sub 1
  refine ⟨fun n ↦ ?_,?_⟩
  · rw [hh]; dsimp [f]; linarith [show 0 < (1/2:ℝ)^n by positivity]
  · change IsLeast _ (∑' k, |p (k+1) - p k|) at hm
    exact hs.tsum_eq ▸ hm

end IntervalTravelTest
