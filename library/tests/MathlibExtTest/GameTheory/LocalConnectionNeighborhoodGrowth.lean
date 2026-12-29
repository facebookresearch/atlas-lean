/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionNeighborhoodGrowth
import Mathlib.Tactic

/-! # Tests of the equilibrium ball estimates

The examples use a five-edge handle with twenty pendant leaves at its far end. The small
ball near the tip and the large ball near the branching vertex test opposite inequalities.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), *Algorithmic Game Theory*, 2007, §19.2.3, proof of Theorem 19.6 (neighborhood growth). The broom profile, its numerical necessary prices, and the bounded-price specialization are proved here. -/

open MathlibExt.GameTheory.LocalConnection SimpleGraph Finset
open scoped NNReal ENNReal

private abbrev P := Fin 26
private def parent (x : P) : P := ⟨min 5 (x.val - 1), by omega⟩
private def broom : Profile P := fun x => univ.filter (fun v => v.val = parent x)
private instance (x y : P) : Decidable (buys broom x y) :=
  if h : y ≠ x then decidable_of_iff (⟨y, h⟩ ∈ broom x) ⟨fun p => ⟨h, p⟩, fun ⟨_, p⟩ => p⟩
  else isFalse (fun ⟨ne, _⟩ => h ne)
private instance : DecidableRel (network broom).Adj := fun x y =>
  inferInstanceAs (Decidable (buys broom x y ∨ buys broom y x))

private def depth (x : P) := min 6 x.val

private lemma broom_dist (z : P) : (network broom).dist 0 z = depth z := by
  have walk (k : ℕ) (x : P) (hx : depth x = k) : ∃ p : (network broom).Walk 0 x, p.length = k := by
    induction k generalizing x with
    | zero =>
      have e : x = 0 := Fin.ext (by dsimp [depth] at hx; change x.val = 0; omega)
      exact e ▸ ⟨.nil, rfl⟩
    | succ k ih =>
      have pos : 0 < depth x := by omega
      have down := (by decide : ∀ y : P, 0 < depth y → depth (parent y) + 1 = depth y) x pos
      have adj := (by decide : ∀ y : P, 0 < depth y → (network broom).Adj (parent y) y) x pos
      obtain ⟨p, hp⟩ := ih (parent x) (by omega)
      exact ⟨p.concat adj, by rw [Walk.length_concat, hp]⟩
  have bound {x y : P} (p : (network broom).Walk x y) : depth y ≤ depth x + p.length := by
    induction p with
    | nil => simp
    | cons e _ ih =>
      have h := (by decide : ∀ a b : P, (network broom).Adj a b → depth b ≤ depth a + 1) _ _ e
      rw [Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := walk _ z rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm ((dist_le p).trans_eq hp) (by simpa [depth, hq] using bound q)

-- From the tip the radius-2 ball has only three vertices. Twenty-three outsiders each
-- yield at least one unit of savings in the simultaneous neighborhood purchase.
example (α : ℝ≥0) (he : ∀ (x : P) (t : Strategy P x),
    playerCost α broom x ≤ playerCost α (Function.update broom x t) x) : 23 ≤ (α : ℝ) * 3 := by
  have h := (equilibrium_ball_bounds α broom he 0 5 2).2
  simp only [broom_dist] at h
  rw [show (univ.filter (fun x : P => depth x ≤ 2)).card = 3 by decide] at h
  simpa using h

-- At the branching vertex the radius-1 ball has 22 members. The tip is five edges away,
-- so that one link to the center saves at least 44 in distance cost for its buyer.
example (α : ℝ≥0) (he : ∀ (x : P) (t : Strategy P x),
    playerCost α broom x ≤ playerCost α (Function.update broom x t) x) : 44 ≤ (α : ℝ) := by
  have hc := (equilibrium_neighborhood_diameter α broom he).1
  have ball : univ.filter (fun x : P => (network broom).dist 5 x ≤ 1) =
      univ.filter (fun x : P => x = 5 ∨ (network broom).Adj 5 x) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    rw [show x = 5 ↔ 5 = x from eq_comm, ← (hc.preconnected 5 x).dist_eq_zero_iff,
      ← dist_eq_one_iff_adj]; omega
  have h := (equilibrium_ball_bounds α broom he 5 0 1).1
  rw [ball, show (univ.filter (fun x : P => x = 5 ∨ (network broom).Adj 5 x)).card = 22 by decide,
    SimpleGraph.dist_comm, broom_dist, show depth 5 = 5 by decide] at h
  norm_num at h; exact h

-- At price zero, buying every link twice really is an equilibrium: each deviating player's
-- missing incident purchases are still paid for by the other endpoint.
example {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    let s : Profile V := fun _ => univ
    (∀ (x : V) (t : Strategy V x), playerCost 0 s x ≤ playerCost 0 (Function.update s x t) x) ∧
      (network s).diam ≤ 9 := by
  let s : Profile V := fun _ => univ
  have eq (x : V) (t : Strategy V x) : network (Function.update s x t) = network s := by
    ext i j
    rcases eq_or_ne i j with rfl | hn
    · simp
    · have h : (network s).Adj i j := Or.inl ⟨hn.symm, mem_univ _⟩
      refine iff_of_true ?_ h
      by_cases ix : i = x
      · exact Or.inr ⟨hn, by simp [Function.update_of_ne (ix ▸ hn.symm : j ≠ x), s]⟩
      · exact Or.inl ⟨hn.symm, by simp [Function.update_of_ne ix, s]⟩
  have he (x : V) (t : Strategy V x) :
      playerCost 0 s x ≤ playerCost 0 (Function.update s x t) x := by simp [playerCost, eq]
  refine ⟨he, ?_⟩
  have h := (equilibrium_neighborhood_diameter 0 s he).2
  simpa using h

-- At price at most the square root of population the bound is uniform in population.
example {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (α : ℝ≥0) (s : Profile V)
    (he : ∀ (x : V) (t : Strategy V x), playerCost α s x ≤ playerCost α (Function.update s x t) x)
    (hα : (α : ℝ) ≤ Real.sqrt (Fintype.card V)) : (network s).diam ≤ 13 := by
  have h := (equilibrium_neighborhood_diameter α s he).2
  have pos := Real.sqrt_pos.mpr (show 0 < (Fintype.card V : ℝ) by exact_mod_cast Fintype.card_pos)
  have ratio : 4 * (α : ℝ) / Real.sqrt (Fintype.card V) ≤ 4 := (div_le_iff₀ pos).mpr (by linarith)
  exact_mod_cast (show ((network s).diam : ℝ) ≤ 13 by linarith)
