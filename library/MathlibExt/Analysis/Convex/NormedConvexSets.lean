/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Convexity of sets in normed spaces

Two facts about convex sets in normed spaces.

* Every set squeezed between an open ball and its closure is convex in a strictly convex space,
  in particular in every inner product space; this fails in the Banach space $\mathbb R^2$ with
  the max norm.
* A closed set is convex as soon as it contains the midpoint of any two of its points. This
  holds in every real topological vector space, normed spaces being the special case.
-/

public section

open Metric Set Filter
open scoped Topology

namespace NormedConvexSets

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A set between an open ball and its closure is convex in a strictly convex space.** Let $E$
be a strictly convex real normed space, let $B$ be the open ball with center $x$ and radius $r$,
and let $B\subseteq U\subseteq\overline B$. Then $U$ is convex. Inner product spaces, real or
complex, are strictly convex, so this applies to them.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem convex_of_ball_subset_of_subset_closure [StrictConvexSpace ℝ E] {x : E} {r : ℝ}
    {U : Set E} (hB : ball x r ⊆ U) (hU : U ⊆ closure (ball x r)) : Convex ℝ U := by
  rcases le_or_gt r 0 with hr | hr
  · have : U = ∅ := by
      rw [ball_eq_empty.mpr hr, closure_empty] at hU
      exact subset_empty_iff.mp hU
    rw [this]
    exact convex_empty
  rw [closure_ball x hr.ne'] at hU
  intro a ha b hb s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    simpa [hst] using hb
  rcases ht.eq_or_lt with rfl | ht'
  · rw [add_zero] at hst
    simpa [hst] using ha
  rcases eq_or_ne a b with rfl | hab
  · rwa [← add_smul, hst, one_smul]
  have h := strictConvex_closedBall ℝ x r (hU ha) (hU hb) hab hs' ht' hst
  rw [interior_closedBall x hr.ne'] at h
  exact hB h

/-- **Between the open unit ball and its closure, convexity fails for the max norm.** In the
Banach space $\mathbb R^2$ with the norm $\|(x,y)\|=\max\{|x|,|y|\}$ there is a set $U$ with
$B\subseteq U\subseteq\overline B$, where $B$ is the open unit ball, such that $U$ is not convex.
One may take $U=B\cup\{(1,0),(1,1/2)\}$, whose two added points have midpoint $(1,1/4)\notin U$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem exists_not_convex_of_ball_subset_of_subset_closure :
    ∃ U : Set (ℝ × ℝ), ball 0 1 ⊆ U ∧ U ⊆ closure (ball 0 1) ∧ ¬ Convex ℝ U := by
  refine ⟨ball 0 1 ∪ {(1, 0), (1, 1 / 2)}, subset_union_left, ?_, ?_⟩
  · rw [closure_ball _ one_ne_zero]
    refine union_subset ball_subset_closedBall ?_
    rintro p (rfl | rfl) <;> norm_num [mem_closedBall, Prod.norm_def]
  · intro hc
    have h := hc (show ((1 : ℝ), (0 : ℝ)) ∈ ball 0 1 ∪ {(1, 0), (1, 1 / 2)} by simp)
      (show ((1 : ℝ), (1 / 2 : ℝ)) ∈ ball 0 1 ∪ {(1, 0), (1, 1 / 2)} by simp)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [mem_ball, Prod.norm_def] at h

end Normed

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of the segment from `x` to `y`, parametrized affinely. -/
private def seg (x y : E) (t : ℝ) : E := (1 - t) • x + t • y

private theorem seg_midpoint (x y : E) (s t : ℝ) :
    seg x y ((s + t) / 2) = (1 / 2 : ℝ) • (seg x y s + seg x y t) := by
  simp only [seg, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 2 <;> ring

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **A closed set is convex iff it contains the midpoint of any two of its points.** Let $U$
be a closed subset of a real topological vector space, that is a real vector space with a
topology for which addition and scalar multiplication are continuous. Then $U$ is convex if and
only if $(f+g)/2\in U$ for all $f,g\in U$. Real normed spaces are a special case.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem convex_iff_midpoint_mem {U : Set E} (hU : IsClosed U) :
    Convex ℝ U ↔ ∀ f ∈ U, ∀ g ∈ U, (1 / 2 : ℝ) • (f + g) ∈ U := by
  refine ⟨fun hc f hf g hg ↦ ?_, fun hmid x hx y hy a b ha hb hab ↦ ?_⟩
  · rw [smul_add]
    exact hc hf hg (by norm_num) (by norm_num) (by norm_num)
  -- dyadic parameters stay in `U`
  have hdy : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → seg x y ((k : ℝ) / 2 ^ n) ∈ U := by
    intro n
    induction n with
    | zero =>
      intro k hk
      interval_cases k <;> simpa [seg]
    | succ n ih =>
      intro k hk
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · have := ih j (by rw [pow_succ] at hk; omega)
        convert this using 2
        push_cast
        rw [pow_succ]
        field_simp
      · have h1 := ih j (by rw [pow_succ] at hk; omega)
        have h2 := ih (j + 1) (by rw [pow_succ] at hk; omega)
        have := hmid _ h1 _ h2
        rw [← seg_midpoint] at this
        convert this using 2
        push_cast
        rw [pow_succ]
        field_simp
        ring
  -- approximate `b` from below by dyadics
  have hb1 : b ≤ 1 := by linarith
  set u : ℕ → ℝ := fun n ↦ (⌊b * 2 ^ n⌋₊ : ℝ) / 2 ^ n with hu
  have hmem : ∀ n, seg x y (u n) ∈ U := by
    intro n
    refine hdy n _ ?_
    have h2 : b * 2 ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
    exact (Nat.floor_le_floor h2).trans (Nat.floor_natCast _).le
  have hlim : Tendsto u atTop (𝓝 b) := by
    have hup : ∀ n, u n ≤ b := by
      intro n
      rw [hu, div_le_iff₀ (pow_pos two_pos n)]
      exact Nat.floor_le (by positivity)
    have hlow : ∀ n, b - (1 / 2) ^ n ≤ u n := by
      intro n
      have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
      rw [hu, le_div_iff₀ h2, sub_mul, one_div_pow, one_div, inv_mul_cancel₀ h2.ne']
      linarith [Nat.lt_floor_add_one (b * 2 ^ n)]
    have hl : Tendsto (fun n : ℕ ↦ b - (1 / 2 : ℝ) ^ n) atTop (𝓝 b) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup
  have hcont : Continuous (seg x y) := by unfold seg; fun_prop
  have := hU.mem_of_tendsto ((hcont.tendsto b).comp hlim) (Eventually.of_forall hmem)
  have ha' : a = 1 - b := by linarith
  simpa [seg, ha'] using this

end TopologicalVectorSpace

end NormedConvexSets
