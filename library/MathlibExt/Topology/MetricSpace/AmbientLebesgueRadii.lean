/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ambient balls in open covers of separated real sets

A ball of positive radius contains its center. If no other cover ball contains its center, it
is the only candidate to contain a positive-radius ball about that center. Unlike in a discrete
subspace, shrinking an ambient radius on the real line can exclude nearby points.
-/

public section

open Set Filter Topology Metric

namespace Real

/-- **Exact ambient Lebesgue radii for ball covers with separated centers.**
Let real centers $x_i$ be pairwise at distance at least $s>0$, and let $0<r_i\le s$. For
$\delta>0$, every $B(x_i,\delta)$ lies in some $B(x_j,r_j)$ exactly when $\delta\le r_i$
for every $i$. The balls here are open intervals in the ambient real line.

Source: An open cover without a uniform ambient radius is requested in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.13, p. 286, referring to Lemma 7.4.10, p. 282,
https://www.jirka.org/ra/. The exact criterion for general separated centers is derived here. -/
theorem ambient_ball_cover_radius_iff {ι : Type*} {x r : ι → ℝ} {s δ : ℝ}
    (hsep : Pairwise fun i j ↦ s ≤ dist (x i) (x j)) (hr : ∀ i, r i ∈ Ioc 0 s) (hδ : 0 < δ) :
    (∀ i, ∃ j, ball (x i) δ ⊆ ball (x j) (r j)) ↔ ∀ i, δ ≤ r i := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h i
    have he : i = j := by
      by_contra hn
      exact (hsep hn).not_gt ((mem_ball.mp (hj (mem_ball_self hδ))).trans_le (hr j).2)
    subst j
    by_contra! hsmall
    have hd : dist (x i + r i) (x i) = r i := by rw [Real.dist_eq]; simp [(hr i).1.le]
    have hmem : x i + r i ∈ ball (x i) δ := mem_ball.mpr (hd.trans_lt hsmall)
    exact (not_lt_of_ge hd.ge) (mem_ball.mp (hj hmem))
  · exact fun h i ↦ ⟨i, ball_subset_ball (h i)⟩

private lemma shrinking {s : ℝ} (hs : 0 < s) :
    ∃ r : ℕ → Ioc (0 : ℝ) s, Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 0) := by
  let r (n : ℕ) : Ioc (0 : ℝ) s := ⟨s * (1 / ((n : ℝ) + 1)),
    mul_pos hs (by positivity),
    mul_le_of_le_one_right hs.le ((div_le_one (by positivity)).mpr (by simp))⟩
  exact ⟨r, by simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s⟩

/-- **Uniformly separated subsets of the line with an ambient radius for every open cover.**
Suppose distinct points of $S\subseteq\mathbb R$ are separated by at least $s>0$. Every cover
of $S$ by open subsets of the line admits a $\delta>0$ such that each ambient $B(x,\delta)$,
$x\in S$, is contained in some cover member if and only if $S$ is finite.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.4, Exercise 7.4.13, p. 286,
https://www.jirka.org/ra/, asks for a counterexample on the natural numbers inside the line.
The characterization of separated real sets is derived here. -/
theorem all_ambient_open_covers_have_radius_iff_finite {S : Set ℝ} {s : ℝ} (hs : 0 < s)
    (hsep : S.Pairwise fun x y ↦ s ≤ dist x y) :
    (∀ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U) → S ⊆ ⋃₀ C →
      ∃ δ > 0, ∀ x ∈ S, ∃ U ∈ C, ball x δ ⊆ U) ↔ S.Finite := by
  classical
  constructor
  · intro h
    by_contra hinf
    let e : ℕ ↪ S := (Set.not_finite.mp hinf).natEmbedding S
    obtain ⟨v, hv⟩ := shrinking hs
    let r : S → Ioc (0 : ℝ) s := Function.extend e v (fun _ ↦ ⟨s, hs, le_rfl⟩)
    have hre (n : ℕ) : r (e n) = v n := e.injective.extend_apply _ _ _
    let U (i : S) := ball (i : ℝ) (r i)
    have hcov : S ⊆ ⋃₀ range U := fun x hx ↦
      mem_sUnion_of_mem (mem_ball_self (r ⟨x, hx⟩).2.1) (mem_range_self (f := U) ⟨x, hx⟩)
    obtain ⟨δ, hδ, hball⟩ := h (range U) (by rintro _ ⟨i, rfl⟩; exact isOpen_ball) hcov
    have hle : ∀ i : S, δ ≤ r i := by
      apply (ambient_ball_cover_radius_iff (x := fun i : S ↦ (i : ℝ)) (r := fun i ↦ (r i : ℝ))
        (fun i j hn ↦ hsep i.2 j.2 (fun he ↦ hn (Subtype.ext he))) (fun i ↦ (r i).2) hδ).1
      intro i
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hball i i.2
      exact ⟨j, hj⟩
    obtain ⟨n, hn⟩ := (hv.eventually (eventually_lt_nhds hδ)).exists
    exact hn.not_ge (hre n ▸ hle (e n))
  · intro h C ho hcov
    exact lebesgue_number_lemma_of_metric_sUnion h.isCompact ho hcov

/-- **An open cover of the positive integers with no uniform ambient ball radius.**
For each positive integer $k$, take the open real ball of radius $1/k$ centered at $k$.
The balls cover the positive integers in $\mathbb R$. For every $\delta>0$ some positive integer
has a real $\delta$-ball about it contained in none of the cover members.

Source: Finding a cover is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.4, Exercise 7.4.13, p. 286, https://www.jirka.org/ra/. The radii are chosen here. -/
theorem shrinking_nat_balls_no_ambient_radius :
    let x (n : ℕ) := ((n + 1 : ℕ) : ℝ)
    let U (n : ℕ) := ball (x n) (1 / ((n : ℝ) + 1))
    (∀ n, IsOpen (U n)) ∧ range x ⊆ ⋃ n, U n ∧
      ∀ δ > 0, ∃ n : ℕ, ∀ m : ℕ, ¬ ball (x n) δ ⊆ U m := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Ioc (0 : ℝ) 1 :=
    ⟨by dsimp [r]; positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  refine ⟨fun _ ↦ isOpen_ball, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact mem_iUnion_of_mem n (mem_ball_self (hr n).1)
  · intro δ hδ
    by_contra! h
    have hsep : Pairwise fun n m : ℕ ↦ (1 : ℝ) ≤ dist ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) :=
      fun i j hij ↦ (Nat.pairwise_one_le_dist (Nat.succ_ne_succ_iff.mpr hij)).trans_eq
        (Nat.dist_cast_real (i + 1) (j + 1)).symm
    have hle := (ambient_ball_cover_radius_iff (r := r) hsep hr hδ).1 h
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually
      (eventually_lt_nhds hδ)).exists
    exact hn.not_ge (hle n)

end Real
