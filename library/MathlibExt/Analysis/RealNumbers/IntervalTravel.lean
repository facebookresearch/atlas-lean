/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Least travel through successive real intervals

Start at a prescribed position, stay still while the next interval permits it, and
otherwise move to its nearest endpoint. The excess travel of any other feasible path
pays for its distance from this path, at each horizon separately.
-/

public section

open Set Finset

namespace Real

/-- **A path obtained by projecting into each successive interval.**
Start at $s$ before visiting any intervals. At step $k+1$ take the projection of the
previous position into the closed interval $[l_k,u_k]$.

Source: defined here. -/
@[expose] noncomputable def intervalFollower (l u : ℕ → ℝ) (h : ∀ k, l k ≤ u k) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | k+1 => projIcc (l k) (u k) (h k) (intervalFollower l u h s k)

private abbrev cost (v : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, |v (k + 1) - v k|

private lemma gate {a b x z : ℝ} (h : a ≤ b) (hz : z ∈ Icc a b) :
    |(projIcc a b h x : ℝ) - x| + |z - (projIcc a b h x : ℝ)| = |z - x| := by
  rcases le_total x a with hx | hx
  · rw [projIcc_of_le_left h hx]
    change |a - x| + |z - a| = |z - x|
    rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hz.1),
      abs_of_nonneg (sub_nonneg.mpr (hx.trans hz.1))]; ring
  rcases le_total b x with hh | hh
  · rw [projIcc_of_right_le h hh]
    change |b - x| + |z - b| = |z - x|
    rw [abs_of_nonpos (sub_nonpos.mpr hh), abs_of_nonpos (sub_nonpos.mpr hz.2),
      abs_of_nonpos (sub_nonpos.mpr (hz.2.trans hh))]; ring
  rw [projIcc_of_mem h ⟨hx,hh⟩]; simp

private lemma excess {l u : ℕ → ℝ} (h : ∀ k, l k ≤ u k) (s : ℝ) (v : ℕ → ℝ) (n : ℕ)
    (hv : ∀ k < n, v (k + 1) ∈ Icc (l k) (u k)) :
    cost (intervalFollower l u h s) n + |v n - intervalFollower l u h s n| ≤
      cost v n + |v 0 - s| := by
  induction n with
  | zero => simp [cost,intervalFollower]
  | succ n ih =>
    let p := intervalFollower l u h s
    have H := ih (fun k hk ↦ hv k (by omega))
    have H' := gate (x := p n) (h n) (hv n (by omega))
    change |p (n + 1) - p n| + |v (n + 1) - p (n + 1)| = |v (n + 1) - p n| at H'
    change cost p n + |v n - p n| ≤ _ at H
    change cost p (n + 1) + |v (n + 1) - p (n + 1)| ≤ cost v (n + 1) + _
    simp only [cost, sum_range_succ] at H ⊢
    linarith only [H, H', abs_sub_le (v (n + 1)) (v n) (p n)]

/-- **Exact least travel through interval constraints with a terminal destination.**
Start at $s$, visit the first $n$ closed intervals in order and then travel to $t$.
The least total distance is the travel of the projected path up through visit $n$, plus
the distance of its final position from $t$. The same projected path works for all
horizons and terminal destinations; $t$ need not lie in the last interval.

Source: proved here. -/
theorem isLeast_interval_travel (l u : ℕ → ℝ) (h : ∀ k, l k ≤ u k) (s t : ℝ) (n : ℕ) :
    let p := intervalFollower l u h s
    IsLeast {d : ℝ | ∃ v : ℕ → ℝ, v 0 = s ∧ (∀ k < n, v (k + 1) ∈ Icc (l k) (u k)) ∧
      d = (∑ k ∈ range n, |v (k + 1) - v k|) + |t - v n|}
      ((∑ k ∈ range n, |p (k + 1) - p k|) + |t - p n|) := by
  intro p
  refine ⟨⟨p,rfl,fun k _ ↦ (projIcc (l k) (u k) (h k) (p k)).2,rfl⟩,?_⟩
  rintro _ ⟨v,hv,hi,rfl⟩
  have H := excess h s v n hi; rw [hv,sub_self,abs_zero,add_zero] at H
  change cost p n + |v n - p n| ≤ cost v n at H
  change cost p n + |t - p n| ≤ cost v n + |t - v n|
  linarith only [H, abs_sub_le t (v n) (p n)]

private lemma inside_step {a b x y z : ℝ} (h : a ≤ b) :
    z ∈ Ioo (projIcc a b h x : ℝ) (projIcc a b h y : ℝ) ↔ z ∈ Ioo x y ∧ z ∈ Ioo a b := by
  simp only [Set.mem_Ioo, coe_projIcc, max_lt_iff, lt_max_iff, min_lt_iff, lt_min_iff]
  grind

/-- **Exactly which starting separations survive a chain of interval projections.**
For starting positions $s,t$, the open interval between their positions after $n$ visits
is the intersection of $(s,t)$ with all the open constraint intervals $(l_k,u_k)$ for
$k<n$. In particular, a singleton constraint leaves no separation, regardless of the
starting positions.

Source: proved here. -/
theorem intervalFollower_open_interval (l u : ℕ → ℝ) (h : ∀ k, l k ≤ u k) (s t : ℝ) (n : ℕ) :
    Ioo (intervalFollower l u h s n) (intervalFollower l u h t n) =
      Ioo s t ∩ {z | ∀ k < n, z ∈ Ioo (l k) (u k)} := by
  ext z; induction n with
  | zero => simp [intervalFollower]
  | succ n ih =>
    simp only [intervalFollower, inside_step, ih, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz,hh⟩,hl⟩; exact ⟨hz, fun k hk ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim
        (hh k) (fun e ↦ e ▸ hl)⟩
    · rintro ⟨hz,hh⟩; exact ⟨⟨hz,fun k hk ↦ hh k (by omega)⟩,hh n (by omega)⟩

private lemma fixed {l u : ℕ → ℝ} (h : ∀ k, l k ≤ u k) {z : ℝ} {n : ℕ}
    (hz : ∀ k < n, z ∈ Icc (l k) (u k)) : intervalFollower l u h z n = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intervalFollower, ih (fun k hk ↦ hz k (by omega)),
      projIcc_of_mem (h n) (hz n (by omega))]

/-- **Loss of all dependence on the initial position.**
After $n$ visits all projected paths have the same endpoint if and only if the intersection
of the first $n$ closed intervals contains at most one point. This includes both an empty
intersection and a singleton intersection.

Source: proved here. -/
theorem intervalFollower_constant_iff (l u : ℕ → ℝ) (h : ∀ k, l k ≤ u k) (n : ℕ) :
    (∀ s t, intervalFollower l u h s n = intervalFollower l u h t n) ↔
      ({z : ℝ | ∀ k < n, z ∈ Icc (l k) (u k)} : Set ℝ).Subsingleton := by
  constructor
  · intro H x hx y hy; simpa only [fixed h hx, fixed h hy] using H x y
  · intro H
    have hn (s t : ℝ) : ¬ intervalFollower l u h s n < intervalFollower l u h t n := by
      intro hh; obtain ⟨a,ha,hb⟩ := exists_between hh; obtain ⟨b,hb',hb''⟩ := exists_between hb
      have mem {z : ℝ} (hz : z ∈ Ioo (intervalFollower l u h s n) (intervalFollower l u h t n)) :
          ∀ k < n, z ∈ Icc (l k) (u k) := by
        rw [intervalFollower_open_interval] at hz; exact fun k hk ↦ Ioo_subset_Icc_self (hz.2 k hk)
      exact hb'.ne (H (mem ⟨ha,hb⟩) (mem ⟨ha.trans hb',hb''⟩))
    exact fun s t ↦ le_antisymm (le_of_not_gt (hn t s)) (le_of_not_gt (hn s t))

/-- **Least total travel and convergence along an infinite interval schedule.**
If some path of finite total travel visits all the intervals in order, then the projected
path from any prescribed start $s$ converges. Its total travel is the attained minimum
among all finite-travel paths from $s$ that meet the same constraints. The comparison
path certifying finiteness need not start at $s$.

Source: proved here. -/
theorem isLeast_infinite_interval_travel (l u : ℕ → ℝ) (h : ∀ k, l k ≤ u k) (s : ℝ)
    (hv : ∃ v : ℕ → ℝ, (∀ k, v (k + 1) ∈ Icc (l k) (u k)) ∧ Summable (fun k ↦ |v (k + 1) - v k|)) :
    let p := intervalFollower l u h s
    (∃ z : ℝ, Filter.Tendsto p Filter.atTop (nhds z)) ∧
      IsLeast {r : ℝ | ∃ v : ℕ → ℝ, v 0 = s ∧ (∀ k, v (k + 1) ∈ Icc (l k) (u k)) ∧
        Summable (fun k ↦ |v (k + 1) - v k|) ∧ r = ∑' k, |v (k + 1) - v k|}
        (∑' k, |p (k + 1) - p k|) := by
  intro p
  have H (v : ℕ → ℝ) (hi : ∀ k, v (k + 1) ∈ Icc (l k) (u k))
      (hs : Summable (fun k ↦ |v (k + 1) - v k|)) (n : ℕ) :
      cost p n ≤ (∑' k, |v (k + 1) - v k|) + |v 0 - s| := by
    have he := excess h s v n (fun k _ ↦ hi k)
    change cost p n + |v n - p n| ≤ cost v n + _ at he
    have ht : cost v n ≤ ∑' k, |v (k + 1) - v k| := hs.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)
    linarith only [he,ht,abs_nonneg (v n - p n)]
  obtain ⟨v,hi,hs⟩ := hv
  have hp := summable_of_sum_range_le (fun k ↦ abs_nonneg (p (k + 1) - p k)) (H v hi hs)
  have hc : CauchySeq p := cauchySeq_of_summable_dist (by
    simpa only [dist_eq, abs_sub_comm] using hp)
  refine ⟨cauchySeq_tendsto_of_complete hc,
    ⟨⟨p,rfl,fun k ↦ (projIcc _ _ (h k) (p k)).2,hp,rfl⟩,?_⟩⟩
  rintro _ ⟨v,he,hi,hs,rfl⟩; apply le_of_tendsto hp.hasSum.tendsto_sum_nat
  exact Filter.Eventually.of_forall (fun n ↦ by simpa [he] using H v hi hs n)

end Real
