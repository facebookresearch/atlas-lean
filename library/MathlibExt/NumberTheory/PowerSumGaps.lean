/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1096.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.NumberTheory.PowerSumSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaps between subset sums of powers (Erdős problem 1096)

Even powers provide a fine net on a single interval, by combining disjoint blocks
with two sums a prescribed distance apart. Odd powers translate that net to cover a ray.
-/

open Filter Finset
open scoped Topology

namespace MetaMathlibExt

-- A pair with a small difference can be shifted beyond any prescribed cutoff, and
-- further scaled until its difference first exceeds d.
private lemma pair_above {r d : ℝ} (hr : 1 < r) (hr' : r < 101 / 100) (hd : 0 < d) (N : ℕ) :
    ∃ U V : Finset ℕ, (∀ i ∈ U, N ≤ i) ∧ (∀ i ∈ V, N ≤ i) ∧
      d < (∑ i ∈ V, r ^ i) - (∑ i ∈ U, r ^ i) ∧
      (∑ i ∈ V, r ^ i) - (∑ i ∈ U, r ^ i) ≤ 2 * d := by
  have hr0 : 0 < r := by linarith
  obtain ⟨S, T, hst, ht⟩ := exists_close_power_sums hr hr' (show 0 < d / r ^ N by positivity)
  let e := (∑ i ∈ T, r ^ i) - ∑ i ∈ S, r ^ i
  have he : 0 < e := sub_pos.mpr hst
  have ha : e * r ^ N < d := (lt_div_iff₀ (by positivity)).mp ht
  have hp : 0 < e * r ^ N := by positivity
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hp).mpr ha.le) hr
  let f (i : ℕ) := N + (k + 1) + i
  have hshift (A : Finset ℕ) : (∑ i ∈ A.image f, r ^ i) = r ^ (N + (k + 1)) * ∑ i ∈ A, r ^ i := by
    rw [sum_image (show Function.Injective f from fun _ _ h => Nat.add_left_cancel h).injOn,
      mul_sum]
    exact sum_congr rfl fun i _ => pow_add r _ i
  have hcut (A : Finset ℕ) : ∀ i ∈ A.image f, N ≤ i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    unfold f; omega
  refine ⟨_, _, hcut S, hcut T, ?_⟩
  rw [hshift, hshift, ← mul_sub, pow_add, show r ^ N * r ^ (k + 1) * e =
    r ^ (k + 1) * (e * r ^ N) by ring]
  refine ⟨(div_lt_iff₀ hp).mp hk', ?_⟩
  rw [pow_succ', mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hk) hr0.le).trans
    (mul_le_mul_of_nonneg_right (by linarith) hd.le)

-- Including the margin of 2d at the left endpoint makes the induction start with
-- the empty sum and ensures that the two translated intervals overlap.
private lemma fine_interval {r d : ℝ} (hr : 1 < r) (hr' : r < 101 / 100) (hd : 0 < d)
    (n N : ℕ) : ∃ L : ℝ, ∀ t : ℝ, L - 2 * d ≤ t → t ≤ L + n * d →
      ∃ S : Finset ℕ, (∀ i ∈ S, N ≤ i) ∧ t ≤ ∑ i ∈ S, r ^ i ∧ (∑ i ∈ S, r ^ i) ≤ t + 2 * d := by
  induction n generalizing N with
  | zero =>
    refine ⟨0, fun t hl hu => ⟨∅, by simp, ?_, ?_⟩⟩
    · simpa using hu
    · rw [sum_empty]; linarith
  | succ n ih =>
    obtain ⟨U, V, hU, hV, hlow, hhigh⟩ := pair_above hr hr' hd N
    let M := N + (U ∪ V).sup id + 1
    obtain ⟨L, hL⟩ := ih M
    refine ⟨L + ∑ i ∈ U, r ^ i, ?_⟩
    intro t hl hu
    rw [Nat.cast_succ] at hu
    have useBlock (A : Finset ℕ) (ha : ∀ i ∈ A, N ≤ i) (hsub : A ⊆ U ∪ V)
        (ht : L - 2 * d ≤ t - ∑ i ∈ A, r ^ i) (ht' : t - (∑ i ∈ A, r ^ i) ≤ L + n * d) :
        ∃ S : Finset ℕ, (∀ i ∈ S, N ≤ i) ∧ t ≤ ∑ i ∈ S, r ^ i ∧ (∑ i ∈ S, r ^ i) ≤ t + 2 * d := by
      obtain ⟨S, hS, hs, hs'⟩ := hL _ ht ht'
      have hdis : Disjoint A S := by
        apply disjoint_left.mpr
        intro i hi hi'
        have he : i ≤ (U ∪ V).sup id := le_sup (f := id) (hsub hi)
        have := hS i hi'
        unfold M at this
        omega
      refine ⟨A ∪ S, ?_, ?_⟩
      · intro i hi
        exact (mem_union.mp hi).elim (ha i) fun h => le_trans (by unfold M; omega) (hS i h)
      · rw [sum_union hdis]; constructor <;> linarith
    by_cases h : t ≤ L + (∑ i ∈ U, r ^ i) + n * d
    · exact useBlock U hU subset_union_left (by linarith) (by linarith)
    · have hn : 0 ≤ (n : ℝ) * d := by positivity
      exact useBlock V hV subset_union_right (by linarith) (by linarith)

private lemma coarse_sum {r : ℝ} (hr : 1 < r) (hr' : r ≤ 2) (y : ℝ) (hy : 0 ≤ y) :
    ∃ S : Finset ℕ, (∑ i ∈ S, r ^ i) ≤ y ∧ y ≤ (∑ i ∈ S, r ^ i) + 1 := by
  have h (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ r ^ n) :
      ∃ S : Finset ℕ, S ⊆ range n ∧ (∑ i ∈ S, r ^ i) ≤ x ∧ x ≤ (∑ i ∈ S, r ^ i) + 1 := by
    induction n generalizing x with
    | zero => exact ⟨∅, empty_subset _, by simpa, by simpa using hx'⟩
    | succ n ih =>
      by_cases hle : x ≤ r ^ n
      · obtain ⟨S, hs, h1, h2⟩ := ih x hx hle
        exact ⟨S, hs.trans (range_mono (Nat.le_succ n)), h1, h2⟩
      · rw [pow_succ] at hx'
        have hm := mul_le_mul_of_nonneg_left hr' (pow_nonneg (by linarith : 0 ≤ r) n)
        obtain ⟨S, hs, h1, h2⟩ := ih (x - r ^ n) (by linarith) (by linarith)
        refine ⟨insert n S, ?_, ?_⟩
        · rw [range_add_one]; exact insert_subset_insert n hs
        · rw [sum_insert (fun hn => notMem_range_self (hs hn))]
          constructor <;> linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt y hr
  obtain ⟨S, _, hs⟩ := h n y hy hn.le
  exact ⟨S, hs⟩

private lemma interleave (q : ℝ) (S T : Finset ℕ) : ∃ U : Finset ℕ,
    (∑ i ∈ U, q ^ i) = (∑ i ∈ S, (q ^ 2) ^ i) + q * ∑ i ∈ T, (q ^ 2) ^ i := by
  let f (i : ℕ) := 2 * i
  let g (i : ℕ) := 2 * i + 1
  have hd : Disjoint (S.image f) (T.image g) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    obtain ⟨k, _, he⟩ := mem_image.mp hi'
    unfold f g at he
    omega
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have hg : Function.Injective g := by intro i j h; unfold g at h; omega
  refine ⟨S.image f ∪ T.image g, ?_⟩
  rw [sum_union hd, sum_image hf.injOn, sum_image hg.injOn, mul_sum]
  simp only [f, g, pow_succ', pow_mul]

/-- If `1 < q` and `q² < 101 / 100`, then the gaps in any strictly increasing enumeration
of the finite subset sums of the powers of `q` tend to zero. -/
public theorem tendsto_power_sum_gaps {q : ℝ} (hq : 1 < q) (hq' : q ^ 2 < 101 / 100)
    (x : ℕ → ℝ) (hx : StrictMono x)
    (hset : Set.range x = {∑ i ∈ S, q ^ i | S : Finset ℕ}) :
    Tendsto (fun k => x (k + 1) - x k) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hr : 1 < q ^ 2 := by nlinarith
  have mem (S : Finset ℕ) : ∃ i, x i = ∑ j ∈ S, q ^ j := by
    change (∑ j ∈ S, q ^ j) ∈ Set.range x
    rw [hset]; exact ⟨S, rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / 8
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (q / d)
  rw [div_lt_iff₀ hd] at hn
  obtain ⟨L, hL⟩ := fine_interval hr hq' hd n 0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt L hq
  obtain ⟨j, hj⟩ := mem {m}
  rw [sum_singleton] at hj
  filter_upwards [eventually_ge_atTop j] with k hk
  let t := x k + d
  have ht : L ≤ t := by unfold t; linarith [hx.monotone hk]
  obtain ⟨T, hT, hT'⟩ := coarse_sum hr (by linarith) ((t - L) / q)
    (div_nonneg (sub_nonneg.mpr ht) hq0.le)
  rw [le_div_iff₀ hq0] at hT
  rw [div_le_iff₀ hq0] at hT'
  obtain ⟨S, _, hS, hS'⟩ := hL (t - q * ∑ i ∈ T, (q ^ 2) ^ i) (by linarith) (by linarith)
  obtain ⟨U, hU⟩ := interleave q S T
  obtain ⟨i, hi⟩ := mem U
  rw [hU] at hi
  have hki : k < i := hx.lt_iff_lt.mp (by unfold t at hS; linarith)
  rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr (hx (Nat.lt_succ_self k)))]
  unfold t d at hS'
  linarith [hx.monotone (show k + 1 ≤ i from hki)]

end MetaMathlibExt

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1096Wanted

/-! Source record `FC-ErdosProblem1096`, ported from FormalConjectures
`ErdosProblems/1096.lean` (`theorem erdos_1096`) and checked against
erdosproblems.com/1096. The `answer(True)` wrapper is dropped. Status:
resolved true (Erdős–Komornik; formalized in Lean). -/

/-- Subset sums of `q ^ i` have vanishing gaps for `q` near one. -/
def conjecture : Prop :=
  ∃ ε > 0, ∀ q, 1 < q → q < 1 + ε →
    ∀ x : ℕ → ℝ, StrictMono x →
      Set.range x = { ∑ i ∈ S, q ^ i | S : Finset ℕ } →
      Tendsto (fun k => x (k + 1) - x k) atTop (𝓝 0)

/--
Resolved true: Erdos-Komornik proved x_{n+1}-x_n tends to 0 for every 1<q<sqrt(q_1), about
1.175. The Lean target, exists eps>0 such that for all q in (1,1+eps) every strictly increasing
enumeration x of the subset sums of q^i has gaps tending to 0, holds with eps about 0.175. The
enumeration x_1=0<x_2<... is the source's ordering. If no such x existed the Lean statement
would be vacuous, but it does exist. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: Erdos Problems #1096,
https://www.erdosproblems.com/1096; formal-conjectures ErdosProblems/1096.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1096.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1096`.
-/
theorem conjecture_holds : conjecture := by
  refine ⟨1 / 1000, by norm_num, fun q hq hq' => ?_⟩
  exact MetaMathlibExt.tendsto_power_sum_gaps hq (by nlinarith)

end MathlibExt.NumberTheory.ErdosProblem1096Wanted
