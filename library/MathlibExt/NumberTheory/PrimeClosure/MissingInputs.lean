/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.PairCounting
import Mathlib.Tactic

/-!
# Deleting a small subweight of the inputs

For `ε,d > 0` there are tolerances `η,δ > 0` for positive odd moduli `N`. Let `0 ≤ v ≤ f ≤ ν`
with `ν` satisfying the parameter-one linear forms condition at `η` and `∑ v ≤ d N`. For
`0 ≤ u ≤ c ≤ 1` with `f - u` of parameter-one arithmetic cut norm at most `δ`, compare the
pair counts of `f - v` and `u` by applying the dense model theorem to `v` alone.
-/

open Finset
open scoped BigOperators
open MathlibExt.Combinatorics.Additive
open RelativeSimplexCounting RelativeSzemeredi DenseModel

namespace MathlibExt.NumberTheory.PrimeClosure

variable {N : ℕ} [NeZero N]

/-- For `N > 0`, group the weighted pairs modulo `N` by their sum in `B`. -/
public theorem group_pairs (f g : ZMod N → ℝ) (B : Finset (ZMod N)) :
    pairs f g B = ∑ z ∈ B, ∑ x, f x * g (z - x) := by
  unfold pairs
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  refine sum_bij (fun y _ => x + y) (fun y hy => (mem_filter.mp hy).2)
    (fun _ _ _ _ he => add_left_cancel he) ?_ (fun y _ => by simp)
  intro z hz
  exact ⟨z - x, mem_filter.mpr ⟨mem_univ _, by simpa⟩, by simp⟩

private theorem commute (f g : ZMod N → ℝ) (B : Finset (ZMod N)) :
    pairs f g B = pairs g f B := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm, mul_comm]

private theorem deleted (f v : ZMod N → ℝ) (hv : ∀ x, 0 ≤ v x) (B : Finset (ZMod N)) :
    pairs f f B ≤ pairs (f - v) (f - v) B + 2 * pairs f v B := by
  rw [two_mul, ← commute v f B]
  have he : pairs f v B = pairs v f B := commute _ _ _
  calc
    _ ≤ pairs (f - v) (f - v) B + (pairs v f B + pairs f v B) := by
      unfold pairs
      simp only [← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      simp only [Pi.sub_apply]
      split_ifs
      · nlinarith [mul_nonneg (hv x) (hv y)]
      · simp
    _ = _ := by rw [he]

private theorem bounded_count {a b : ZMod N → ℝ} {c : ℝ}
    (ha : ∀ x, a x ≤ c) (hb : ∀ x, 0 ≤ b x) (B : Finset (ZMod N)) :
    pairs a b B ≤ B.card * c * ∑ y, b y := by
  rw [commute, group_pairs, mul_assoc]
  calc
    _ ≤ ∑ _ ∈ B, ∑ y, b y * c := sum_le_sum fun _ _ =>
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ha _) (hb y)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← sum_mul, mul_comm _ c]

/-- For `N > 0`, increasing the error tolerance from `η` to `δ ≥ η`
preserves the arithmetic linear forms condition at parameter one. -/
public theorem relax_forms {ν : ZMod N → ℝ} {η δ : ℝ}
    (h : IsArithLinearFormsPseudorandom (m := 1) ν η) (hle : η ≤ δ) :
    IsArithLinearFormsPseudorandom (m := 1) ν δ :=
  ⟨h.1, fun e => (h.2 e).trans hle⟩

/-- For odd positive `N` and `α > 0`, the parameter-one linear forms
condition with error at most `α⁴/16` gives cut distance at most `α` from one
by `faceCutNorm_sub_one_pow_le` and `faceCutNorm_apHypergraph`. -/
private theorem control {ν : ZMod N → ℝ} {η α : ℝ} (ha : 0 < α) (hn : N.Coprime 2)
    (h : IsArithLinearFormsPseudorandom (m := 1) ν η) (he : η ≤ α ^ 4 / 16) :
    arithCutNorm 1 (ν - 1) ≤ α := by
  have hc : N.Coprime (1 + 1).factorial := by simpa using hn
  have ht := faceCutNorm_sub_one_pow_le (m := 1) (ν := apHypergraph ν) h 0
  rw [← pow_le_pow_iff_left₀ (arithCutNorm_nonneg ..) ha.le (by decide : 4 ≠ 0),
    ← faceCutNorm_apHypergraph hc _ 0]
  exact ht.trans (by norm_num; linarith)

/-- For `N > 0`, a weight of total at most `d N` has any cut approximation
within `d` of total at most `2 d N` by `abs_expect_le_arithCutNorm`. -/
private theorem control_mass {v b : ZMod N → ℝ} {d : ℝ}
    (hv : ∑ x, v x ≤ d * N) (he : arithCutNorm 1 (v - b) ≤ d) :
    ∑ x, b x ≤ 2 * d * N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := (abs_le.mp ((abs_expect_le_arithCutNorm ..).trans he)).1
  simp only [Fintype.expect_eq_sum_div_card, Pi.sub_apply, sum_sub_distrib, ZMod.card,
    le_div_iff₀ hn] at h
  linarith

/-- For `ε > 0` and `d > 0`, choose positive uniform linear forms and
cut norm tolerances `η,δ`. Suppose `N` is positive and odd,
`0 ≤ v ≤ f ≤ ν` with nonnegative majorant `ν` satisfying the parameter-one
linear forms condition at `η`, `∑ v ≤ d N`, and `0 ≤ u ≤ c ≤ 1` with
`c ≥ 0`. If the parameter-one arithmetic cut norm of `f - u` is at most
`δ`, deleting `v` leaves pair count at least `pairs u u B` less
`4 c d N |B| + 3 ε N²` for each set `B`. -/
public theorem missing_inputs {ε d : ℝ} (he : 0 < ε) (hd : 0 < d) :
    ∃ η > 0, ∃ δ > 0, ∀ {N : ℕ} [NeZero N], N.Coprime 2 →
    ∀ ν f v u : ZMod N → ℝ, IsArithLinearFormsPseudorandom (m := 1) ν η →
    (∀ x, 0 ≤ ν x) → (∀ x, 0 ≤ v x ∧ v x ≤ f x ∧ f x ≤ ν x) →
    ∀ c : ℝ, 0 ≤ c → c ≤ 1 → (∀ x, 0 ≤ u x ∧ u x ≤ c) →
    (∑ x, v x) ≤ d * N → arithCutNorm 1 (f - u) ≤ δ →
    ∀ B, pairs u u B ≤ pairs (f - v) (f - v) B +
      4 * c * d * N * B.card + 3 * ε * (N : ℝ) ^ 2 := by
  obtain ⟨η, hη, δ, hδ, h⟩ := compare_pairs he
  obtain ⟨α, ha, hmodel⟩ := dense_model_theorem.{0} _ (lt_min hd hδ)
  refine ⟨min η (α ^ 4 / 16), lt_min hη (by positivity), δ, hδ, ?_⟩
  intro N _ hn ν f v u hν hν₀ hv c hc hc₁ hu hm hf B
  obtain ⟨b, hb, hb₁, hvc⟩ := hmodel 1 ν v hν₀ (fun x => (hv x).1)
    (fun x => (hv x).2.1.trans (hv x).2.2) (control ha hn hν (min_le_right ..))
  have hff (x) : 0 ≤ f x ∧ f x ≤ ν x :=
    ⟨(hv x).1.trans (hv x).2.1, (hv x).2.2⟩
  have huu (x) : 0 ≤ u x ∧ u x ≤ 1 := ⟨(hu x).1, (hu x).2.trans hc₁⟩
  have hν' := relax_forms hν (min_le_left ..)
  have hh := (abs_le.mp (h hn ν f f u u hν' hff hff huu huu hf hf B)).1
  have ht := (abs_le.mp (h hn ν f v u b hν' hff
    (fun x => ⟨(hv x).1, (hv x).2.1.trans (hv x).2.2⟩) huu (fun x => ⟨hb x, hb₁ x⟩)
    hf (hvc.trans (min_le_right ..)) B)).2
  have h₁ := control_mass hm (hvc.trans (min_le_left ..))
  have h₂ := (bounded_count (fun x => (hu x).2) hb B).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  linarith [deleted f v (fun x => (hv x).1) B]

end MathlibExt.NumberTheory.PrimeClosure
