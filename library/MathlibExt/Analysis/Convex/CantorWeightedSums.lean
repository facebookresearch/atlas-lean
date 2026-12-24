/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Weighted sums of two ternary Cantor sets

Write $C$ for the middle-thirds Cantor set. For $0\le a\le b$, the projection $aC+bC$
fills its whole bounding interval exactly when $b\le3a$. Even for an unbalanced pair the
smaller Cantor summand can be replaced by a solid interval without changing the sum. The
larger summand can then be stopped at a finite ternary stage when $a$ is positive.
-/

public section

open Set Metric

namespace CantorWeightedSums

local notation "I" => Icc (0 : ℝ) 1
local notation:max "W[" a ", " b "]" => image2 (fun x y : ℝ => a * x + b * y) cantorSet cantorSet

private theorem append_digit {x k : ℝ} (hx : x ∈ cantorSet) (hk : k = 0 ∨ k = 2) :
    (k + x) / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]; rcases hk with rfl | rfl
  · exact Or.inl ⟨x, hx, by simp⟩
  · exact Or.inr ⟨x, hx, rfl⟩

private theorem bounded {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ I) (hy : y ∈ I) :
    a * x + b * y ∈ Icc 0 (a + b) :=
  ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_le_add (mul_le_of_le_one_right ha hx.2) (mul_le_of_le_one_right hb hy.2)⟩

private theorem cover {a b z : ℝ} (hab : a ≤ b) (hb : b ≤ 3 * a)
    (hz : z ∈ Icc 0 (a + b)) : ∃ i j : ℝ, (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) ∧
      3 * z - (a * i + b * j) ∈ Icc 0 (a + b) := by
  obtain ⟨hl, hu⟩ := hz
  by_cases h₀ : 3 * z ≤ a + b
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by constructor <;> linarith⟩
  by_cases h₁ : 3 * z ≤ a + b + 2 * a
  · exact ⟨2, 0, Or.inr rfl, Or.inl rfl, by constructor <;> linarith⟩
  by_cases h₂ : 3 * z ≤ a + b + 2 * b
  · exact ⟨0, 2, Or.inl rfl, Or.inr rfl, by constructor <;> linarith⟩
  exact ⟨2, 2, Or.inr rfl, Or.inr rfl, by constructor <;> linarith⟩

private theorem fills {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * a) :
    Icc 0 (a + b) ⊆ W[a, b] := by
  let S := W[a, b]
  have hc : IsCompact S := by
    change IsCompact (image2 _ _ _); rw [← image_prod]
    exact (isCompact_cantorSet.prod isCompact_cantorSet).image (by fun_prop)
  have hn : S.Nonempty := ⟨_, 0, zero_mem_cantorSet, 0, zero_mem_cantorSet, rfl⟩
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (add_nonneg ha (ha.trans hab))) (continuous_infDist_pt S).continuousOn
  obtain ⟨i, j, hi, hj, hpre⟩ := cover hab hb hz
  let v := 3 * z - (a * i + b * j)
  obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn v
  obtain ⟨x, hx, y, hy, rfl⟩ := hw
  have hmem : (a * i + b * j + (a * x + b * y)) / 3 ∈ S :=
    ⟨_, append_digit hx hi, _, append_digit hy hj, by ring⟩
  have hdist := infDist_le_dist_of_mem (x := z) hmem
  have heq : dist z ((a * i + b * j + (a * x + b * y)) / 3) = dist v (a * x + b * y) / 3 := by
    rw [Real.dist_eq, Real.dist_eq, show z - (a * i + b * j + (a * x + b * y)) / 3 =
      (v - (a * x + b * y)) / 3 by dsimp [v]; ring, abs_div]
    norm_num
  have hsmall := hmax hpre
  change infDist v S ≤ infDist z S at hsmall
  rw [heq, ← he] at hdist
  intro t ht; apply (hc.isClosed.mem_iff_infDist_zero hn).mpr
  have ht' : infDist t S ≤ infDist z S := hmax ht
  exact le_antisymm (by linarith only [ht', hsmall, hdist]) infDist_nonneg

/-- **When a weighted Cantor sum fills its entire interval.**
Let $C$ be the middle-thirds Cantor set and $0\le a\le b$. The set of real numbers $ax+by$
with $x,y\in C$ equals $[0,a+b]$ if and only if $b\le3a$.

Source: proved here. -/
theorem interval_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    W[a, b] = Icc 0 (a + b) ↔ b ≤ 3 * a := by
  constructor
  · intro h; by_contra! hgap
    have hz : (a + b) / 2 ∈ W[a, b] := h ▸ ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, y, hy, he⟩ := hz
    have hxl := cantorSet_subset_unitInterval hx
    rw [cantorSet_eq_union_halves] at hy
    obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ := hy
    · have hu := mul_le_mul_of_nonneg_left (cantorSet_subset_unitInterval hw).2 (ha.trans hab)
      linarith [mul_le_of_le_one_right ha hxl.2]
    · have hl := mul_nonneg (ha.trans hab) (cantorSet_subset_unitInterval hw).1
      linarith [mul_nonneg ha hxl.1]
  · intro h; refine Subset.antisymm ?_ (fills ha hab h)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact bounded ha (ha.trans hab) (cantorSet_subset_unitInterval hx)
      (cantorSet_subset_unitInterval hy)

/-- **Finite-stage formula for a weighted Cantor sum.**
Let $C$ be the ternary Cantor set, $C_n$ the $n$th closed stage beginning with $C_0=[0,1]$,
and $a,b\ge0$. If $a3^n\le b\le3a3^n$ for a natural number $n$, then $aC+bC$ is exactly
$a[0,1]+bC_n$, where the additions denote sets of sums.

Source: proved here. -/
theorem finite_stage {a b : ℝ} (ha : 0 ≤ a) (n : ℕ) (hl : a * 3 ^ n ≤ b)
    (hu : b ≤ 3 * a * 3 ^ n) :
    W[a, b] = image2 (fun x y : ℝ => a * x + b * y) I (preCantorSet n) := by
  refine Subset.antisymm (image2_subset (f := fun x y : ℝ => a * x + b * y)
    cantorSet_subset_unitInterval (iInter_subset preCantorSet n)) ?_
  induction n generalizing b with
  | zero =>
    simp only [pow_zero, mul_one] at hl hu
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact fills ha hl hu (bounded ha (ha.trans hl) hx hy)
  | succ n ih =>
    rw [pow_succ] at hl hu
    have h := ih (b := b / 3) (by linarith) (by linarith)
    rintro _ ⟨x, hx, y, hy, rfl⟩; rw [preCantorSet_succ] at hy
    obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := hy
    · obtain ⟨u, huc, w, hw, he⟩ := h ⟨x, hx, v, hv, rfl⟩
      exact ⟨u, huc, _, append_digit hw (Or.inl (rfl : (0 : ℝ) = 0)), by linarith only [he]⟩
    · obtain ⟨u, huc, w, hw, he⟩ := h ⟨x, hx, v, hv, rfl⟩
      exact ⟨u, huc, _, append_digit hw (Or.inr (rfl : (2 : ℝ) = 2)), by linarith only [he]⟩

/-- **Filling in the smaller Cantor summand does not enlarge the weighted sum.**
Let $C$ be the ternary Cantor set. For $0\le a\le b$, every $ax+by$ with $x\in[0,1]$ and
$y\in C$ also equals $au+bv$ for some $u,v\in C$. Thus $aC+bC=a[0,1]+bC$.

Source: proved here. -/
theorem fill_smaller {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    W[a, b] = image2 (fun x y : ℝ => a * x + b * y) I cantorSet := by
  refine Subset.antisymm (image2_subset cantorSet_subset_unitInterval Subset.rfl) ?_
  rcases ha.eq_or_lt with rfl | ha
  · rintro _ ⟨x, -, y, hy, rfl⟩; exact ⟨0, zero_mem_cantorSet, y, hy, by simp⟩
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div ha).mpr hab) (by norm_num : (1 : ℝ) < 3)
  rw [pow_succ] at hn'
  have he := finite_stage (b := b) ha.le n (by linarith [(le_div_iff₀ ha).mp hn])
    (by linarith [(div_lt_iff₀ ha).mp hn'])
  rw [he]; exact image2_subset Subset.rfl (iInter_subset preCantorSet n)

end CantorWeightedSums
