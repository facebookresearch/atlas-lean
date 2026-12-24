/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.SeparatedDoubleLimits
import MathlibExt.Topology.JointIteratedLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval

open Filter Function Set MathlibExt.SeparatedDoubleLimits
open scoped Topology NNReal unitInterval

private lemma map_limits {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u : ℕ → ℕ → X} {a b : X} (h : HasIteratedLimits u a b) {f : X → Y} (hf : Continuous f) :
    HasIteratedLimits (fun i j ↦ f (u i j)) (f a) (f b) := by
  obtain ⟨r, c, rows, cols, hr, hc⟩ := h
  exact ⟨f ∘ r, f ∘ c, fun i ↦ (hf.tendsto _).comp (rows i),
    fun j ↦ (hf.tendsto _).comp (cols j), (hf.tendsto _).comp hr, (hf.tendsto _).comp hc⟩

-- Two unit-interval arrays admit all four iterated limits on the same sequence of indices.
example (u v : ℕ → ℕ → I) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a b c d : I,
    HasIteratedLimits (fun i j ↦ u (φ i) (φ j)) a b ∧
    HasIteratedLimits (fun i j ↦ v (φ i) (φ j)) c d := by
  obtain ⟨φ, inc, a, b, h⟩ := common_extraction (fun i j ↦ (u i j, v i j))
  exact ⟨φ, inc, a.1, b.1, a.2, b.2, map_limits h continuous_fst, map_limits h continuous_snd⟩

private def stair (i j : ℕ) : ℝ := if i = j then (i : ℝ) else if i < j then 0 else 1

-- An unbounded diagonal does not affect the forward extraction from known iterated limits.
example : HasIteratedLimits stair 0 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, i < j →
    stair (φ i) (φ j) < 1/4 ∧ 3/4 < stair (φ j) (φ i) := by
  have h : HasIteratedLimits stair 0 1 := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_, ?_, tendsto_const_nhds, tendsto_const_nhds⟩
    · intro i; apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with j hij; simp [stair,hij,hij.ne]
    · intro j; apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop j] with i hji; simp [stair,hji.ne',hji.not_gt]
  exact ⟨h, extract_triangles h (by norm_num) (by norm_num)⟩

private def striped (i j : ℕ) : ℝ :=
  if i < j then (if j % 2 = 0 then 0 else 1) else (if i % 2 = 0 then 4 else 3)

private lemma striped_range (i j : ℕ) : striped i j ∈ Icc (0 : ℝ) 4 := by
  unfold striped; split_ifs <;> constructor <;> norm_num

private lemma four_bound (i j : ℕ) : |striped i j| ≤ 4 := by
  rw [abs_of_nonneg (striped_range i j).1]; exact (striped_range i j).2

-- Uniform bounds on the two triangles yield a gap exceeding one despite the oscillating stripes.
example : ∃ r c : ℕ → ℕ, StrictMono r ∧ StrictMono c ∧ ∃ a b : ℝ,
    HasIteratedLimits (fun i j ↦ striped (r i) (c j)) a b ∧ 1 < b-a := by
  apply (gap_iff_separated four_bound 1).mpr
  refine ⟨id, id, strictMono_id, strictMono_id, 1, 3, by norm_num, ?_⟩
  intro i j hij; dsimp [striped]; simp only [ite_eq_left hij, ite_eq_right hij.not_gt]
  split_ifs <;> constructor <;> norm_num

-- A gap strictly greater than four would require a separation no pair of entries can meet.
example : ¬ ∃ r c : ℕ → ℕ, StrictMono r ∧ StrictMono c ∧ ∃ a b : ℝ,
    HasIteratedLimits (fun i j ↦ striped (r i) (c j)) a b ∧ 4 < b-a := by
  intro h
  obtain ⟨r,c,_,_,p,q,gap,sep⟩ := (gap_iff_separated four_bound 4).mp h
  obtain ⟨lo, hi⟩ := sep 0 1 (by decide)
  norm_num at gap
  linarith [(striped_range (r 0) (c 1)).1, (striped_range (r 1) (c 0)).2]

-- Jiří Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.13, p. 244: retain both inner-limit
-- assumptions and reuse the joint-limit theorem to identify both outer limits with L.
example {u : ℕ → ℕ → ℝ} {r c : ℕ → ℝ} {L : ℝ}
    (joint : Tendsto (fun ij : ℕ × ℕ ↦ u ij.1 ij.2) (atTop ×ˢ atTop) (𝓝 L))
    (row : ∀ i, Tendsto (u i) atTop (𝓝 (r i)))
    (col : ∀ j, Tendsto (fun i ↦ u i j) atTop (𝓝 (c j))) :
    Tendsto r atTop (𝓝 L) ∧ Tendsto c atTop (𝓝 L) ∧ HasIteratedLimits u L L := by
  obtain ⟨hr,hc⟩ := Real.tendsto_iterated_of_tendsto_prod joint row col
  exact ⟨hr,hc,r,c,row,col,hr,hc⟩

-- In addition, a joint limit for a bounded array precludes strict triangular separation even
-- when the selected rows and columns are indexed by different subsequences.
example {u : ℕ → ℕ → ℝ} {M L : ℝ} (bound : ∀ i j, |u i j| ≤ M)
    (joint : Tendsto (fun ij : ℕ × ℕ ↦ u ij.1 ij.2) (atTop ×ˢ atTop) (𝓝 L)) :
    ¬ ∃ r c : ℕ → ℕ, StrictMono r ∧ StrictMono c ∧ ∃ p q : ℝ, (0 : ℝ) < q-p ∧
      ∀ i j : ℕ, i < j → u (r i) (c j) ≤ p ∧ q ≤ u (r j) (c i) := by
  intro H; obtain ⟨r,c,hr,hc,a,b,⟨R,C,rows,cols,hR,hC⟩,gap⟩ := (gap_iff_separated bound 0).mpr H
  have sub : Tendsto (fun ij : ℕ × ℕ ↦ u (r ij.1) (c ij.2)) (atTop ×ˢ atTop) (𝓝 L) :=
    joint.comp (hr.tendsto_atTop.prodMap hc.tendsto_atTop)
  obtain ⟨A,B⟩ := Real.tendsto_iterated_of_tendsto_prod sub rows cols
  rw [tendsto_nhds_unique hR A, tendsto_nhds_unique hC B, sub_self] at gap
  exact gap.false

private def escaping (i j : ℕ) : ℝ := if i < j then -(j : ℝ) else i

-- Without boundedness the triangles can be separated but every row of every submatrix still
-- escapes to minus infinity. No finite row limit survives further extraction.
example : (∀ i j : ℕ, i < j → escaping i j ≤ -1 ∧ 1 ≤ escaping j i) ∧
    ¬ ∃ r c : ℕ → ℕ, StrictMono r ∧ StrictMono c ∧ ∃ a b : ℝ,
      HasIteratedLimits (fun i j ↦ escaping (r i) (c j)) a b := by
  constructor
  · intro i j hij; have hj : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    simp [escaping, hij, hij.not_gt, hj]
  · rintro ⟨r,c,_,hc,a,b,R,C,rows,_,_,_⟩
    have T : Tendsto (fun j ↦ -(c j : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hc.tendsto_atTop)
    have E : Tendsto (fun j ↦ escaping (r 0) (c j)) atTop atBot := by
      apply T.congr'; filter_upwards [eventually_gt_atTop (r 0)] with j hj
      rw [escaping, ite_eq_left (hj.trans_le (hc.id_le j))]
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_neg_atBot_atTop.comp E) (-(R 0)) (rows 0).neg
