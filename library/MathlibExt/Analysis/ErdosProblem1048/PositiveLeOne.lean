/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import MathlibExt.Analysis.Complex.LemniscateComponentZero

/-!
# A large component of a polynomial lemniscate (Erdős problem 1048)

For `0 < r ≤ 1`, a monic complex polynomial of positive degree with all its zeros in the closed
radius-`r` disc about `0` has a strict unit sublevel component of diameter greater than `2 - r`.
-/

@[expose] public section

open Polynomial Metric Set
open scoped ComplexConjugate

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The strict sublevel set `{z : |f(z)| < 1}`. -/
def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

/-- **Large sublevel component when all roots lie in a disc of radius at most 1.**
The statement that, for every real $r$ with $0 < r \le 1$ and every monic polynomial
$f \in \mathbb{C}[X]$ of degree at least $1$ all of whose roots $z$ satisfy $|z| \le r$, some
connected component of the strict sublevel set $\{ z \in \mathbb{C} : |f(z)| < 1 \}$ has diameter
strictly greater than $2 - r$. Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when $0 < r \le 1$, the set
$\{ z : |f(z)| < 1 \}$ has a connected component of diameter greater than $2 - r$. -/
def positiveLeOne : Prop :=
  ∀ (r : ℝ) (_hr₀ : 0 < r) (_hr₁ : r ≤ 1) (f : ℂ[X])
    (_hmonic : f.Monic) (_hdeg : f.degree ≥ 1) (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z)

private theorem inner_ball {f : ℂ[X]} {r : ℝ} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hroots : ∀ a ∈ f.roots, ‖a‖ ≤ r) : ball (0 : ℂ) (1 - r) ⊆ openLevelSet f := by
  intro z hz
  change ‖f.eval z‖ < 1
  by_cases hz' : z ∈ f.roots
  · rw [show f.eval z = 0 from (mem_roots hm.ne_zero).mp hz', norm_zero]
    exact zero_lt_one
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm, Multiset.norm_prod_map]
  rw [(IsAlgClosed.splits f).natDegree_eq_card_roots] at hd
  rw [← Multiset.prod_map_one (m := f.roots) (M := ℝ)]
  apply Multiset.prod_map_lt_prod_map (Multiset.card_pos.mp hd) _ _
  · exact fun a ha => norm_sub_pos_iff.mpr fun he => hz' (he ▸ ha)
  · intro a ha
    exact (norm_sub_le z a).trans_lt (by linarith [mem_ball_zero_iff.mp hz, hroots a ha])

private theorem exists_reflection {f : ℂ[X]} (hm : f.Monic) (h : ∀ a ∈ f.roots, ‖a‖ ≤ 1) :
    ∃ g : ℂ[X], g.eval 0 = 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, g.eval z ≠ 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖f.eval z‖ ≤ ‖g.eval z‖ := by
  let g := (f.roots.map fun a => 1 - X * C (conj a)).prod
  have heval (z : ℂ) : g.eval z = (f.roots.map fun a => 1 - z * conj a).prod := by
    simp only [g, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_one,
      eval_mul, eval_X, eval_C]
  refine ⟨g, by simp [heval], ?_, ?_⟩
  · intro z hz
    rw [heval]
    apply Multiset.prod_ne_zero
    intro hz'
    obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hz'
    have hlt : ‖z * conj a‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h a ha)).trans_lt (mem_ball_zero_iff.mp hz)
    rw [← sub_eq_zero.mp he, norm_one] at hlt
    exact lt_irrefl _ hlt
  · intro z hz
    rw [heval, (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm,
      Multiset.norm_prod_map, Multiset.norm_prod_map]
    apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
    intro a ha
    rw [norm_sub_rev 1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_one, map_one, mul_one]
    have hsq {u : ℂ} (hu : ‖u‖ ≤ 1) : 0 ≤ 1 - Complex.normSq u := by
      rw [Complex.normSq_eq_norm_sq]
      exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hu)
    linarith [mul_nonneg (hsq (mem_closedBall_zero_iff.mp hz)) (hsq (h a ha))]

private theorem component_near_zero {f g : ℂ[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hg₀ : g.eval 0 = 1) (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f.eval z‖ ≤ ‖g.eval z‖) :
    ∃ z ∈ openLevelSet f, z ∈ openLevelSet g ∧
      0 ∈ closure (connectedComponentIn (openLevelSet f) z) := by
  classical
  have hzero : 0 ∈ closure (openLevelSet g) := by
    rw [show openLevelSet g = g.eval ⁻¹' ball 0 1 by ext; simp [openLevelSet]]
    apply (g.isOpenQuotientMap_eval hg.ne').isOpenMap.preimage_closure_subset_closure_preimage
    rw [mem_preimage, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hg₀, norm_one]
  let S := ball (0 : ℂ) 1 ∩ openLevelSet g
  have hS : S ⊆ openLevelSet f := fun x hx => (hle x (ball_subset_closedBall hx.1)).trans_lt hx.2
  let U := fun a => connectedComponentIn (openLevelSet f) a ∩ S
  have hcover : S ⊆ ⋃ a ∈ f.roots.toFinset, U a := by
    intro x hx
    obtain ⟨a, ha, he⟩ := exists_eval_eq_zero_of_mem_componentsIn hf (c := 1)
      (T := connectedComponentIn (openLevelSet f) x) ⟨x, hS hx, rfl⟩
    refine mem_iUnion₂.mpr ⟨a, Multiset.mem_toFinset.mpr
      ((mem_roots (ne_zero_of_natDegree_gt hf)).mpr he), ?_, hx⟩
    rw [← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn (hS hx)
  have hcl := closure_mono hcover (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hzero⟩)
  rw [Finset.closure_biUnion] at hcl
  obtain ⟨a, -, ha⟩ := mem_iUnion₂.mp hcl
  obtain ⟨z, hz, hzs⟩ := closure_nonempty_iff.mp ⟨0, ha⟩
  refine ⟨z, hS hzs, hzs.2, ?_⟩
  rw [← connectedComponentIn_eq hz]
  exact closure_mono inter_subset_left ha

private theorem mem_component_of_mem_closure {s : Set ℂ} {x z : ℂ} (hz : z ∈ s)
    (hx : x ∈ s) (hc : x ∈ closure (connectedComponentIn s z)) : x ∈ connectedComponentIn s z := by
  have h : IsPreconnected (closure (connectedComponentIn s z) ∩ s) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset s z)) inter_subset_left
  exact h.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩
    inter_subset_right ⟨hc, hx⟩

private theorem component_crosses {f g : ℂ[X]} (hg : 0 < g.natDegree)
    (hne : ∀ z ∈ ball (0 : ℂ) 1, g.eval z ≠ 0)
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f.eval z‖ ≤ ‖g.eval z‖)
    {z : ℂ} (hz : z ∈ openLevelSet f) (hzg : z ∈ openLevelSet g) :
    ∃ w ∈ connectedComponentIn (openLevelSet f) z, 1 < ‖w‖ := by
  by_contra! hsmall
  let U := connectedComponentIn (openLevelSet f) z
  have ho : IsOpen U := (show IsOpen (openLevelSet f) from
    isOpen_lt f.continuous.norm continuous_const).connectedComponentIn
  have hU : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.mpr (hsmall w hw)
  have hsub : connectedComponentIn (openLevelSet g) z ⊆ U := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨z, mem_connectedComponentIn hzg, mem_connectedComponentIn hz⟩
    rintro x ⟨hx, hxg⟩
    have hx' := closure_minimal hU isClosed_closedBall hx
    exact mem_component_of_mem_closure hz ((hle x hx').trans_lt
      (connectedComponentIn_subset (openLevelSet g) z hxg)) hx
  obtain ⟨w, hw, he⟩ := exists_eval_eq_zero_of_mem_componentsIn hg (c := 1)
    (T := connectedComponentIn (openLevelSet g) z) ⟨z, hzg, rfl⟩
  have hi := ho.subset_interior_iff.mpr hU
  rw [interior_closedBall _ one_ne_zero] at hi
  exact hne w (hi (hsub hw)) he

private theorem large_ediam {s : Set ℂ} {r : ℝ} (hr : r ≤ 1) (hb : ball (0 : ℂ) (1 - r) ⊆ s)
    {z : ℂ} (hz : z ∈ s) (hc : 0 ∈ closure (connectedComponentIn s z))
    {w : ℂ} (hw : w ∈ connectedComponentIn s z) (hw' : 1 < ‖w‖) :
    ENNReal.ofReal (2 - r) < ediam (connectedComponentIn s z) := by
  have hcl : closedBall (0 : ℂ) (1 - r) ⊆ closure (connectedComponentIn s z) := by
    rcases hr.eq_or_lt with he | he
    · simpa [he] using hc
    have h0 := mem_ball_self (x := (0 : ℂ)) (sub_pos.mpr he)
    rw [← closure_ball _ (sub_pos.mpr he).ne', connectedComponentIn_eq
      (mem_component_of_mem_closure hz (hb h0) hc)]
    exact closure_mono (isPreconnected_ball.subset_connectedComponentIn h0 hb)
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans hw'
  let t := (1 - r) / ‖w‖
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr) hw₀.le
  have htw : t * ‖w‖ = 1 - r := div_mul_cancel₀ _ hw₀.ne'
  have hy : -(t • w) ∈ closedBall (0 : ℂ) (1 - r) := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg ht, htw]
  have hdist : dist w (-(t • w)) = ‖w‖ + (1 - r) := by
    rw [dist_eq_norm, sub_neg_eq_add, show w + t • w = (1 + t) • w by rw [add_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, htw]
  rw [← ediam_closure]
  refine lt_of_lt_of_le ?_ (edist_le_ediam_of_mem (subset_closure hw) (hcl hy))
  rw [edist_dist, hdist, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  linarith

private theorem large_of_disc {f : ℂ[X]} {r : ℝ} (hr : 0 < r) (hf : 0 < f.natDegree)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f.eval z‖ ≤ 1) :
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      ediam (connectedComponentIn (openLevelSet f) z) := by
  have hi : f.eval '' ball 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mpr (h z (ball_subset_closedBall hz))
  have ho := ((f.isOpenQuotientMap_eval hf.ne').isOpenMap _ isOpen_ball).subset_interior_iff.mpr hi
  rw [interior_closedBall _ one_ne_zero] at ho
  have hb : ball (0 : ℂ) 1 ⊆ openLevelSet f := fun z hz =>
    mem_ball_zero_iff.mp (ho (mem_image_of_mem _ hz))
  refine ⟨0, hb (mem_ball_self one_pos), lt_of_lt_of_le ?_ (ediam_mono
    (isPreconnected_ball.subset_connectedComponentIn (mem_ball_self one_pos) hb))⟩
  rw [← ENNReal.ofReal_toReal isBounded_ball.ediam_ne_top, ← diam, diam_ball_eq _ zero_le_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  linarith

/-- **Some sublevel component has diameter above 2 - r when r ≤ 1.**
For every real $r$ with $0 < r \le 1$ and every monic polynomial $f \in \mathbb{C}[X]$ of degree at
least $1$ all of whose roots $z$ satisfy $|z| \le r$, some connected component of the strict
sublevel set $\{ z \in \mathbb{C} : |f(z)| < 1 \}$ has diameter strictly greater than $2 - r$.
Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when $0 < r \le 1$, the set
$\{ z : |f(z)| < 1 \}$ has a connected component of diameter greater than $2 - r$. -/
public theorem positiveLeOne_holds : positiveLeOne := by
  intro r hr₀ hr₁ f hm hd hroots
  have hf := natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  obtain ⟨g, hg₀, hne, hle⟩ := exists_reflection hm (fun a ha => (hroots a ha).trans hr₁)
  rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
  · apply large_of_disc hr₀ hf
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hg
    simpa [eval_C, show c = 1 by simpa using hg₀] using hle
  obtain ⟨z, hz, hzg, hc⟩ := component_near_zero hf hg hg₀ hle
  obtain ⟨w, hw, hw'⟩ := component_crosses hg hne hle hz hzg
  exact ⟨z, hz, large_ediam hr₁ (inner_ball hm hf hroots) hz hc hw hw'⟩

end MathlibExt.Analysis.ErdosProblem1048Wanted
