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

public import MathlibExt.Analysis.ErdosProblem1048.Refutation
import MathlibExt.Analysis.Complex.LemniscateComponentZero
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

/-!
# A large component of a strict polynomial sublevel set

For a monic polynomial with roots in the closed disk of radius `0 < r ≤ 1`, one component of the
open unit sublevel set has diameter greater than `2 - r`.

Reflect the nonzero roots across the unit circle. Near zero the reflected polynomial takes
values of modulus less than one, unless all roots were zero. A single component of the original
open set meets these points arbitrarily close to zero and reaches beyond the unit circle. The
component itself need not contain zero when `r = 1`.

The reflected product was suggested by proof pointer (1) in Erdős Problems AI,
[Theorem 3](https://erdosproblems.ai/wiki/library/analysis/pommerenke_1961_metric_properties_complex_polynomials/theorem_3).
That entry discusses the closed sublevel set. Here we select a component of the open set directly.
-/

open Metric Polynomial Set
open scoped ComplexConjugate

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

-- Retain multiplicities. A root at zero contributes a constant factor.
private noncomputable def reflected (f : ℂ[X]) : ℂ[X] :=
  (f.roots.map fun a => 1 - C (conj a) * X).prod

private lemma eval_reflected (f : ℂ[X]) (z : ℂ) :
    (reflected f).eval z = (f.roots.map fun a => 1 - conj a * z).prod := by
  simp only [reflected, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
    eval_one, eval_mul, eval_C, eval_X]

private lemma eval_reflected_zero (f : ℂ[X]) : (reflected f).eval 0 = 1 := by
  simp [eval_reflected]

private lemma reflected_degree_pos {f : ℂ[X]} {a : ℂ} (ha : a ∈ f.roots) (hne : a ≠ 0) :
    0 < (reflected f).natDegree := by
  have hroot : (reflected f).eval (conj a)⁻¹ = 0 := by
    rw [eval_reflected]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, by simp [hne]⟩)
  have h : reflected f ≠ 0 := by
    intro he
    have h₀ := eval_reflected_zero f
    simp [he] at h₀
  exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root h hroot)

private lemma reflected_ne_zero {f : ℂ[X]} (hroots : ∀ a ∈ f.roots, ‖a‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) : (reflected f).eval z ≠ 0 := by
  rw [eval_reflected]
  apply Multiset.prod_ne_zero
  intro hm
  obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hm
  have hlt : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg z) (hroots a ha)).trans_lt hz
  rw [← sub_eq_zero.mp he, norm_one] at hlt
  exact lt_irrefl _ hlt

private lemma factor_le_reflected {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z - a‖ ≤ ‖1 - conj a * z‖ := by
  have he : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← sub_nonneg, he]
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz))

private lemma norm_le_reflected {f : ℂ[X]} (hm : f.Monic) (hroots : ∀ a ∈ f.roots, ‖a‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f.eval z‖ ≤ ‖(reflected f).eval z‖ := by
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm z, eval_reflected,
    Multiset.norm_prod_map, Multiset.norm_prod_map]
  exact Multiset.prod_map_le_prod_map₀ (fun a => ‖z - a‖) (fun a => ‖1 - conj a * z‖)
    (fun _ _ => norm_nonneg _) (fun a ha => factor_le_reflected (hroots a ha) hz)

private lemma inner_ball_subset {f : ℂ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    {r : ℝ} (hr : 0 ≤ r) (hroots : ∀ a ∈ f.roots, ‖a‖ ≤ r) :
    ball (0 : ℂ) (1 - r) ⊆ openLevelSet f := by
  intro z hz
  have hsum : ‖z‖ + r < 1 := lt_sub_iff_add_lt.mp (mem_ball_zero_iff.mp hz)
  change ‖f.eval z‖ < 1
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm z, Multiset.norm_prod_map]
  have h := Multiset.prod_map_le_prod_map₀ (s := f.roots) (fun a => ‖z - a‖)
    (fun _ => ‖z‖ + r) (fun _ _ => norm_nonneg _)
    (fun a ha => (norm_sub_le z a).trans (add_le_add le_rfl (hroots a ha)))
  rw [Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree] at h
  exact h.trans_lt (pow_lt_one₀ (add_nonneg (norm_nonneg z) hr) hsum hd.ne')

-- The preimage of an open disk under a nonconstant polynomial approaches every point
-- mapping to its boundary. Restrict to the unit disk in the source as well.
private lemma near_zero {q : ℂ[X]} (hd : 0 < q.natDegree) (hq : q.eval 0 = 1) :
    (0 : ℂ) ∈ closure (openLevelSet q ∩ ball 0 1) := by
  have hpre : openLevelSet q = q.eval ⁻¹' ball (0 : ℂ) 1 := by
    ext z
    simp [openLevelSet, mem_ball]
  have hcl : (0 : ℂ) ∈ closure (openLevelSet q) := by
    rw [hpre]
    apply (q.isOpenQuotientMap_eval hd.ne').isOpenMap.preimage_closure_subset_closure_preimage
    rw [Set.mem_preimage, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hq, norm_one]
  refine _root_.mem_closure_iff.mpr fun V hV h₀ => ?_
  obtain ⟨z, ⟨hz, hb⟩, hqz⟩ := _root_.mem_closure_iff.mp hcl (V ∩ ball 0 1)
    (hV.inter isOpen_ball) ⟨h₀, mem_ball_self zero_lt_one⟩
  exact ⟨z, hz, hqz, hb⟩

-- Only finitely many components can meet H, since every component contains a root.
private lemma select_component {f : ℂ[X]} (hd : 0 < f.natDegree) {H : Set ℂ}
    (hsub : H ⊆ openLevelSet f) (hnear : (0 : ℂ) ∈ closure H) :
    ∃ a ∈ openLevelSet f, (0 : ℂ) ∈ closure (connectedComponentIn (openLevelSet f) a) ∧
      (H ∩ connectedComponentIn (openLevelSet f) a).Nonempty := by
  classical
  let V (a : ℂ) := H ∩ connectedComponentIn (openLevelSet f) a
  have hcover : H ⊆ ⋃ a ∈ f.roots.toFinset, V a := by
    intro z hz
    have hzF := hsub hz
    obtain ⟨a, ha, hfa⟩ := exists_eval_eq_zero_of_mem_componentsIn hd (c := 1)
      (T := connectedComponentIn (openLevelSet f) z) ⟨z, hzF, rfl⟩
    have hm : a ∈ f.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots (ne_zero_of_natDegree_gt hd)).mpr hfa)
    refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hm, hz, ?_⟩⟩
    rw [← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn hzF
  have h := closure_mono hcover hnear
  rw [Finset.closure_biUnion] at h
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  obtain ⟨_, hva⟩ := mem_iUnion.mp ha
  have hv : (V a).Nonempty := closure_nonempty_iff.mp ⟨0, hva⟩
  exact ⟨a, connectedComponentIn_nonempty_iff.mp (hv.mono inter_subset_right),
    closure_mono inter_subset_right hva, hv⟩

-- A component is relatively closed in its ambient set.
private lemma in_component_of_mem_closure {F : Set ℂ} {a z : ℂ} (ha : a ∈ F)
    (hz : z ∈ F) (hcl : z ∈ closure (connectedComponentIn F a)) :
    z ∈ connectedComponentIn F a := by
  let U := connectedComponentIn F a
  have hp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hp' : IsPreconnected (closure U ∩ F) :=
    hp.subset_closure (subset_inter subset_closure (connectedComponentIn_subset F a))
      inter_subset_left
  exact hp'.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn ha), ha⟩
    inter_subset_right ⟨hcl, hz⟩

-- If the selected component were confined to the closed disk, it would contain an entire
-- open sublevel component of the reflected polynomial, hence one of its zeros.
private lemma extends_beyond_disk {f : ℂ[X]} (hm : f.Monic)
    (hroots : ∀ a ∈ f.roots, ‖a‖ ≤ 1) (hd : 0 < (reflected f).natDegree)
    {a x : ℂ} (ha : a ∈ openLevelSet f) (hx : x ∈ connectedComponentIn (openLevelSet f) a)
    (hxq : x ∈ openLevelSet (reflected f)) :
    ∃ y ∈ connectedComponentIn (openLevelSet f) a, 1 < ‖y‖ := by
  let U := connectedComponentIn (openLevelSet f) a
  let T := connectedComponentIn (openLevelSet (reflected f)) x
  have hF : IsOpen (openLevelSet f) := isOpen_lt f.continuous.norm continuous_const
  have hU : IsOpen U := hF.connectedComponentIn
  by_contra h
  have hb : U ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hlt => h ⟨z, hz, hlt⟩)
  have hcl := closure_minimal hb isClosed_closedBall
  have hTU : T ⊆ U := by
    have hp : IsPreconnected T := isPreconnected_connectedComponentIn
    refine hp.subset_of_closure_inter_subset hU ⟨x, mem_connectedComponentIn hxq, hx⟩ ?_
    rintro z ⟨hz, hzT⟩
    have hqz : ‖(reflected f).eval z‖ < 1 :=
      connectedComponentIn_subset (openLevelSet (reflected f)) x hzT
    have hfz : z ∈ openLevelSet f :=
      (norm_le_reflected hm hroots (mem_closedBall_zero_iff.mp (hcl hz))).trans_lt hqz
    exact in_component_of_mem_closure ha hfz hz
  have hu : U ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal hb hU
  obtain ⟨z, hz, hzero⟩ := exists_eval_eq_zero_of_mem_componentsIn hd (c := 1)
    (T := T) ⟨x, hxq, rfl⟩
  exact reflected_ne_zero hroots (mem_ball_zero_iff.mp (hu (hTU hz))) hzero

-- At radius zero the open ball is empty. The needed point then comes from the choice of
-- component, without any appeal to the closure of that ball.
private lemma inner_closedBall_subset {F : Set ℂ} {a : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ball (0 : ℂ) t ⊆ F) (hz : (0 : ℂ) ∈ closure (connectedComponentIn F a)) :
    closedBall (0 : ℂ) t ⊆ closure (connectedComponentIn F a) := by
  rcases ht.eq_or_lt with he | ht'
  · rw [← he, closedBall_zero]
    exact singleton_subset_iff.mpr hz
  obtain ⟨w, hw, hw'⟩ := _root_.mem_closure_iff.mp hz (ball 0 t) isOpen_ball (mem_ball_self ht')
  rw [← closure_ball _ ht'.ne', connectedComponentIn_eq hw']
  exact closure_mono ((convex_ball _ _).isPreconnected.subset_connectedComponentIn hw hb)

private lemma ediam_gt_of_opposite_point {U : Set ℂ} {r : ℝ} (hr : r ≤ 1)
    (hb : closedBall (0 : ℂ) (1 - r) ⊆ closure U) {y : ℂ} (hy : y ∈ U) (hy' : 1 < ‖y‖) :
    ENNReal.ofReal (2 - r) < Metric.ediam U := by
  let b := (1 - r) / ‖y‖
  have hb₀ : 0 ≤ b := div_nonneg (sub_nonneg.mpr hr) (norm_nonneg _)
  have hby : b * ‖y‖ = 1 - r := div_mul_cancel₀ _ (zero_lt_one.trans hy').ne'
  have hw : -(b • y) ∈ closure U := by
    apply hb
    rw [mem_closedBall_zero_iff, norm_neg, norm_smul_of_nonneg hb₀, hby]
  have he : y + b • y = (1 + b) • y := by rw [add_smul, one_smul]
  have hdist : 2 - r < dist y (-(b • y)) := by
    rw [dist_eq_norm, sub_neg_eq_add, he, norm_smul_of_nonneg (add_nonneg zero_le_one hb₀),
      add_mul, one_mul, hby]
    linarith
  have hle := Metric.edist_le_ediam_of_mem (subset_closure hy) hw
  rw [edist_dist, Metric.ediam_closure] at hle
  have hn : 0 ≤ 2 - r := by linarith
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).mpr hdist) hle

@[expose] public section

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

/-- **Some sublevel component has diameter above 2 - r when r ≤ 1.**
For every real $r$ with $0 < r \le 1$ and every monic polynomial $f \in \mathbb{C}[X]$ of degree at
least $1$ all of whose roots $z$ satisfy $|z| \le r$, some connected component of the strict
sublevel set $\{ z \in \mathbb{C} : |f(z)| < 1 \}$ has diameter strictly greater than $2 - r$.
Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when $0 < r \le 1$, the set
$\{ z : |f(z)| < 1 \}$ has a connected component of diameter greater than $2 - r$. -/
public theorem positiveLeOne_holds : positiveLeOne := by
  intro r hr₀ hr₁ f hm hdeg hroots
  have hd : 0 < f.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le zero_lt_one hdeg)
  by_cases h : ∃ a ∈ f.roots, a ≠ 0
  · obtain ⟨a, ha, hne⟩ := h
    have hq := reflected_degree_pos ha hne
    have hu : ∀ w ∈ f.roots, ‖w‖ ≤ 1 := fun w hw => (hroots w hw).trans hr₁
    have hsub : openLevelSet (reflected f) ∩ ball (0 : ℂ) 1 ⊆ openLevelSet f := by
      rintro z ⟨hz, hb⟩
      exact (norm_le_reflected hm hu (mem_ball_zero_iff.mp hb).le).trans_lt hz
    obtain ⟨w, hw, hcl, x, ⟨hxq, _⟩, hx⟩ :=
      select_component hd hsub (near_zero hq (eval_reflected_zero f))
    obtain ⟨y, hy, hy'⟩ := extends_beyond_disk hm hu hq hw hx hxq
    have hb := inner_closedBall_subset (sub_nonneg.mpr hr₁) (inner_ball_subset hm hd hr₀.le hroots)
      hcl
    exact ⟨w, hw, ediam_gt_of_opposite_point hr₁ hb hy hy'⟩
  · have hzero : ∀ a ∈ f.roots, ‖a‖ ≤ 0 := by
      intro a ha
      have he : a = 0 := Classical.byContradiction fun hne => h ⟨a, ha, hne⟩
      rw [he, norm_zero]
    have hb : ball (0 : ℂ) 1 ⊆ openLevelSet f := by
      simpa only [sub_zero] using inner_ball_subset hm hd le_rfl hzero
    have hc := (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (mem_ball_self zero_lt_one) hb
    refine ⟨0, hb (mem_ball_self zero_lt_one), lt_of_lt_of_le ?_ (Metric.ediam_mono hc)⟩
    have hle : ENNReal.ofReal (Metric.diam (ball (0 : ℂ) 1)) ≤
        Metric.ediam (ball (0 : ℂ) 1) := ENNReal.ofReal_toReal_le
    rw [Metric.diam_ball_eq _ zero_le_one, mul_one] at hle
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (sub_lt_self _ hr₀)) hle

end

end MathlibExt.Analysis.ErdosProblem1048Wanted
