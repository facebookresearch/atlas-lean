/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.IntervalGraphClosure
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Metric Function MathlibExt.IntervalGraphs
open scoped Topology ENNReal

namespace IntervalGraphClosureTest

private abbrev I := Icc (0 : ℝ) 1
private abbrev G (f : ℝ → ℝ) := (fun t ↦ (t, f t)) '' I
private abbrev LimitGraph (K : Set (ℝ × ℝ)) := ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧
  Tendsto (fun n ↦ hausdorffEDist (G (f n)) K) atTop (𝓝 0)

-- The whole square is a graph limit. At any finite tolerance one may pin either endpoint
-- to a chosen height and still realize *every* height near *every* abscissa.
example {A B : ℝ} (ha : A ∈ I) (hb : B ∈ I) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = A ∧ f 1 = B ∧ (∀ t ∈ I, f t ∈ I) ∧
      ∀ x ∈ I, ∀ y ∈ I, ∃ t ∈ I, f t = y ∧ dist x t < ε := by
  have h (x : ℝ) (hx : x ∈ I) : {y | (x,y) ∈ I ×ˢ I} = I := by
    ext y; change (x ∈ I ∧ y ∈ I) ↔ y ∈ I; simp only [hx, true_and]
  obtain ⟨f,cf,fa,fb,back,hit⟩ := horizontal_interpolation (I ×ˢ I)
    (isCompact_Icc.prod isCompact_Icc) (fun x hx ↦ ⟨0,hx,by norm_num⟩)
    (fun x hx ↦ by rw [h x hx]; exact ordConnected_Icc)
    ⟨by norm_num,ha⟩ ⟨by norm_num,hb⟩ he
  refine ⟨f,cf,fa,fb,fun t ht ↦ ?_,fun x hx y hy ↦ hit x hx y ⟨hx,hy⟩⟩
  obtain ⟨_,_,kt,_⟩ := back t ht; exact kt.2

-- A pair of horizontal strips of zero thickness has full projection, but the gap in
-- each fiber is enough to exclude it, independently of the endpoint values.
example : ¬ LimitGraph (I ×ˢ ({0, 1} : Set ℝ)) := by
  intro H; have hc : IsCompact ({0,1} : Set ℝ) := isCompact_singleton.insert 0
  have h := (hausdorff_limit_iff _ (isCompact_Icc.prod hc) (fun _ hz ↦ hz.1)).mp H
    0 (by norm_num)
  have hh := h.2.out (x := 0) (by simp) (y := 1) (by simp) (show (1/2 : ℝ) ∈ I by norm_num)
  norm_num at hh

-- Interval fibers alone do not guarantee full projection: even the point (0,0) cannot
-- be the limit of graphs on [0,1].
example : ¬ LimitGraph ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := by
  intro h
  have H := (hausdorff_limit_iff _ isCompact_singleton (by rintro _ ⟨⟩; norm_num)).mp h
    1 (by norm_num)
  obtain ⟨y,hy⟩ := H.1; norm_num at hy

private abbrev spikeSet := (I ×ˢ ({0} : Set ℝ)) ∪ (({0} : Set ℝ) ×ˢ I)
private lemma spikeCompact : IsCompact spikeSet :=
  (isCompact_Icc.prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc)
private lemma spikeFibers (x : ℝ) (hx : x ∈ I) :
    (∃ y, (x,y) ∈ spikeSet) ∧ OrdConnected {y | (x,y) ∈ spikeSet} := by
  refine ⟨⟨0,Or.inl ⟨hx,rfl⟩⟩,?_⟩
  by_cases eq : x = 0
  · subst x; have e : {y | ((0:ℝ),y) ∈ spikeSet} = I := by
      ext y; simp [spikeSet]; rintro rfl; norm_num
    rw [e]; exact ordConnected_Icc
  · have e : {y | (x,y) ∈ spikeSet} = {0} := by ext y; simp [spikeSet,hx,eq]
    rw [e]; exact ordConnected_singleton

-- Joining the two separated levels at the left endpoint makes the whole set connected,
-- but does not repair the fiber over one. Global connectedness cannot replace fiberwise
-- connectedness in the classification.
example : let K := spikeSet ∪ (I ×ˢ ({1} : Set ℝ)); IsConnected K ∧ ¬ LimitGraph K := by
  intro K
  have connectedI : IsConnected I := isConnected_Icc zero_le_one
  have connectedSpike : IsConnected spikeSet := IsConnected.union
    ⟨(0,0),by norm_num [I]⟩ (connectedI.prod isConnected_singleton)
      (isConnected_singleton.prod connectedI)
  constructor
  · exact IsConnected.union ⟨(0,1),by norm_num [spikeSet,I]⟩ connectedSpike
      (connectedI.prod isConnected_singleton)
  · intro H
    have strip : ∀ z ∈ K, z.1 ∈ I := by
      rintro ⟨x,y⟩ (h|h)
      · rcases h with h | h
        · exact h.1
        · have e : x = 0 := h.1; rw [e]; norm_num
      · exact h.1
    have h := (hausdorff_limit_iff K (spikeCompact.union (isCompact_Icc.prod isCompact_singleton))
      strip).mp H 1 (by norm_num)
    have a : ((1:ℝ),(0:ℝ)) ∈ K := Or.inl (Or.inl ⟨by norm_num,rfl⟩)
    have b : ((1:ℝ),(1:ℝ)) ∈ K := Or.inr ⟨by norm_num,rfl⟩
    have bad := h.2.out a b (show (1/2 : ℝ) ∈ I by norm_num)
    change ((1:ℝ),(1/2:ℝ)) ∈ K at bad; norm_num [K,spikeSet,I] at bad

-- Lebl, Basic Analysis I, v6.3, §6.1, Exercise 6.1.10, p. 233. Continuous unit peaks at
-- distinct points can vanish pointwise but not uniformly. Their graphs here converge to
-- the horizontal base together with the *entire* unit spike at zero.
example : ∃ (f : ℕ → ℝ → ℝ) (z : ℕ → ℝ), StrictAnti z ∧ (∀ n, Continuous (f n)) ∧
    (∀ n, z n ∈ I ∧ f n (z n) = 1) ∧ (∀ x ∈ I, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
    ¬ TendstoUniformlyOn f 0 atTop I ∧
    Tendsto (fun n ↦ hausdorffEDist (G (f n)) spikeSet) atTop (𝓝 0) := by
  let r (n : ℕ) : ℝ := 1/(n+1)
  have pos n : 0 < r n := by dsimp [r]; positivity
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f cf at0 _ back hit using fun n ↦ horizontal_interpolation spikeSet spikeCompact
    (fun x hx ↦ (spikeFibers x hx).1) (fun x hx ↦ (spikeFibers x hx).2)
    (A := 0) (B := 0) (Or.inl ⟨by norm_num,rfl⟩) (Or.inl ⟨by norm_num,rfl⟩) (pos n)
  have top : ((0:ℝ),(1:ℝ)) ∈ spikeSet := Or.inr ⟨rfl,by norm_num⟩
  choose z iz peak close using fun n ↦ hit n 0 (by norm_num) 1 top
  have zp n : 0 < z n := lt_of_le_of_ne (iz n).1 (by
    intro e; have p := peak n; rw [← e, at0] at p; norm_num at p)
  have zb n : z n < r n := by simpa [Real.dist_eq, abs_of_pos (zp n)] using close n
  have point (x : ℝ) (hx : x ∈ I) : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    rcases hx.1.eq_or_lt with e | px
    · rw [← e]; simpa only [at0] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop))
    apply tendsto_const_nhds.congr'; filter_upwards [small.eventually_lt_const px] with n hn
    obtain ⟨t,_,h,dt⟩ := back n x hx
    rcases h with h | h
    · exact h.2.symm
    · have e : t = 0 := h.1; rw [e, Real.dist_eq, sub_zero, abs_of_pos px] at dt; linarith
  have H n : hausdorffEDist (G (f n)) spikeSet ≤ ENNReal.ofReal (r n) := by
    apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x,hx,rfl⟩; obtain ⟨t,_,kt,dt⟩ := back n x hx
      exact ⟨_,kt,(edist_le_ofReal (pos n).le).mpr (max_le dt.le (by simp [(pos n).le]))⟩
    · rintro ⟨x,y⟩ h; have hx : x ∈ I := h.elim (fun z ↦ z.1) (fun z ↦ by
        have e : x = 0 := z.1; rw [e]; norm_num)
      obtain ⟨t,ht,e,dt⟩ := hit n x hx y h
      refine ⟨_,mem_image_of_mem (fun t ↦ (t,f n t)) ht,(edist_le_ofReal (pos n).le).mpr ?_⟩
      rw [Prod.dist_eq]; simp [e,dt.le]
  have graphlim : Tendsto (fun n ↦ hausdorffEDist (G (f n)) spikeSet) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal small) (fun _ ↦ zero_le) H
  have next (n : ℕ) : ∃ k, n < k ∧ z k < z n := by
    obtain ⟨k,gt,lt⟩ := ((eventually_gt_atTop n).and (small.eventually_lt_const (zp n))).exists
    exact ⟨k,gt,(zb k).trans lt⟩
  choose step later lower using next
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step prev)
  have mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ later (φ n)
  refine ⟨fun n ↦ f (φ n), z ∘ φ, strictAnti_nat_of_succ_lt (fun n ↦ lower (φ n)),
    fun n ↦ cf (φ n), fun n ↦ ⟨iz _,peak _⟩, fun x hx ↦ (point x hx).comp mono.tendsto_atTop,
    ?_, graphlim.comp mono.tendsto_atTop⟩
  intro unif; obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp unif 1 zero_lt_one).exists
  have bad := hn _ (iz (φ n)); rw [peak] at bad; norm_num [Real.dist_eq] at bad

end IntervalGraphClosureTest
