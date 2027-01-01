/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.IndelStateDeviationCorrelation

/-!
# Tests for the expected state-deviation correlation under an indel process

* On the constant noise `1` every clock of positive rate rings at once. The recursion then deletes
  the site, inserts a site of state `0`, or flips the state for ever; in the last case there is no
  eventual descendant list, and `siteDescs` is the unresolved site.
* Without events, every sequence of the fork is the root sequence. With a pure-death probe edge,
  the integrability hypotheses of `expected_deviationCorrelation` hold, and the theorem gives the
  survival probability `exp (-t₁)` and the variance `k / 4` of the number of zeros of the root.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.IndelStateDeviationCorrelationWanted
open scoped unitInterval

/-- A clock of rate `0` never rings before the horizon. -/
private theorem expClock_rate_zero (z : I) (t : ℝ) : expClock z 0 t = t + 1 := by
  simp [expClock]

private theorem expClock_draw_one (t : ℝ) : expClock 1 1 t = 0 := by
  norm_num [expClock]

/-! ### Constant noise -/

section ConstantNoise

variable (b : ForkBranch) (site addr step : ℕ) {t : ℝ}

/-- An immediate deletion. -/
example (ht : 0 ≤ t) (s : Bool) (f : ℕ) :
    truncatedSiteDescs (fun _ => 1) b site 0 1 0 t s addr step (f + 1) = [] := by
  have h : 0 ≤ t + 1 := by linarith
  have h' : ¬t + 1 ≤ 0 := by linarith
  simp [truncatedSiteDescs, expClock_rate_zero, expClock_draw_one, h, h', ht.not_gt]

/-- An immediate insertion: the draw `1` gives state `0`, and the new site is on the right. -/
example (ht : 0 ≤ t) (s : Bool) :
    truncatedSiteDescs (fun _ => 1) b site 0 0 1 t s addr step 1 = [s, false] := by
  have h : 0 ≤ t + 1 := by linarith
  have h' : ¬t + 1 ≤ 0 := by linarith
  norm_num [truncatedSiteDescs, expClock_rate_zero, expClock_draw_one, h, h', ht.not_gt]

private theorem truncatedSiteDescs_flip (ht : 0 ≤ t) (s : Bool) (f : ℕ) :
    truncatedSiteDescs (fun _ => 1) b site 1 0 0 t s addr step (f + 1) =
      truncatedSiteDescs (fun _ => 1) b site 1 0 0 t (!s) addr (step + 1) f := by
  have h : 0 ≤ t + 1 := by linarith
  simp [truncatedSiteDescs, expClock_rate_zero, expClock_draw_one, h, ht.not_gt]

private theorem truncatedSiteDescs_flips (ht : 0 ≤ t) (f : ℕ) : ∀ (s : Bool) (step : ℕ),
    truncatedSiteDescs (fun _ => 1) b site 1 0 0 t s addr step f = [xor s (decide (Odd f))] := by
  induction f with
  | zero => intro s step; simp [truncatedSiteDescs]
  | succ f ih =>
    intro s step
    rw [truncatedSiteDescs_flip b site addr step ht, ih]
    by_cases hf : Odd f <;> simp [Nat.odd_add_one, hf]

/-- Endless flips give no eventual descendant list, so the site stays unresolved. -/
example (ht : 0 ≤ t) (s : Bool) :
    siteDescs (fun _ => 1) b site 1 0 0 t s addr step = [s] := by
  unfold siteDescs
  refine dite_eq_right ?_
  rintro ⟨g, f₀, h⟩
  have h₁ := h f₀ le_rfl
  have h₂ := h (f₀ + 1) (Nat.le_succ f₀)
  rw [truncatedSiteDescs_flips b site addr ht, ← h₁, truncatedSiteDescs_flips b site addr ht] at h₂
  by_cases hf : Odd f₀ <;> cases s <;> simp [Nat.odd_add_one, hf] at h₂

end ConstantNoise

/-! ### No events on the fork, and pure death on the probe -/

/-- If the recursion is constant from fuel `1` on, that constant is the descendant list. -/
private theorem siteDescs_eq_of_succ {u : IndelNoise} {b : ForkBranch} {site : ℕ}
    {nu mu lam t : ℝ} {s : Bool} {addr step : ℕ} {g : List Bool}
    (h : ∀ f, truncatedSiteDescs u b site nu mu lam t s addr step (f + 1) = g) :
    siteDescs u b site nu mu lam t s addr step = g := by
  unfold siteDescs
  split_ifs with hs
  · exact (hs.choose_spec.choose_spec _ (Nat.le_succ _)).symm.trans (h _)
  · exact absurd ⟨g, 1, fun f hf => Nat.sub_add_cancel hf ▸ h (f - 1)⟩ hs

private theorem evolveEdge_rate_zero (u : IndelNoise) (b : ForkBranch) (t : ℝ) (l : List Bool) :
    evolveEdge u b 0 0 0 t l = l := by
  have h : ∀ j s, siteDescs u b j 0 0 0 t s 0 0 = [s] := fun j s =>
    siteDescs_eq_of_succ fun f => by simp [truncatedSiteDescs, expClock_rate_zero]
  simp only [evolveEdge, h, ← List.map_eq_flatMap]
  exact List.ext_getElem (by simp) fun j h₁ h₂ => by simp [h₂]

private theorem singleSiteCount_pure_death (u : IndelNoise) (t : ℝ) :
    singleSiteCount ForkBranch.probe 0 1 0 t false u =
      if t < expClock (u (ForkBranch.probe, 0, 0, 0, 1)) 1 t then 1 else 0 := by
  have h : siteDescs u ForkBranch.probe 0 0 1 0 t false 0 0 =
      if t < expClock (u (ForkBranch.probe, 0, 0, 0, 1)) 1 t then [false] else [] :=
    siteDescs_eq_of_succ fun f => by
      simp only [truncatedSiteDescs, expClock_rate_zero]
      split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> first | rfl | (exfalso; grind)
  rw [singleSiteCount, h]
  split_ifs <;> rfl

private theorem leafDevs_rate_zero (k : ℕ) (tu t : ℝ) :
    leafDevA k 0 0 0 tu 0 0 0 t = rootDev k ∧ leafDevB k 0 0 0 tu 0 0 0 t = rootDev k := by
  constructor <;> funext u <;>
    simp [leafDevA, leafDevB, leafSeqA, leafSeqB, stemSeq, evolveEdge_rate_zero, seqDev, rootDev,
      rootZeroCount]

private instance instIsProbabilityMeasureNoiseLaw : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw; infer_instance

/-- The hypotheses of the theorem hold in this case, and its first and sixth conclusions are the
survival probability of a pure death process and the variance of a binomial count. -/
example (k : ℕ) {tu ta tb t₁ : ℝ} (htu : 0 < tu) (hta : 0 < ta) (htb : 0 < tb) (ht₁ : 0 < t₁) :
    ∫ ω, (if t₁ < expClock (ω (ForkBranch.probe, 0, 0, 0, 1)) 1 t₁ then (1 : ℝ) else 0)
      ∂noiseLaw = Real.exp (-t₁) ∧
    ∫ ω, rootDev k ω ^ 2 ∂noiseLaw = k / 4 := by
  have hcount : (fun ω => (singleSiteCount ForkBranch.probe 0 1 0 t₁ false ω : ℝ)) =
      fun ω => if t₁ < expClock (ω (ForkBranch.probe, 0, 0, 0, 1)) 1 t₁ then (1 : ℝ) else 0 := by
    funext ω
    rw [singleSiteCount_pure_death]
    split_ifs <;> simp
  have hclock : Measurable fun ω : IndelNoise =>
      expClock (ω (ForkBranch.probe, 0, 0, 0, 1)) 1 t₁ := by
    have : ∀ z : I, expClock z 1 t₁ = -Real.log z := fun z => by simp [expClock]
    simp only [this]
    exact (Real.measurable_log.comp (measurable_pi_apply _).subtype_coe).neg
  have hLp (p : ENNReal) : MemLp
      (fun ω => (singleSiteCount ForkBranch.probe 0 1 0 t₁ false ω : ℝ)) p noiseLaw := by
    rw [hcount]
    refine MemLp.of_bound (Measurable.ite (measurableSet_lt measurable_const hclock)
      measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    split_ifs <;> simp
  have hroot : Measurable (rootSeq k) := by
    have hite : ∀ x : ℝ, decide (x < 1 / 2) = if x < 1 / 2 then true else false := fun x => by
      split_ifs with h <;> simpa using h
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [rootSeq, hite]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _).subtype_coe measurable_const)
      measurable_const measurable_const
  have hdev : Integrable (fun ω => rootDev k ω * rootDev k ω) noiseLaw :=
    (Integrable.of_finite (f := fun s => stateDeviation k (rootZeroCount k s) *
      stateDeviation k (rootZeroCount k s)) (μ := noiseLaw.map (rootSeq k))).comp_measurable hroot
  have h := expected_deviationCorrelation k tu 0 0 0 ta 0 0 0 tb 0 0 0 t₁ 0 1 0 htu hta htb ht₁
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl zero_le_one le_rfl
    one_ne_zero (memLp_one_iff_integrable.mp (hLp 1)) (hLp 2)
    (by simpa only [(leafDevs_rate_zero k tu _).1, (leafDevs_rate_zero k tu _).2] using hdev)
    (by simpa only [(leafDevs_rate_zero k tu _).1, (leafDevs_rate_zero k tu _).2] using
      hdev.const_mul _)
  constructor
  · simpa [hcount, lengthGrowth] using h.1
  · simpa [corrStatistic, (leafDevs_rate_zero k tu _).1, (leafDevs_rate_zero k tu _).2,
      channelDecay, lengthGrowth, sq] using h.2.2.2.2.2.1
