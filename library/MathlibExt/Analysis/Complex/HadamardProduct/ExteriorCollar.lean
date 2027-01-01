/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# Complements of reciprocal images

Let a holomorphic injection on an open disk centered at zero fix zero. Remove the
reciprocals of the nonzero values on a smaller concentric closed disk of positive radius.
Every compact subset of the remaining domain is fixed pointwise by some continuous
map of the plane into the domain.
This gives paths and contracts loops without a boundary extension theorem.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

/-- The complex plane with the reciprocals of the nonzero elements of `s` removed. -/
@[expose] public def reciprocalDomain (s : Set ℂ) : Set ℂ := {z | ∀ w ∈ s, z * w ≠ 1}

variable {s t : Set ℂ} {z : ℂ}

namespace reciprocalDomain

/-- Zero belongs to the reciprocal domain of every set. -/
public lemma zero_mem (s : Set ℂ) : 0 ∈ reciprocalDomain s := by
  simp [reciprocalDomain]

/-- A nonzero point lies in the reciprocal domain exactly when its inverse is outside `s`. -/
public lemma mem_iff (hz : z ≠ 0) : z ∈ reciprocalDomain s ↔ z⁻¹ ∉ s := by
  constructor
  · intro h h'
    exact h _ h' (mul_inv_cancel₀ hz)
  · intro h w hw e
    exact h (((mul_eq_one_iff_inv_eq₀ hz).mp e).symm ▸ hw)

/-- Taking reciprocal domains reverses inclusion. -/
public lemma antitone (h : s ⊆ t) : reciprocalDomain t ⊆ reciprocalDomain s :=
  fun _ hz w hw => hz w (h hw)

/-- The reciprocal domain of a compact set is open. -/
public lemma isOpen (hs : IsCompact s) : IsOpen (reciprocalDomain s) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ho : IsOpen {p : ℂ × ℂ | p.1 * p.2 ≠ 1} :=
    isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const
  obtain ⟨u, v, hu, -, hzu, hsv, h⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := z)) hs ho
      (by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        have he : a = z := Set.mem_singleton_iff.mp ha
        subst a
        exact hz b hb)
  refine Filter.mem_of_superset (hu.mem_nhds (hzu (Set.mem_singleton _))) ?_
  exact fun y hy w hw => h (show (y, w) ∈ u ×ˢ v from ⟨hy, hsv hw⟩)

/-- The reciprocal domain of an open set is closed. -/
public lemma isClosed (hs : IsOpen s) : IsClosed (reciprocalDomain s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change z ∉ reciprocalDomain s at hz
  have hn : z ≠ 0 := fun e => hz (e.symm ▸ zero_mem s)
  have hi := (mem_iff (s := s) hn).not.mp hz
  have h : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_id.inv₀ hn
  filter_upwards [h (hs.mem_nhds (not_not.mp hi)), isOpen_ne.mem_nhds hn] with w hw hnw
  exact fun he => (mem_iff hnw).mp he hw

/-- The reciprocal domain is bounded if the original set contains a neighborhood of zero. -/
public lemma isBounded (hs : s ∈ nhds (0 : ℂ)) : Bornology.IsBounded (reciprocalDomain s) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hs
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨r⁻¹, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hl
  have hn := (inv_pos.mpr hr).trans hl
  apply (mem_iff (norm_pos_iff.mp hn)).mp hz
  apply h
  rwa [Metric.mem_ball, dist_zero_right, norm_inv, inv_lt_comm₀ hn hr]

variable {f : ℂ → ℂ} {a R : ℝ}

/-- If `0 ≤ a < R` and `f` is continuous on the disk of radius `R`, a compact subset
of the reciprocal domain of the image of the closed disk of radius `a` remains inside
when `a` is increased to some `b < R`. All disks are centered at zero. -/
public lemma enlarge (ha : 0 ≤ a) (har : a < R) (hf : ContinuousOn f (Metric.ball 0 R))
    (hs : IsCompact s) (h : s ⊆ reciprocalDomain (f '' Metric.closedBall 0 a)) :
    ∃ b, a < b ∧ b < R ∧ s ⊆ reciprocalDomain (f '' Metric.closedBall 0 b) := by
  have ho := hf.isOpen_inter_preimage Metric.isOpen_ball (isOpen hs)
  have hsub : Metric.closedBall (0 : ℂ) a ⊆ Metric.ball 0 R ∩ f ⁻¹' reciprocalDomain s := by
    refine fun z hz => ⟨Metric.closedBall_subset_ball har hz, fun w hw => ?_⟩
    rw [mul_comm]
    exact h hw _ (Set.mem_image_of_mem _ hz)
  obtain ⟨δ, hδ, hd⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open ho hsub
  rw [cthickening_closedBall hδ.le ha] at hd
  have hmem : ((δ + a : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (δ + a) := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg hδ.le ha)]
  refine ⟨δ + a, by linarith, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg hδ.le ha)] using (hd hmem).1
  · rintro z hz _ ⟨w, hw, rfl⟩
    rw [mul_comm]
    exact (hd hw).2 z hz

-- The two maps agree on the inverse image of the boundary circle.
private lemma push_out (ha : 0 < a) {b : ℝ} (hab : a < b) (hbr : b < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (h0 : f 0 = 0) :
    ∃ p : ℂ → ℂ, Continuous p ∧ (∀ z, p z ∈ reciprocalDomain (f '' Metric.closedBall 0 a)) ∧
      Set.EqOn p id (reciprocalDomain (f '' Metric.closedBall 0 b)) := by
  classical
  let D := Metric.ball (0 : ℂ) R
  let U := reciprocalDomain (f '' Metric.ball 0 b)
  let V := (reciprocalDomain (f '' Metric.closedBall 0 b))ᶜ
  let w := fun z : ℂ => Function.invFunOn f D z⁻¹
  let q := fun z : ℂ => (b / ‖w z‖) • w z
  let p := V.piecewise (fun z => (f (q z))⁻¹) id
  have hb := ha.trans hab
  have hd : Metric.closedBall (0 : ℂ) b ⊆ D := Metric.closedBall_subset_ball hbr
  have hd₀ : (0 : ℂ) ∈ D := Metric.mem_ball_self (hb.trans hbr)
  have hw (z : ℂ) (hz : z ∈ V) :
      z ≠ 0 ∧ w z ∈ Metric.closedBall 0 b ∧ f (w z) = z⁻¹ ∧ w z ≠ 0 := by
    have hn : z ≠ 0 := fun e => hz (e.symm ▸ zero_mem _)
    obtain ⟨u, hu, he⟩ := not_not.mp ((mem_iff hn).not.mp hz)
    have hwz : w z = u := by
      dsimp [w]
      rw [← he]
      exact hi.leftInvOn_invFunOn (hd hu)
    rw [hwz]
    exact ⟨hn, hu, he, fun e => (inv_ne_zero hn) (by rw [← he, e, h0])⟩
  have hq (z : ℂ) (hz : z ∈ V) : ‖q z‖ = b := by
    have hn := norm_pos_iff.mpr (hw z hz).2.2.2
    unfold q
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb hn),
      div_mul_cancel₀ _ hn.ne']
  have hqd (z : ℂ) (hz : z ∈ V) : q z ∈ D := by
    rwa [show D = Metric.ball (0 : ℂ) R from rfl, Metric.mem_ball, dist_zero_right, hq z hz]
  have hnq (z : ℂ) (hz : z ∈ V) : f (q z) ≠ 0 := by
    intro he
    have h := hi (hqd z hz) hd₀ (he.trans h0.symm)
    exact hb.ne (by rw [← hq z hz, h, norm_zero])
  have hp : Set.EqOn p id U := by
    intro z hz
    by_cases hv : z ∈ V
    · obtain ⟨hn, hle, he, -⟩ := hw z hv
      have hnlt : w z ∉ Metric.ball 0 b := fun ht => (mem_iff hn).mp hz ⟨_, ht, he⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hle
      rw [Metric.mem_ball, dist_zero_right] at hnlt
      simp [p, hv, q, hle.antisymm (not_lt.mp hnlt), hb.ne', he]
    · exact V.piecewise_eqOn_compl _ _ hv
  have hcv : ContinuousOn p V := by
    have hwc : ContinuousOn w V := by
      intro z hz
      obtain ⟨hn, hle, he, -⟩ := hw z hz
      have hc := (Complex.hasDerivAt_invFunOn Metric.isOpen_ball hf hi (hd hle)).continuousAt
      rw [he] at hc
      exact (hc.comp (f := fun z : ℂ => z⁻¹) (continuousAt_id.inv₀ hn)).continuousWithinAt
    have hqc : ContinuousOn q V :=
      (continuousOn_const.div hwc.norm fun z hz => norm_ne_zero_iff.mpr
        (hw z hz).2.2.2).smul hwc
    exact ((hf.continuousOn.comp hqc (fun z hz => hqd z hz)).inv₀ hnq).congr
      (V.piecewise_eqOn _ _)
  have hu : IsClosed U := isClosed (Complex.isOpen_image_of_injOn Metric.isOpen_ball
    (hf.mono (Metric.ball_subset_ball hbr.le)) (hi.mono (Metric.ball_subset_ball hbr.le)))
  have hv : IsClosed V := (isOpen ((isCompact_closedBall _ _).image_of_continuousOn
    (hf.continuousOn.mono hd))).isClosed_compl
  have huv : U ∪ V = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    by_cases h : z ∈ V
    · exact Or.inr h
    · exact Or.inl (antitone (Set.image_mono Metric.ball_subset_closedBall) (not_not.mp h))
  refine ⟨p, ?_, ?_, fun z hz => V.piecewise_eqOn_compl _ _ (not_not.mpr hz)⟩
  · have h := (continuousOn_id.congr hp).union_of_isClosed hcv hu hv
    rwa [huv, continuousOn_univ] at h
  · intro z
    by_cases h : z ∈ V
    · rw [show p z = (f (q z))⁻¹ from V.piecewise_eqOn _ _ h,
        mem_iff (inv_ne_zero (hnq z h)), inv_inv]
      rintro ⟨u, hu', he⟩
      have he' := hi (Metric.closedBall_subset_ball (hab.trans hbr) hu') (hqd z h) he
      rw [he', Metric.mem_closedBall, dist_zero_right, hq z h] at hu'
      exact hab.not_ge hu'
    · rw [show p z = z from V.piecewise_eqOn_compl _ _ h]
      exact antitone (Set.image_mono (Metric.closedBall_subset_closedBall hab.le)) (not_not.mp h)

private lemma simplyConnected_of_compact (s : Set ℂ) (h₀ : 0 ∈ s)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ s →
      ∃ p : ℂ → ℂ, Continuous p ∧ (∀ z, p z ∈ s) ∧ Set.EqOn p id K) : IsSimplyConnected s := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · refine ⟨0, h₀, fun y hy => ?_⟩
    obtain ⟨p, hp, hs, he⟩ := h {0, y} ((isCompact_singleton (x := y)).insert 0)
      (Set.insert_subset h₀ (Set.singleton_subset_iff.mpr hy))
    refine ⟨{
      toFun := fun t => p ((t : ℝ) • y)
      continuous_toFun := by fun_prop
      source' := by simpa using he (Set.mem_insert 0 {y})
      target' := by simpa using he (show y ∈ ({0, y} : Set ℂ) by simp)
    }, fun t => hs _⟩
  · intro x γ hγ
    obtain ⟨p, hp, hs, he⟩ := h (Set.range γ) (isCompact_range γ.continuous)
      (Set.range_subset_iff.mpr hγ)
    have hg (t) : p (γ t) = γ t := he (Set.mem_range_self t)
    have hx : p x = x := by simpa using hg 0
    refine ⟨{
      toFun := fun t => p ((1 - (t.1 : ℝ)) • γ t.2 + (t.1 : ℝ) • x)
      continuous_toFun := by fun_prop
      map_zero_left := by simp [hg]
      map_one_left := by simp [hx]
      prop' := ?_
    }, fun t => hs _⟩
    intro t u hu
    rcases hu with rfl | hu
    · simp [← add_mul, hx]
    · rw [Set.mem_singleton_iff] at hu
      subst u
      simp [← add_mul, hx]

/-- Let `0 < a < R`. If `f` is holomorphic and injective on the disk of radius `R`
centered at zero and fixes zero, the reciprocal domain of its image of the closed
disk of radius `a` centered at zero is simply connected. -/
public theorem isSimplyConnected (ha : 0 < a) (har : a < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (h0 : f 0 = 0) : IsSimplyConnected (reciprocalDomain (f '' Metric.closedBall 0 a)) := by
  refine simplyConnected_of_compact _ (zero_mem _) fun K hK h => ?_
  obtain ⟨b, hab, hbr, hb⟩ := enlarge ha.le har hf.continuousOn hK h
  obtain ⟨p, hp, hs, he⟩ := push_out ha hab hbr hf hi h0
  exact ⟨p, hp, hs, he.mono hb⟩

end reciprocalDomain

end MathlibExt.Analysis.Complex.HadamardProduct
