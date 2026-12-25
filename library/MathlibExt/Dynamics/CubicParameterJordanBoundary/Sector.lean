/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Access
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Crossing
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# Preimages of the cut set separate dyadic sectors
-/

@[expose] public section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam : ℂ}

theorem isClosed_cut (hlam : 0 < lam.re) : IsClosed (cut lam) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have h1 := eventually_notMem_cut hlam hz
  exact ((Continuous.prodMk_right lam).tendsto z).eventually h1

/- A point of the largest disc whose image lies on the cut set is real and nonnegative. -/
theorem eq_norm_of_psi_mem_cut (hlam : 0 < lam.re) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) (rad lam))
    (h : psi lam ω ∈ cut lam) : ω = (‖ω‖ : ℂ) := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr0 := rad_pos hne
  have hr1 := rad_le_one hne
  have hinj := hψ.injOn hne hr1 hr0
  have hbas : ∀ x ∈ ball (0 : ℂ) (rad lam), psi lam x ∈ basin lam := fun x hx =>
    hψ.mem_basin hr1 hr0 hx
  have hnout : ∀ x ∈ ball (0 : ℂ) (rad lam), psi lam x ∉ outer lam := fun x hx ho => by
    have h1 := basin_subset_ball lam (hbas x hx)
    rw [mem_ball_zero_iff] at h1
    have h2 : outR lam ≤ _ := ho
    unfold outR at h2; linarith
  -- points of the backward orbit of the ray
  have key : ∀ n : ℕ, ∀ x ∈ ball (0 : ℂ) (rad lam), ∀ t ∈ Ioo 0 (rad lam),
      psi lam x = (invBranch lam)^[n] (psi lam (t : ℝ)) → x = (‖x‖ : ℂ) := by
    intro n
    induction n with
    | zero =>
      intro x hx t ht he
      rw [hinj hx (ofReal_mem_ball ht.1.le ht.2) he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
    | succ n ih =>
      intro x hx t ht he
      have hw := psi_mem_rhp hlam ht.1 ht.2
      have h1 : psi lam (x ^ 2) = (invBranch lam)^[n] (psi lam (t : ℝ)) := by
        rw [← hψ.conj x hx, he, Function.iterate_succ_apply',
          (invBranch_mem hlam ((invBranch_mapsTo hlam).iterate n hw)).2]
      have h2 := ih _ (sq_mem_ball hr1 hx) t ht h1
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hxr : ‖x‖ < rad lam := by simpa using hx
      have h3 : x ^ 2 = (‖x‖ : ℂ) ^ 2 := by rw [h2, norm_pow]; push_cast; rfl
      have h4 : psi lam x ∈ rhp := by
        rw [he]; exact (invBranch_mapsTo hlam).iterate (n + 1) hw
      have h5 := psi_mem_rhp hlam hxn hxr
      have h6 : psi lam x = psi lam (‖x‖ : ℝ) := by
        refine cub_injOn_rhp hlam h4 h5 ?_ ?_
        · rw [he, Function.iterate_succ_apply',
            (invBranch_mem hlam ((invBranch_mapsTo hlam).iterate n hw)).2]
          exact (invBranch_mapsTo hlam).iterate n hw
        · rw [hψ.conj x hx, hψ.conj _ (ofReal_mem_ball hxn.le hxr), h3]
      exact hinj hx (ofReal_mem_ball hxn.le hxr) h6
  rcases h with h | h | h
  · have : ω = 0 := hinj hω (mem_ball_self hr0) (h.trans hψ.zero.symm)
    rw [this]; simp
  · rcases h with h | h
    · exfalso
      have h1 := hbas ω hω
      rw [h] at h1
      have h2 : ∀ n : ℕ, (cub lam)^[n] (betaPt lam) = betaPt lam := fun n =>
        Function.iterate_fixed (cub_betaPt hlam) n
      have h3 : Tendsto (fun n : ℕ => (cub lam)^[n] (betaPt lam)) atTop (𝓝 0) := h1
      simp only [h2] at h3
      have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
      have h5 := betaPt_mem hlam
      rw [← h4] at h5; simp [rhp] at h5
    · obtain ⟨n, w, hw, hwe⟩ := mem_iUnion.1 h
      rcases hw with ⟨t, ht, rfl⟩ | hw
      · exact key n ω hω t ht hwe.symm
      · exfalso
        have h1 := outSeg_subset hlam hw
        have h2 := cub_iterate_iterate_invBranch hlam h1.1 n
        rw [hwe] at h2
        have h3 := (iterate_mem_basin_iff n).2 (hbas ω hω)
        rw [h2] at h3
        have h4 := basin_subset_ball lam h3
        rw [mem_ball_zero_iff] at h4
        have h5 : outR lam ≤ _ := h1.2
        unfold outR at h5; linarith
  · exact absurd h (hnout ω hω)

/- The outer end of the cut set: what remains after removing the image of a small disc. -/
theorem cut_diff_eq (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t) (h1 : t < rad lam ^ 2) :
    cut lam \ psi lam '' ball 0 t = tail lam t ∪ outer lam := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr0 := rad_pos hne
  have hr1 := rad_le_one hne
  have htr : t < rad lam := h1.trans_le (by nlinarith)
  have hinj := hψ.injOn hne hr1 hr0
  apply Subset.antisymm
  · rintro z ⟨hz, hzt⟩
    rcases hz with rfl | hz | hz
    · exact absurd ⟨0, mem_ball_self h0, hψ.zero⟩ hzt
    · left
      rcases hz with rfl | hz
      · exact Or.inl rfl
      obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.1 hz
      rcases hw with ⟨s, hs, rfl⟩ | hw
      · -- move the parameter beyond `t`
        have key : ∀ (n : ℕ) (s : ℝ), 0 < s → s < rad lam →
            (invBranch lam)^[n] (psi lam s) ∉ psi lam '' ball 0 t →
            (invBranch lam)^[n] (psi lam s) ∈ tail lam t := by
          intro n
          induction n with
          | zero =>
            intro s hs0 hs1 hs
            refine Or.inr (mem_iUnion.2 ⟨0, _, Or.inl ⟨s, ⟨?_, hs1⟩, rfl⟩, rfl⟩)
            by_contra h2
            exact hs ⟨s, ofReal_mem_ball hs0.le (not_le.1 h2), rfl⟩
          | succ n ih =>
            intro s hs0 hs1 hs
            by_cases h2 : t ≤ s
            · exact Or.inr (mem_iUnion.2 ⟨n + 1, _, Or.inl ⟨s, ⟨h2, hs1⟩, rfl⟩, rfl⟩)
            · have h3 : √s < rad lam := by
                rw [Real.sqrt_lt' hr0]; linarith [not_le.1 h2]
              have h4 := invBranch_psi hlam (Real.sqrt_pos.2 hs0) h3
              rw [← Complex.ofReal_pow, Real.sq_sqrt hs0.le] at h4
              rw [Function.iterate_succ_apply, h4] at hs ⊢
              exact ih _ (Real.sqrt_pos.2 hs0) h3 hs
        exact key n s hs.1 hs.2 hzt
      · exact Or.inr (mem_iUnion.2 ⟨n, _, Or.inr hw, rfl⟩)
    · exact Or.inr hz
  · -- the tail does not meet the small disc
    have hcutsub : tail lam t ∪ outer lam ⊆ cut lam := by
      rintro z (hz | hz)
      · exact Or.inr (Or.inl (tail_subset_arc h0 hz))
      · exact Or.inr (Or.inr hz)
    intro z hz
    refine ⟨hcutsub hz, ?_⟩
    rintro ⟨ω, hω, rfl⟩
    have hωr : ω ∈ ball (0 : ℂ) (rad lam) := ball_subset_ball htr.le hω
    have hωt : ‖ω‖ < t := by simpa using hω
    have hbω := hψ.mem_basin hr1 hr0 hωr
    have hnb : ∀ w ∈ outer lam, w ∉ basin lam := fun w hw hwb => by
      have h4 := basin_subset_ball lam hwb
      rw [mem_ball_zero_iff] at h4
      have h5 : outR lam ≤ _ := hw
      unfold outR at h5; linarith
    rcases hz with hz | hz
    · rcases hz with hz | hz
      · -- the fixed point is not in the basin
        have h2 : ∀ n : ℕ, (cub lam)^[n] (betaPt lam) = betaPt lam := fun n =>
          Function.iterate_fixed (cub_betaPt hlam) n
        rw [hz] at hbω
        have h3 : Tendsto (fun n : ℕ => (cub lam)^[n] (betaPt lam)) atTop (𝓝 0) := hbω
        simp only [h2] at h3
        have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
        have h5 := betaPt_mem hlam
        rw [← h4] at h5; simp [rhp] at h5
      · obtain ⟨n, w, hw, hwe⟩ := mem_iUnion.1 hz
        rcases hw with ⟨s, hs, rfl⟩ | hw
        · have hs0 : 0 < s := h0.trans_le hs.1
          have h2 := cub_iterate_iterate_invBranch hlam (psi_mem_rhp hlam hs0 hs.2) n
          simp only at hwe
          rw [hwe, hψ.iterate hr1 hωr n] at h2
          have h3 := hinj (pow_pow_mem_ball two_ne_zero hr1 hωr n) (ofReal_mem_ball hs0.le hs.2) h2
          have h4 := congrArg norm h3
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h4
          have h5 : ‖ω‖ ^ 2 ^ n ≤ ‖ω‖ := pow_le_of_le_one (norm_nonneg _)
            (by linarith) (pow_pos two_pos n).ne'
          linarith [hs.1]
        · have h1' := outSeg_subset hlam hw
          have h2 := cub_iterate_iterate_invBranch hlam h1'.1 n
          rw [hwe] at h2
          have h3 := (iterate_mem_basin_iff n).2 hbω
          rw [h2] at h3
          exact hnb w h1'.2 h3
    · exact hnb _ hz hbω

/- The preimage of the cut set under the `m`-th iterate. -/
noncomputable def preCut (lam : ℂ) (m : ℕ) : Set ℂ := (cub lam)^[m] ⁻¹' cut lam

theorem preCut_mono (hlam : 0 < lam.re) : Monotone (preCut lam) := by
  refine monotone_nat_of_le_succ fun m z hz => ?_
  change (cub lam)^[m + 1] z ∈ cut lam
  rw [Function.iterate_succ_apply']; exact cub_mem_cut hlam hz

theorem mem_preCut_succ {m : ℕ} {z : ℂ} : z ∈ preCut lam (m + 1) ↔ cub lam z ∈ preCut lam m := by
  simp only [preCut, mem_preimage, Function.iterate_succ_apply]

theorem psi_mem_cut (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < rad lam) :
    psi lam t ∈ cut lam := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, Complex.ofReal_zero, (isInvCoord_psi (ne_zero_of_re_pos hlam)).zero]; exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨0, _, Or.inl ⟨t, ⟨h, h1⟩, rfl⟩, rfl⟩)))

theorem mul_cis_mem_ball {t r : ℝ} (h0 : 0 ≤ t) (h1 : t < r) (s : ℝ) :
    (t : ℂ) * cis s ∈ ball (0 : ℂ) r := by
  have ht := circleMap_mem_closedBall 0 h0 s
  rw [circleMap_zero] at ht
  exact closedBall_subset_ball h1 ht

theorem cis_two_mul (s : ℝ) : cis (2 * s) = cis s ^ 2 := by rw [two_mul, cis_add, sq]

theorem cis_two_pow_mul (n : ℕ) (s : ℝ) : cis (2 ^ n * s) = cis s ^ 2 ^ n := by
  unfold cis; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem isConnected_cut (hlam : 0 < lam.re) : IsConnected (cut lam) := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr0 := rad_pos hne
  have hr1 := rad_le_one hne
  set t := rad lam ^ 2 / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < rad lam ^ 2 := by rw [ht]; linarith [pow_pos hr0 2]
  have htr : t < rad lam := ht1.trans_le (by nlinarith)
  have h1 := isConnected_tail_union hlam ht0 ht1
  have h2 : IsConnected ((fun u : ℝ => psi lam u) '' Icc 0 t) := (isConnected_Icc ht0.le).image _
    (hψ.diff.continuousOn.comp (by fun_prop) fun u hu => ofReal_mem_ball hu.1 (hu.2.trans_lt htr))
  have h3 : cut lam = (fun u : ℝ => psi lam u) '' Icc 0 t ∪ (tail lam t ∪ outer lam) := by
    apply Subset.antisymm
    · intro z hz
      by_cases h4 : z ∈ psi lam '' ball 0 t
      · obtain ⟨ω, hω, rfl⟩ := h4
        have h5 := eq_norm_of_psi_mem_cut hlam (ball_subset_ball htr.le hω) hz
        rw [mem_ball_zero_iff] at hω
        exact Or.inl ⟨‖ω‖, ⟨norm_nonneg _, hω.le⟩, by simp only; rw [← h5]⟩
      · right; rw [← cut_diff_eq hlam ht0 ht1]; exact ⟨hz, h4⟩
    · rintro z (⟨u, hu, rfl⟩ | hz)
      · exact psi_mem_cut hlam hu.1 (hu.2.trans_lt htr)
      · rw [← cut_diff_eq hlam ht0 ht1] at hz; exact hz.1
  rw [h3]
  refine h2.union ⟨psi lam t, ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩, Or.inl (Or.inr (mem_iUnion.2
    ⟨0, _, Or.inl ⟨t, ⟨le_rfl, htr⟩, rfl⟩, rfl⟩))⟩ h1

theorem outer_subset_cut : outer lam ⊆ cut lam := fun _ hz => Or.inr (Or.inr hz)

theorem isClosed_component {F : Set ℂ} (hF : IsClosed F) {p : ℂ} (hp : p ∈ F) :
    IsClosed (connectedComponentIn F p) := by
  refine isClosed_of_closure_subset ?_
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp))
    (hF.closure_subset_iff.2 (connectedComponentIn_subset _ _))

/- From each point of a dyadic ray there is a connected unbounded subset of the preimage of the
cut set which does not enter the smaller disc. -/
theorem exists_outer_arc (hlam : 0 < lam.re) (m : ℕ) : ∀ (θ t : ℝ), cis (2 ^ m * θ) = 1 → 0 < t →
    t < rad lam → t ^ 2 ^ m < rad lam ^ 2 →
    ∃ Γ : Set ℂ, IsClosed Γ ∧ IsPreconnected Γ ∧ ¬ Bornology.IsBounded Γ ∧
      psi lam (t * cis θ) ∈ Γ ∧ Γ ⊆ preCut lam m ∧ Disjoint Γ (psi lam '' ball 0 t) := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr1 := rad_le_one hne
  have hinj := hψ.injOn hne hr1 (rad_pos hne)
  induction m with
  | zero =>
    intro θ t hθ h0 htr h1
    rw [pow_zero, one_mul] at hθ
    rw [pow_zero, pow_one] at h1
    have hop : IsOpen (psi lam '' ball 0 t) := Complex.isOpen_image_of_injOn isOpen_ball
      (hψ.diff.mono (ball_subset_ball htr.le)) (hinj.mono (ball_subset_ball htr.le))
    refine ⟨cut lam \ psi lam '' ball 0 t, (isClosed_cut hlam).sdiff hop, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cut_diff_eq hlam h0 h1]; exact (isConnected_tail_union hlam h0 h1).isPreconnected
    · rw [cut_diff_eq hlam h0 h1]
      exact fun h => not_isBounded_outer lam (h.subset subset_union_right)
    · rw [hθ, mul_one]
      refine ⟨psi_mem_cut hlam h0.le htr, ?_⟩
      rintro ⟨ω, hω, he⟩
      have h2 := hinj (ball_subset_ball htr.le hω) (ofReal_mem_ball h0.le htr) he
      rw [h2, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] at hω
      exact lt_irrefl _ hω
    · exact fun z hz => hz.1
    · exact Set.disjoint_left.2 fun z hz => hz.2
  | succ m ih =>
    intro θ t hθ h0 htr h1
    have ht1 : t < 1 := htr.trans_le hr1
    obtain ⟨Γ, hc, hp, hu, hm, hs, hd⟩ := ih (2 * θ) (t ^ 2)
      (by rw [← hθ]; congr 1; ring) (by positivity) (by nlinarith) (by
        rw [← pow_mul, ← pow_succ']; exact h1)
    have hmem := mul_cis_mem_ball h0.le htr θ
    have hf : cub lam (psi lam (t * cis θ)) ∈ Γ := by
      rw [hψ.conj _ hmem, mul_pow, ← cis_two_mul]; exact_mod_cast hm
    refine ⟨connectedComponentIn (cub lam ⁻¹' Γ) (psi lam (t * cis θ)),
      isClosed_component (hc.preimage (continuous_cub lam)) hf,
      isPreconnected_connectedComponentIn, not_isBounded_component hc hp hu hf,
      mem_connectedComponentIn hf, ?_, ?_⟩
    · intro z hz
      have h2 : z ∈ cub lam ⁻¹' Γ := connectedComponentIn_subset _ _ hz
      exact mem_preCut_succ.2 (hs h2)
    · rw [Set.disjoint_left]
      rintro z hz ⟨ω, hω, rfl⟩
      have h3 : psi lam ω ∈ cub lam ⁻¹' Γ := connectedComponentIn_subset _ _ hz
      have h2 : cub lam (psi lam ω) ∈ Γ := h3
      rw [hψ.conj _ (ball_subset_ball htr.le hω)] at h2
      refine Set.disjoint_left.1 hd h2 ⟨ω ^ 2, ?_, rfl⟩
      rw [mem_ball_zero_iff] at hω ⊢
      rw [norm_pow]; exact pow_lt_pow_left₀ hω (norm_nonneg _) two_ne_zero

theorem psi_mem_preCut_iff (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t) (h1 : t < rad lam) (s : ℝ)
    (m : ℕ) : psi lam (t * cis s) ∈ preCut lam m ↔ cis (2 ^ m * s) = 1 := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr1 := rad_le_one hne
  have hmem := mul_cis_mem_ball h0.le h1 s
  have hpow : ((t : ℂ) * cis s) ^ 2 ^ m = ((t ^ 2 ^ m : ℝ) : ℂ) * cis (2 ^ m * s) := by
    rw [mul_pow, cis_two_pow_mul]; push_cast; rfl
  have ht : t ^ 2 ^ m < rad lam := lt_of_le_of_lt
    (pow_le_of_le_one h0.le (h1.le.trans hr1) (pow_pos two_pos m).ne') h1
  have h2 : psi lam (t * cis s) ∈ preCut lam m ↔
      psi lam (((t ^ 2 ^ m : ℝ) : ℂ) * cis (2 ^ m * s)) ∈ cut lam := by
    simp only [preCut, mem_preimage]
    rw [hψ.iterate hr1 hmem, hpow]
  rw [h2]
  constructor
  · intro h
    have h3 := eq_norm_of_psi_mem_cut hlam (mul_cis_mem_ball (by positivity) ht _) h
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h3
    have h4 : ((t ^ 2 ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos h0 _).ne'
    exact mul_left_cancel₀ h4 (by rw [h3, mul_one])
  · intro h; rw [h, mul_one]; exact psi_mem_cut hlam (by positivity) ht

/- **Separation of dyadic sectors.** Points of the disc on the two sides of a dyadic ray cannot be
joined off the preimage of the cut set. -/
theorem not_joinedIn_of_dyadic (hlam : 0 < lam.re) {m : ℕ} {ρ₁ ρ₂ a₁ a₂ θ : ℝ} (h₁ : 0 < ρ₁)
    (h₁' : ρ₁ < rad lam) (h₂ : 0 < ρ₂) (h₂' : ρ₂ < rad lam) (ha₁ : 0 < a₁) (ha₁' : a₁ < θ)
    (ha₂ : θ < a₂) (ha₂' : a₂ < 2 * Real.pi) (hθ : cis (2 ^ m * θ) = 1)
    (hj : JoinedIn (preCut lam m)ᶜ (psi lam (ρ₁ * cis a₁)) (psi lam (ρ₂ * cis a₂))) : False := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr0 := rad_pos hne
  have hr1 := rad_le_one hne
  have hinj := hψ.injOn hne hr1 hr0
  -- a common small radius
  obtain ⟨δ, hδ0, hδr, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < rad lam ∧ δ ^ 2 ^ m < rad lam ^ 2 := by
    refine ⟨rad lam ^ 2 / 2, by positivity, by nlinarith, ?_⟩
    have h1 : rad lam ^ 2 / 2 ≤ 1 := by nlinarith
    exact lt_of_le_of_lt (pow_le_of_le_one (by positivity) h1 (pow_pos two_pos m).ne')
      (by linarith [pow_pos hr0 2])
  -- move along the radii
  have hradial : ∀ ρ a : ℝ, 0 < ρ → ρ < rad lam → cis (2 ^ m * a) ≠ 1 →
      JoinedIn (preCut lam m)ᶜ (psi lam (δ * cis a)) (psi lam (ρ * cis a)) := by
    intro ρ a hρ hρ' ha
    have hsub : (fun u : ℝ => psi lam (u * cis a)) '' uIcc δ ρ ⊆ (preCut lam m)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      have hu0 : 0 < u := (lt_min hδ0 hρ).trans_le hu.1
      have hur : u < rad lam := hu.2.trans_lt (max_lt hδr hρ')
      exact fun h => ha ((psi_mem_preCut_iff hlam hu0 hur a m).1 h)
    have hpc : IsPathConnected ((fun u : ℝ => psi lam (u * cis a)) '' uIcc δ ρ) := by
      refine ((convex_uIcc δ ρ).isPathConnected ⟨δ, left_mem_uIcc⟩).image' ?_
      refine hψ.diff.continuousOn.comp (by fun_prop) fun u hu => ?_
      exact mul_cis_mem_ball ((lt_min hδ0 hρ).trans_le hu.1).le (hu.2.trans_lt (max_lt hδr hρ')) a
    exact (hpc.joinedIn _ ⟨δ, left_mem_uIcc, rfl⟩ _ ⟨ρ, right_mem_uIcc, rfl⟩).mono hsub
  have hc₁ : cis (2 ^ m * a₁) ≠ 1 := fun h =>
    hj.source_mem ((psi_mem_preCut_iff hlam h₁ h₁' a₁ m).2 h)
  have hc₂ : cis (2 ^ m * a₂) ≠ 1 := fun h =>
    hj.target_mem ((psi_mem_preCut_iff hlam h₂ h₂' a₂ m).2 h)
  have hj' := ((hradial ρ₁ a₁ h₁ h₁' hc₁).trans hj).trans (hradial ρ₂ a₂ h₂ h₂' hc₂).symm
  obtain ⟨γ, hγ⟩ := hj'
  have hσc : ContinuousOn γ.extend (Icc 0 1) := γ.continuous_extend.continuousOn
  have hσim : ∀ z ∈ γ.extend '' Icc 0 1, z ∉ preCut lam m := by
    rintro _ ⟨u, hu, rfl⟩
    rw [γ.extend_apply hu]; exact hγ _
  -- no angle in the closed arc is a multiple of a full turn
  have hcis1 : ∀ s ∈ Icc a₁ a₂, cis s ≠ 1 := by
    intro s hs h
    unfold cis at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have h3 : (s : ℂ) = n * (2 * Real.pi) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (show (s : ℂ) * Complex.I =
        (n * (2 * Real.pi)) * Complex.I by rw [hn]; ring)
      exact this
    have h4 : s = n * (2 * Real.pi) := by exact_mod_cast h3
    have h5 : (0 : ℝ) < n := by
      by_contra h6
      have : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h6) (by positivity)
      linarith [hs.1]
    have h6 : (n : ℝ) < 1 := by
      by_contra h7
      have := mul_le_mul_of_nonneg_right (not_lt.1 h7) (by positivity : 0 ≤ 2 * Real.pi)
      linarith [hs.2]
    have h7 : (0 : ℤ) < n := by exact_mod_cast h5
    have h8 : n < (1 : ℤ) := by exact_mod_cast h6
    omega
  have hcutpre : cut lam ⊆ preCut lam m := preCut_mono hlam (Nat.zero_le m)
  refine false_of_crossing (ψ := psi lam) (r := rad lam) (δ := δ) (α := a₁) (θ := θ) (α' := a₂)
    hψ.diff hinj (fun x hx => hψ.deriv_ne_zero hne hr1 hr0 hx) hδ0 hδr ha₁' ha₂ (by linarith)
    (by linarith) (σ := γ.extend) hσc (by simp) (by simp) ?_ ?_
  · intro h
    exact hσim _ h ((psi_mem_preCut_iff hlam hδ0 hδr θ m).2 hθ)
  -- both sides of the crossing point are joined to infinity
  have hTc : IsCompact (γ.extend '' Icc 0 1 ∪ (fun s : ℝ => psi lam (δ * cis s)) '' Icc a₁ a₂) := by
    refine (isCompact_Icc.image_of_continuousOn hσc).union (isCompact_Icc.image_of_continuousOn ?_)
    exact hψ.diff.continuousOn.comp ((continuous_const.mul continuous_cis).continuousOn)
      fun s _ => mul_cis_mem_ball hδ0.le hδr s
  have hκ : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpowlim : ∀ᶠ κ : ℝ in 𝓝[>] 0, (δ + κ) ^ 2 ^ m < rad lam ^ 2 := by
    have h1 : Continuous fun κ : ℝ => (δ + κ) ^ 2 ^ m := by fun_prop
    have h2 := (h1.tendsto 0).comp hκ
    rw [add_zero] at h2
    exact h2.eventually (gt_mem_nhds hδm)
  filter_upwards [self_mem_nhdsWithin, hκ.eventually (gt_mem_nhds hδ0),
    hκ.eventually (gt_mem_nhds (show (0 : ℝ) < rad lam - δ by linarith)), hpowlim]
    with κ hκ0 hκδ hκr hκm
  have hκ0' : (0 : ℝ) < κ := hκ0
  constructor
  · -- the inner side, through the origin
    have hsegc : IsPreconnected ((fun u : ℝ => psi lam (u * cis θ)) '' Icc 0 (δ - κ)) :=
      isPreconnected_Icc.image _ (hψ.diff.continuousOn.comp (by fun_prop) fun u hu =>
        mul_cis_mem_ball hu.1 (hu.2.trans_lt (by linarith)) θ)
    refine hasLogOn_of_joined hTc
      (Γ := (fun u : ℝ => psi lam (u * cis θ)) '' Icc 0 (δ - κ) ∪ cut lam)
      (hsegc.union 0 ⟨0, ⟨le_rfl, by linarith⟩, by simp [hψ.zero]⟩ (Or.inl rfl)
        (isConnected_cut hlam).isPreconnected)
      (fun h => not_isBounded_outer lam (h.subset (outer_subset_cut.trans subset_union_right))) ?_
      (Or.inl ⟨δ - κ, ⟨by linarith, le_rfl⟩, rfl⟩)
    rw [Set.disjoint_left]
    rintro z hz (hzσ | ⟨s, hs, rfl⟩)
    · refine hσim z hzσ ?_
      rcases hz with ⟨u, hu, rfl⟩ | hz
      · rcases hu.1.eq_or_lt with h0 | h0
        · simp only [← h0, Complex.ofReal_zero, zero_mul, hψ.zero]
          exact hcutpre (Or.inl rfl)
        · exact (psi_mem_preCut_iff hlam h0 (hu.2.trans_lt (by linarith)) θ m).2 hθ
      · exact hcutpre hz
    · have hsm := mul_cis_mem_ball hδ0.le hδr s
      rcases hz with ⟨u, hu, he⟩ | hz
      · have h3 := hinj (mul_cis_mem_ball hu.1 (hu.2.trans_lt (by linarith)) θ) hsm he
        have h4 := congrArg norm h3
        rw [norm_mul, norm_mul, norm_cis, norm_cis, mul_one, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
          abs_of_pos hδ0] at h4
        linarith [hu.2]
      · have h3 := (psi_mem_preCut_iff hlam hδ0 hδr s 0).1 hz
        rw [pow_zero, one_mul] at h3
        exact hcis1 s hs h3
  · -- the outer side
    obtain ⟨Γ, -, hp, hu, hm, hs, hd⟩ := exists_outer_arc hlam m θ (δ + κ) hθ (by linarith)
      (by linarith) hκm
    refine hasLogOn_of_joined hTc hp hu ?_ hm
    rw [Set.disjoint_left]
    rintro z hz (hzσ | ⟨s, -, rfl⟩)
    · exact hσim z hzσ (hs hz)
    · exact Set.disjoint_left.1 hd hz ⟨_, mul_cis_mem_ball hδ0.le (by linarith) s, rfl⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary
