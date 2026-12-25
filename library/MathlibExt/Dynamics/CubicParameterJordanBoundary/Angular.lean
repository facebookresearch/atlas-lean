/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Boundary
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Cluster
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Sector
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Symmetry
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# Angular separation and critical itineraries
-/

@[expose] public section

/-!
## A half-plane bound on the angular position in the inverse coordinate
-/

section

open Set Metric Filter Topology ComplexConjugate Real

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam : ℂ}

private theorem exists_right_arm (hl : 0 < lam.re) {t : ℝ} (ht : 0 < t)
    (ht' : t < rad lam ^ 2) :
    ∃ J : Set ℂ, IsClosed J ∧ IsPreconnected J ∧ ¬ Bornology.IsBounded J ∧ psi lam t ∈ J ∧
      J ⊆ {w | 0 ≤ w.re} ∧ J ⊆ cut lam ∧ Disjoint J (psi lam '' ball 0 t) := by
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  have hr := rad_pos hn
  have hr' := rad_le_one hn
  have htr : t < rad lam := ht'.trans_le (by nlinarith)
  let A := {w : ℂ | outR lam ≤ w.re}
  have hm : (outR lam : ℂ) ∈ A := by simp [A]
  have hA : IsConnected A := (convex_halfSpace_re_ge _).isConnected ⟨_, hm⟩
  have hA' : A ⊆ outer lam := fun w hw => le_trans hw (Complex.re_le_norm w)
  have hT : (outR lam : ℂ) ∈ tail lam t :=
    Or.inr (mem_iUnion.2 ⟨0, _, Or.inr (left_mem_segment _ _ _), rfl⟩)
  have hc := (isConnected_tail hl ht ht').union ⟨_, hT, hm⟩ hA
  refine ⟨closure (tail lam t ∪ A), isClosed_closure, hc.closure.isPreconnected, ?_,
    subset_closure (Or.inl (Or.inr (mem_iUnion.2 ⟨0, _, Or.inl ⟨t, ⟨le_rfl, htr⟩, rfl⟩, rfl⟩))),
    ?_, ?_⟩
  · intro hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    have h : ((max (outR lam) C + 1 : ℝ) : ℂ) ∈ A := by
      simp only [A, mem_ofPred_eq, Complex.ofReal_re]
      linarith [le_max_left (outR lam) C]
    have hi := hC _ (subset_closure (Or.inr h))
    rw [Complex.norm_real, Real.norm_eq_abs] at hi
    linarith [le_max_right (outR lam) C, le_abs_self (max (outR lam) C + 1)]
  · refine closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_re)
    rintro z (hz | hz)
    · exact le_of_lt (show 0 < z.re from arc_subset_rhp hl (tail_subset_arc ht hz))
    · exact (outR_pos lam).le.trans hz
  · have hop := Complex.isOpen_image_of_injOn (isOpen_ball (x := (0 : ℂ)) (ε := t))
      (hψ.diff.mono (ball_subset_ball htr.le))
      ((hψ.injOn hn hr' hr).mono (ball_subset_ball htr.le))
    have hs : closure (tail lam t ∪ A) ⊆ cut lam \ psi lam '' ball 0 t := by
      refine closure_minimal ?_ ((isClosed_cut hl).sdiff hop)
      rw [cut_diff_eq hl ht ht']; exact union_subset_union_right _ hA'
    exact ⟨fun _ hz => (hs hz).1, disjoint_left.2 fun _ hz => (hs hz).2⟩

private theorem lift_arm {J : Set ℂ} (hc : IsClosed J) (hp : IsPreconnected J)
    (hu : ¬ Bornology.IsBounded J) {z : ℂ} (hz : cub lam z ∈ J) {t : ℝ} (ht : t < rad lam)
    (hd : Disjoint J (psi lam '' ball 0 (t ^ 2))) (hn : lam ≠ 0) :
    ∃ K : Set ℂ, IsClosed K ∧ IsPreconnected K ∧ ¬ Bornology.IsBounded K ∧ z ∈ K ∧
      K ⊆ cub lam ⁻¹' J ∧ Disjoint K (psi lam '' ball 0 t) := by
  refine ⟨connectedComponentIn (cub lam ⁻¹' J) z,
    isClosed_component (hc.preimage (continuous_cub lam)) hz, isPreconnected_connectedComponentIn,
    not_isBounded_component hc hp hu hz, mem_connectedComponentIn hz,
    connectedComponentIn_subset _ _, ?_⟩
  rw [disjoint_left]
  rintro _ hw ⟨ω, hω, rfl⟩
  have hw' : cub lam (psi lam ω) ∈ J := connectedComponentIn_subset (cub lam ⁻¹' J) z hw
  rw [(isInvCoord_psi hn).conj ω (ball_subset_ball ht.le hω)] at hw'
  refine disjoint_left.1 hd hw' ⟨ω ^ 2, ?_, rfl⟩
  rw [mem_ball_zero_iff] at hω ⊢
  rw [norm_pow]; exact pow_lt_pow_left₀ hω (norm_nonneg _) two_ne_zero

noncomputable def corridor (lam : ℂ) : Set ℂ := cub lam ⁻¹' rhp ∪ (preCut lam 2)ᶜ

private theorem exists_side_arm (hl : 0 < lam.re) {t : ℝ} (ht : 0 < t) (ht' : t < rad lam)
    {e : ℂ} (he : e ^ 2 = -1) (hen : ‖e‖ = 1) :
    ∃ K : Set ℂ, IsClosed K ∧ IsPreconnected K ∧ ¬ Bornology.IsBounded K ∧ psi lam (t * e) ∈ K ∧
      (∀ w ∈ K, w ∉ corridor lam) ∧ Disjoint K (psi lam '' ball 0 t) := by
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  have ht2 : t ^ 2 < rad lam := by nlinarith [rad_le_one hn, rad_pos hn]
  have ht4 := pow_lt_pow_left₀ ht2 (sq_nonneg t) two_ne_zero
  obtain ⟨J, hc, hp, hu, hm, hs, hcut, hd⟩ := exists_right_arm hl (by positivity) ht4
  have hm' : cub lam (psi lam (-((t ^ 2 : ℝ) : ℂ))) ∈ J := by
    rw [hψ.conj _ (neg_ofReal_mem_ball (sq_nonneg _) ht2), neg_sq, ← Complex.ofReal_pow]
    exact hm
  obtain ⟨K, hK, hKp, hKu, hKm, hKs, hKd⟩ := lift_arm hc hp hu hm' ht2 hd hn
  have hneg : ∀ w ∈ K, w ∉ rhp := by
    intro w hw hw'
    have hz : (psi lam (-((t ^ 2 : ℝ) : ℂ))).re ≤ 0 :=
      le_of_not_gt (psi_neg_notMem_rhp hl (by positivity) ht2)
    obtain ⟨x, hx, hx0⟩ := hKp.intermediate_value hKm hw Complex.continuous_re.continuousOn
      ⟨hz, le_of_lt hw'⟩
    have hxJ : cub lam x ∈ J := hKs hx
    have hxre : 0 ≤ (cub lam x).re := hs hxJ
    have hxi : x.im = 0 := by
      by_contra hne
      simp only [cub, Complex.add_re, Complex.mul_re, pow_succ, pow_zero, one_mul,
        Complex.mul_im, hx0] at hxre
      nlinarith [mul_pos hl (sq_pos_of_ne_zero hne)]
    have hxz : x = 0 := Complex.ext hx0 hxi
    rw [hxz, cub_zero] at hxJ
    exact disjoint_left.1 hd hxJ ⟨0, mem_ball_self (by positivity), hψ.zero⟩
  have hpos : (t : ℂ) * e ∈ ball (0 : ℂ) (rad lam) := by
    rwa [mem_ball_zero_iff, norm_mul, hen, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  have hK' : cub lam (psi lam (t * e)) ∈ K := by
    rw [hψ.conj _ hpos, mul_pow, he, mul_neg_one, ← Complex.ofReal_pow]; exact hKm
  obtain ⟨L, hLc, hLp, hLu, hLm, hLs, hLd⟩ := lift_arm hK hKp hKu hK' ht' hKd hn
  refine ⟨L, hLc, hLp, hLu, hLm, ?_, hLd⟩
  rintro w hw (h | h)
  · exact hneg _ (hLs hw) h
  · exact h (hcut (hKs (hLs hw)))

section

variable {k : ℕ} {e x : ℂ}

noncomputable def passage (lam : ℂ) (k : ℕ) := (cub lam)^[k] ⁻¹' corridor lam

theorem passage_iff : x ∈ passage lam k ↔
    (cub lam)^[k + 1] x ∈ rhp ∨ (cub lam)^[k + 2] x ∉ cut lam := by
  rw [show k + 1 = 1 + k by omega, show k + 2 = 2 + k by omega,
    Function.iterate_add_apply, Function.iterate_add_apply]; rfl

theorem dyadic_arm (hl : 0 < lam.re) {t : ℝ} (ht : 0 < t) (ht' : t < rad lam)
    (he : e ^ 2 ^ (k + 1) = -1) (hen : ‖e‖ = 1) :
    ∃ K : Set ℂ, IsClosed K ∧ IsPreconnected K ∧ ¬ Bornology.IsBounded K ∧
      psi lam (t * e) ∈ K ∧ (∀ w ∈ K, w ∉ passage lam k) ∧ Disjoint K (psi lam '' ball 0 t) := by
  induction k generalizing t e with
  | zero => exact exists_side_arm hl ht ht' (by simpa using he) hen
  | succ k ih =>
    have hn := ne_zero_of_re_pos hl
    have hr := rad_le_one hn
    have ht2 : t ^ 2 < rad lam := by nlinarith [rad_pos hn]
    obtain ⟨K, hc, hp, hu, hm, hs, hd⟩ := ih (e := e ^ 2) (by positivity) ht2
      (by rw [← pow_mul, ← pow_succ']; exact he) (by rw [norm_pow, hen, one_pow])
    have hb : (t : ℂ) * e ∈ ball (0 : ℂ) (rad lam) := by
      rwa [mem_ball_zero_iff, norm_mul, hen, mul_one, Complex.norm_of_nonneg ht.le]
    have hf : cub lam (psi lam (t * e)) ∈ K := by
      rw [(isInvCoord_psi hn).conj _ hb, mul_pow, ← Complex.ofReal_pow]; exact hm
    obtain ⟨J, hJ, hJp, hJu, hJm, hJs, hJd⟩ := lift_arm hc hp hu hf ht' hd hn
    exact ⟨J, hJ, hJp, hJu, hJm, fun _ hw => hs _ (hJs hw), hJd⟩

theorem passage_at_disc (hl : 0 < lam.re) (hx : x ∈ ball (0 : ℂ) (rad lam)) :
    psi lam x ∈ passage lam k ↔ x ^ 2 ^ (k + 1) ≠ -(‖x ^ 2 ^ (k + 1)‖ : ℂ) := by
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  have hr := rad_le_one hn
  have hx' := pow_pow_mem_ball two_ne_zero hr hx (k + 1)
  rw [passage_iff, hψ.iterate hr hx (k + 1), hψ.iterate hr hx (k + 2),
    pow_succ (2 : ℕ) (k + 1), pow_mul]
  generalize x ^ 2 ^ (k + 1) = w at *
  constructor
  · intro h he
    rw [he] at h
    rcases h with h | h
    · rcases eq_or_ne w 0 with e | e
      · simp [e, hψ.zero, rhp] at h
      exact psi_neg_notMem_rhp hl (norm_pos_iff.2 e) (mem_ball_zero_iff.1 hx') h
    · rw [neg_sq, ← Complex.ofReal_pow] at h
      have h1 := sq_mem_ball hr hx'
      rw [mem_ball_zero_iff, norm_pow] at h1
      exact h (psi_mem_cut hl (sq_nonneg _) h1)
  · intro h
    refine or_iff_not_imp_right.2 fun hno => ?_
    have hw := eq_norm_of_psi_mem_cut hl (sq_mem_ball hr hx') (not_not.1 hno)
    rw [norm_pow, Complex.ofReal_pow] at hw
    have hpos := (sq_eq_sq_iff_eq_or_eq_neg.1 hw).resolve_right h
    have hw0 : w ≠ 0 := by rintro rfl; simp at h
    rw [hpos]; exact psi_mem_rhp hl (norm_pos_iff.2 hw0) (mem_ball_zero_iff.1 hx')

theorem passage_polar (hl : 0 < lam.re) (hen : ‖e‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht' : t < rad lam) : psi lam (t * e) ∈ passage lam k ↔ e ^ 2 ^ (k + 1) ≠ -1 := by
  have hb : (t : ℂ) * e ∈ ball (0 : ℂ) (rad lam) := by
    rwa [mem_ball_zero_iff, norm_mul, hen, mul_one, Complex.norm_of_nonneg ht.le]
  rw [passage_at_disc hl hb, norm_pow, norm_mul, hen, mul_one, Complex.norm_of_nonneg ht.le,
    Complex.ofReal_pow, mul_pow]
  have hn : (t : ℂ) ^ 2 ^ (k + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
  exact not_congr ⟨fun h => mul_left_cancel₀ hn (by rw [h, mul_neg_one]),
    fun h => by rw [h, mul_neg_one]⟩

private theorem polar_join (hl : 0 < lam.re) (hen : ‖e‖ = 1) {t s : ℝ} (ht : 0 < t)
    (ht' : t < rad lam) (hs : 0 < s) (hs' : s < rad lam) (h : psi lam (t * e) ∈ passage lam k) :
    JoinedIn (passage lam k) (psi lam (s * e)) (psi lam (t * e)) := by
  have hne := (passage_polar hl hen ht ht').1 h
  have hp : IsPathConnected ((fun u : ℝ => psi lam (u * e)) '' uIcc s t) := by
    refine ((convex_uIcc _ _).isPathConnected ⟨s, left_mem_uIcc⟩).image'
      ((isInvCoord_psi (ne_zero_of_re_pos hl)).diff.continuousOn.comp (by fun_prop) ?_)
    intro u hu
    have hu0 := (lt_min hs ht).trans_le hu.1
    rw [mem_ball_zero_iff, norm_mul, hen, mul_one, Complex.norm_of_nonneg hu0.le]
    exact hu.2.trans_lt (max_lt hs' ht')
  refine (hp.joinedIn _ ⟨s, left_mem_uIcc, rfl⟩ _ ⟨t, right_mem_uIcc, rfl⟩).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (passage_polar hl hen ((lt_min hs ht).trans_le hu.1) (hu.2.trans_lt (max_lt hs' ht'))).2 hne

private theorem outside_at_side (hl : 0 < lam.re) (he : e ^ 2 ^ (k + 1) = -1) (hen : ‖e‖ = 1)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u < rad lam) : psi lam (u * e) ∉ passage lam k := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, Complex.ofReal_zero, zero_mul,
    passage_at_disc hl (mem_ball_self (rad_pos (ne_zero_of_re_pos hl)))]
    simp
  · exact fun hx => (passage_polar hl hen h hu').1 hx he

private theorem no_diameter_crossing (hl : 0 < lam.re) {a b θ t : ℝ} (ht : 0 < t)
    (ht' : t < rad lam) (ha : a < θ) (hb : θ < b) (ha' : θ - a < π) (hb' : b - θ < π)
    (he : cis θ ^ 2 ^ (k + 1) = -1)
    (hj : JoinedIn (passage lam k) (psi lam (t * cis a)) (psi lam (t * cis b))) : False := by
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  have hr := rad_pos hn
  have hr' := rad_le_one hn
  have hi := hψ.injOn hn hr' hr
  obtain ⟨γ, hγ⟩ := hj
  have hc : ContinuousOn γ.extend (Icc 0 1) := γ.continuous_extend.continuousOn
  have hσ : ∀ z ∈ γ.extend '' Icc 0 1, z ∈ passage lam k := by
    rintro _ ⟨u, hu, rfl⟩; rw [γ.extend_apply hu]; exact hγ _
  refine false_of_crossing (ψ := psi lam) (δ := t) (α := a) (θ := θ) (α' := b)
    hψ.diff hi (fun _ hx => hψ.deriv_ne_zero hn hr' hr hx) ht ht' ha hb
    (by linarith [pi_pos]) (by linarith [pi_pos]) (σ := γ.extend)
      hc γ.extend_zero γ.extend_one ?_ ?_
  · exact fun h => outside_at_side hl he (norm_cis _) ht.le ht' (hσ _ h)
  let T := γ.extend '' Icc 0 1 ∪ (fun s : ℝ => psi lam (t * cis s)) '' Icc a b
  have hTc : IsCompact T := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn (hψ.diff.continuousOn.comp
      ((continuous_const.mul continuous_cis).continuousOn) fun s _ => mul_cis_mem_ball ht.le ht' s))
  have hκ : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hκ.eventually (gt_mem_nhds ht),
    hκ.eventually (gt_mem_nhds (sub_pos.2 ht'))] with κ hκ0 hκt hκr
  have hk : 0 < κ := hκ0
  have htκ : t + κ < rad lam := by linarith
  have hm : ∀ e : ℂ, e ^ 2 ^ (k + 1) = -1 → ‖e‖ = 1 → ∃ K : Set ℂ, IsPreconnected K ∧
      ¬ Bornology.IsBounded K ∧ psi lam ((t + κ : ℝ) * e) ∈ K ∧ Disjoint K T := by
    intro e he hen
    obtain ⟨K, -, hKp, hKu, hKm, hKs, hKd⟩ := dyadic_arm hl (by positivity) htκ he hen
    refine ⟨K, hKp, hKu, hKm, disjoint_left.2 ?_⟩
    rintro z hz (hz' | ⟨s, -, rfl⟩)
    · exact hKs z hz (hσ z hz')
    · exact disjoint_left.1 hKd hz ⟨_, mul_cis_mem_ball ht.le (by linarith) s, rfl⟩
  constructor
  swap
  · obtain ⟨_, hp, hu, hmem, hd⟩ := hm _ he (norm_cis _)
    exact hasLogOn_of_joined hTc hp hu hd hmem
  have he' : (-cis θ) ^ 2 ^ (k + 1) = -1 := by
    rw [pow_succ' (2 : ℕ), pow_mul, neg_sq, ← pow_mul, ← pow_succ']; exact he
  have hen : ‖-cis θ‖ = 1 := by simp [norm_cis]
  obtain ⟨K, hp, hu, hmem, hd⟩ := hm _ he' hen
  let A := (fun u : ℝ => psi lam (u * cis θ)) '' Icc 0 (t - κ)
  let B := (fun u : ℝ => psi lam (u * -cis θ)) '' Icc 0 (t + κ)
  have hball : ∀ {u : ℝ} {e : ℂ}, 0 ≤ u → u ≤ t + κ → ‖e‖ = 1 →
      (u : ℂ) * e ∈ ball (0 : ℂ) (rad lam) := fun {u e} hu hu' he => by
    rw [mem_ball_zero_iff, norm_mul, he, mul_one, Complex.norm_of_nonneg hu]; exact hu'.trans_lt htκ
  have hA : IsPreconnected A := isPreconnected_Icc.image _ (hψ.diff.continuousOn.comp
    (by fun_prop) fun u hu => hball hu.1 (by linarith [hu.2]) (norm_cis θ))
  have hB : IsPreconnected B := isPreconnected_Icc.image _ (hψ.diff.continuousOn.comp
    (by fun_prop) fun u hu => hball hu.1 hu.2 hen)
  have hAB : IsPreconnected (A ∪ B) := hA.union 0
    ⟨0, ⟨le_rfl, by linarith⟩, by simp [hψ.zero]⟩
    ⟨0, ⟨le_rfl, by linarith⟩, by simp [hψ.zero]⟩ hB
  have hABK : IsPreconnected (A ∪ B ∪ K) := hAB.union _
    (Or.inr ⟨t + κ, ⟨by positivity, le_rfl⟩, rfl⟩) hmem hp
  refine hasLogOn_of_joined hTc hABK (fun hb => hu (hb.subset subset_union_right)) ?_
    (Or.inl (Or.inl ⟨t - κ, ⟨by linarith, le_rfl⟩, rfl⟩))
  rw [disjoint_union_left]
  refine ⟨disjoint_left.2 ?_, hd⟩
  rintro z (⟨u, hU, rfl⟩ | ⟨u, hU, rfl⟩) (hz | ⟨s, hs, heq⟩)
  · exact outside_at_side hl he (norm_cis θ) hU.1 (by linarith [hU.2]) (hσ _ hz)
  · have h1 := hi (mul_cis_mem_ball ht.le ht' s)
      (hball hU.1 (by linarith [hU.2]) (norm_cis θ)) heq
    have h2 := congrArg norm h1
    rw [norm_mul, norm_cis, norm_mul, norm_cis, mul_one, mul_one, Complex.norm_of_nonneg ht.le,
      Complex.norm_of_nonneg hU.1] at h2
    linarith [hU.2]
  · exact outside_at_side hl he' hen hU.1 (hU.2.trans_lt htκ) (hσ _ hz)
  · have h1 := hi (mul_cis_mem_ball ht.le ht' s) (hball hU.1 hU.2 hen) heq
    have h2 := congrArg norm h1
    rw [norm_mul, norm_cis, norm_mul, hen, mul_one, mul_one, Complex.norm_of_nonneg ht.le,
      Complex.norm_of_nonneg hU.1] at h2
    rw [← h2] at h1
    have h3 := mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h1
    have h4 : cis (s - θ) = -1 := by
      rw [sub_eq_add_neg, cis_add, cis_neg, h3, neg_mul, mul_inv_cancel₀ (cis_ne_zero _)]
    have h5 := congrArg Complex.arg h4
    rw [cis, Complex.arg_exp_mul_I, (toIocMod_eq_self two_pi_pos).2
      (by constructor <;> linarith [hs.1, hs.2] : s - θ ∈ Ioc (-π) (-π + 2 * π)),
      Complex.arg_neg_one] at h5
    linarith [hs.2]

theorem no_diameter_join (hl : 0 < lam.re) {a b θ t u : ℝ} (ht : 0 < t) (ht' : t < rad lam)
    (hu : 0 < u) (hu' : u < rad lam) (ha : a < θ) (hb : θ < b) (ha' : θ - a < π)
    (hb' : b - θ < π) (he : cis θ ^ 2 ^ (k + 1) = -1)
    (hj : JoinedIn (passage lam k) (psi lam (t * cis a)) (psi lam (u * cis b))) : False :=
  no_diameter_crossing hl ht ht' ha hb ha' hb' he
    (hj.trans (polar_join hl (norm_cis _) hu hu' ht ht' hj.target_mem).symm)

end

private theorem no_upper_crossing (hl : 0 < lam.re) {t a : ℝ} (ht : 0 < t) (ht' : t < rad lam)
    (ha : Real.pi / 2 < a) (ha' : a ≤ Real.pi)
    (hj : JoinedIn (corridor lam) (psi lam t) (psi lam (t * cis a))) : False := by
  have hI : cis (π / 2) = Complex.I := by
    unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
  refine no_diameter_crossing (k := 0) (a := 0) (b := a) hl ht ht' (by positivity) ha
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by rw [hI]; exact Complex.I_sq) ?_
  simpa [passage, cis] using hj

theorem re_pos_upper_of_joined (hl : 0 < lam.re) {ω z : ℂ} (hω : ω ∈ ball (0 : ℂ) (rad lam))
    (hu : 0 ≤ ω.im) (hz : z ∈ rhp) (hf : cub lam z ∈ rhp)
    (hc : JoinedIn (corridor lam) z (psi lam ω)) : 0 < ω.re := by
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  have hw0 : ω ≠ 0 := by
    rintro rfl
    apply outside_at_side (k := 0) hl (e := Complex.I) Complex.I_sq Complex.norm_I
      le_rfl (rad_pos hn)
    rw [Complex.ofReal_zero, zero_mul]; exact hc.target_mem
  have h0 := norm_pos_iff.2 hw0
  have h1 : ‖ω‖ < rad lam := mem_ball_zero_iff.1 hω
  have he : (‖ω‖ : ℂ) * cis ω.arg = ω := Complex.norm_mul_exp_arg_mul_I ω
  have harg : 0 ≤ ω.arg := Complex.arg_nonneg_iff.2 hu
  rcases lt_trichotomy ω.arg (π / 2) with ha | ha | ha
  · have h := Real.cos_pos_of_mem_Ioo (x := ω.arg) ⟨by linarith [pi_pos], ha⟩
    rw [Complex.cos_arg hw0] at h
    exact (div_pos_iff_of_pos_right h0).1 h
  · have hI : cis (π / 2) = Complex.I := by
      unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
    rw [ha, hI] at he
    exact absurd (he.symm ▸ hc.target_mem : psi lam (‖ω‖ * Complex.I) ∈ corridor lam)
      (outside_at_side (k := 0) hl (e := Complex.I) Complex.I_sq Complex.norm_I h0.le h1)
  have hp := psi_mem_rhp hl h0 h1
  have hfp : cub lam (psi lam ‖ω‖) ∈ rhp := by
    rw [hψ.conj _ (ofReal_mem_ball h0.le h1), ← Complex.ofReal_pow]
    exact psi_mem_rhp hl (by positivity) (by nlinarith [rad_le_one hn, rad_pos hn])
  have hpc : IsPathConnected rhp := (convex_halfSpace_re_gt 0).isPathConnected ⟨_, hp⟩
  have hj := (hpc.joinedIn _ hfp _ hf).map (differentiableOn_invBranch hl).continuousOn
  rw [invBranch_cub hl hp hfp, invBranch_cub hl hz hf] at hj
  exfalso
  refine no_upper_crossing hl h0 h1 ha (Complex.arg_le_pi ω) ?_
  rw [he]
  refine (hj.mono ?_).trans hc
  rintro _ ⟨x, hx, rfl⟩
  left; rw [mem_preimage, (invBranch_mem hl hx).2]; exact hx

private theorem re_pos_upper (hl : 0 < lam.re) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) (rad lam))
    (hu : 0 ≤ ω.im) (hz : psi lam ω ∈ rhp) (hf : cub lam (psi lam ω) ∈ rhp) : 0 < ω.re :=
  re_pos_upper_of_joined hl hω hu hz hf (JoinedIn.refl (Or.inl hf))

theorem re_pos_of_psi_cub_mem_rhp (hl : 0 < lam.re) {ω : ℂ}
    (hω : ω ∈ ball (0 : ℂ) (rad lam)) (hz : psi lam ω ∈ rhp)
    (hf : cub lam (psi lam ω) ∈ rhp) : 0 < ω.re := by
  rcases le_total 0 ω.im with hu | hu
  · exact re_pos_upper hl hω hu hz hf
  have hn := ne_zero_of_re_pos hl
  have hc : conj ω ∈ ball (0 : ℂ) (rad (conj lam)) := by
    rw [rad_conj hn]; simpa using hω
  have he : psi (conj lam) (conj ω) = conj (psi lam ω) := by
    rw [psi_conj hn (by simpa using hω), Complex.conj_conj]
  have hfc : cub (conj lam) (psi (conj lam) (conj ω)) = conj (cub lam (psi lam ω)) := by
    simp only [he, cub, map_add, map_mul, map_pow]
  exact re_pos_upper (lam := conj lam) (ω := conj ω) (by simpa using hl) hc
    (by simpa using hu) (by rw [he]; exact hz) (by rw [hfc]; exact hf)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Exclusion of the invariant cut for non-dyadic parameters
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {ζ lam : ℂ}

theorem exists_in_cluster_neighbourhood (hw : lam ∈ clusterAt Ψ ζ) {S T : Set ℂ}
    (hS : S ∈ 𝓝 ζ) (hT : T ∈ 𝓝 lam) : ∃ w ∈ ball (0 : ℂ) 1, w ∈ S ∧ Ψ w ∈ T := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 : lam ∈ closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1)))) := mem_iInter.1 hw n
  obtain ⟨_, hx, x, ⟨hx1, hx2⟩, rfl⟩ := mem_closure_iff_nhds.1 h1 _ hT
  exact ⟨x, hx1, hb (ball_subset_ball hn.le hx2), hx⟩

theorem IsParam.clusterAt_subset_frontier (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    clusterAt Ψ ζ ⊆ frontier U := by
  intro x hx
  rw [h.comp.isOpen.frontier_eq]
  constructor
  · exact closure_mono ((image_mono inter_subset_left).trans h.maps.image_subset)
      (mem_iInter.1 hx 0)
  · intro hxU
    have hθ : ContinuousAt Θ x := (h.diff_inv.differentiableAt
      (h.comp.isOpen.mem_nhds hxU)).continuousAt
    have hθx : Θ x = ζ := eq_of_mem_clusterAt hx hθ
      ((tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun w hw => (h.left_inv w hw).symm))
    have hm := h.maps_inv hxU
    rw [hθx, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ] at hm
    exact lt_irrefl _ hm

theorem IsParamComp.critIter_notMem_basin (h : IsParamComp U) (hl : lam ∈ frontier U) (n : ℕ) :
    critIter n lam ∉ basin lam := fun hb => h.frontier_notMem hl (mem_paramSet_of_mem_closure
      (closure_mono h.subset (frontier_subset_closure hl)) ((iterate_mem_basin_iff n).1 hb))

theorem IsParamComp.norm_critIter_le (h : IsParamComp U) (hl : lam ∈ closure U) (n : ℕ) :
    ‖critIter n lam‖ ≤ ‖lam‖ + 2 := by
  have hc : IsClosed {μ : ℂ | ‖critIter n μ‖ ≤ ‖μ‖ + 2} :=
    isClosed_le (differentiable_critIter n).continuous.norm (by fun_prop)
  refine closure_minimal (s := U) (t := {μ : ℂ | ‖critIter n μ‖ ≤ ‖μ‖ + 2}) ?_ hc hl
  intro μ hμ
  have hm := (iterate_mem_basin_iff n).2 (immBasin_subset μ (h.subset hμ))
  exact (mem_ball_zero_iff.1 (basin_subset_ball μ hm)).le

theorem IsParamComp.critIter_notMem_outer (h : IsParamComp U) (hl : lam ∈ closure U) (n : ℕ) :
    critIter n lam ∉ outer lam := by
  intro hm
  have : ‖lam‖ + 1000000 ≤ ‖critIter n lam‖ := hm
  linarith [h.norm_critIter_le hl n]

theorem IsParam.critIter_eq_psi (h : IsParam U Ψ Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw0 : w ≠ 0) (n : ℕ) :
    (w ^ 2) ^ 2 ^ (n + 1) ∈ ball (0 : ℂ) (rad (Ψ w)) ∧
      critIter (n + 1) (Ψ w) = psi (Ψ w) ((w ^ 2) ^ 2 ^ (n + 1)) := by
  have hn := h.ne_zero hw hw0
  have hU := h.comp.subset (h.maps hw)
  have hq := sq_eq_critQ_of_isCritPt hn hU
    (by rw [mem_sphere_zero_iff_norm, norm_pow, h.rad_eq w hw hw0]) (h.crit w hw hw0)
  have hs := critQ_spec hn ((rad_lt_one_iff hn).2 hU)
  rw [pow_succ' (2 : ℕ) n, pow_mul, hq]
  refine ⟨pow_pow_mem_ball two_ne_zero (rad_le_one hn) hs.2.1 n, ?_⟩
  rw [← (isInvCoord_psi hn).iterate (rad_le_one hn) hs.2.1 n, hs.2.2.1]
  exact Function.iterate_succ_apply _ _ _

theorem IsParam.re_nonneg_of_iter_mem_rhp (h : IsParam U Ψ Θ)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (n : ℕ)
    (hn : critIter (n + 1) lam ∈ rhp) (hn' : critIter (n + 1 + 1) lam ∈ rhp) :
    0 ≤ ((ζ ^ 2) ^ 2 ^ (n + 1)).re := by
  by_contra! hneg
  have hz : ζ ≠ 0 := by
    intro hz; simp [hz] at hζ
  have hS : ∀ᶠ w : ℂ in 𝓝 ζ, w ≠ 0 ∧ ((w ^ 2) ^ 2 ^ (n + 1)).re < 0 :=
    Eventually.and (isOpen_ne.mem_nhds hz) ((isOpen_lt (by fun_prop :
      Continuous fun w : ℂ => ((w ^ 2) ^ 2 ^ (n + 1)).re) continuous_const).mem_nhds hneg)
  have hT : ∀ᶠ μ in 𝓝 lam, μ ∈ rhp ∧ critIter (n + 1) μ ∈ rhp ∧
      critIter (n + 1 + 1) μ ∈ rhp :=
    Eventually.and (isOpen_rhp.mem_nhds hl)
      (Eventually.and ((isOpen_rhp.preimage (differentiable_critIter _).continuous).mem_nhds hn)
        ((isOpen_rhp.preimage (differentiable_critIter _).continuous).mem_nhds hn'))
  obtain ⟨w, hw1, ⟨hw0, hwneg⟩, hμ, h1, h2⟩ := exists_in_cluster_neighbourhood hw hS hT
  obtain ⟨hmem, he⟩ := h.critIter_eq_psi hw1 hw0 n
  rw [critIter_succ, he] at h2
  rw [he] at h1
  exact (re_pos_of_psi_cub_mem_rhp hμ hmem h1 h2).not_ge hwneg.le

theorem eq_one_of_re_doubling_nonneg {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ n : ℕ, 0 ≤ (z ^ 2 ^ n).re) : z = 1 := by
  have hnorm : ∀ n : ℕ, ‖z ^ 2 ^ n‖ = 1 := by simp [norm_pow, hz]
  have aux : ∀ n : ℕ, (2 : ℝ) ^ n * (1 - z.re) ≤ 1 - (z ^ 2 ^ n).re := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Complex.sq_norm (z ^ 2 ^ n)
      rw [hnorm, Complex.normSq_apply] at h1
      have h2 := Complex.re_le_norm (z ^ 2 ^ n)
      rw [hnorm] at h2
      rw [pow_succ, pow_succ, pow_mul, sq, Complex.mul_re]
      nlinarith [mul_nonneg (h n) (sub_nonneg.2 h2)]
  have hre : z.re = 1 := by
    refine le_antisymm ((Complex.re_le_norm z).trans hz.le) ?_
    by_contra! hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (1 - z.re)) (one_lt_two : (1 : ℝ) < 2)
    have := (div_lt_iff₀ (sub_pos.2 hlt)).1 hn
    linarith [aux n, h n]
  have hi := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, hre] at hi
  exact Complex.ext hre (show z.im = 0 by nlinarith)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
