/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Multiplicity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Connected

/-!
# Aperiodic parameter impressions
-/

@[expose] public section

/-!
## Exclusion of the right inverse branch at a change of digit
-/

section

open Set Metric Filter Topology ComplexConjugate

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam x y w ζ : ℂ} {U : Set ℂ} {Ψ Θ : ℂ → ℂ}

theorem continuousAt_rad (hl : lam ≠ 0) : ContinuousAt rad lam := by
  by_cases hp : lam ∈ paramSet
  · have hq := (differentiableAt_critQ hl hp).continuousAt.norm.sqrt
    have he : rad =ᶠ[𝓝 lam] fun μ => √‖critQ μ‖ := by
      filter_upwards [isOpen_paramSet.mem_nhds hp, isOpen_ne.mem_nhds hl] with μ hμ hn
      rw [(critQ_spec hn ((rad_lt_one_iff hn).2 hμ)).1, Real.sqrt_sq (rad_pos hn).le]
    exact hq.congr he.symm
  · have he := (rad_le_one hl).antisymm (not_lt.1 fun hr => hp ((rad_lt_one_iff hl).1 hr))
    refine tendsto_order.2 ⟨fun a ha => eventually_lt_rad hl ha, fun a ha => ?_⟩
    rw [he] at ha
    filter_upwards [isOpen_ne.mem_nhds hl] with μ hμ using (rad_le_one hμ).trans_lt ha

theorem conj_mem_slit (h : x ∈ slit lam) : conj x ∈ slit (conj lam) := by
  obtain ⟨n, hn⟩ := mem_slit_iff.1 h
  have he : (cub (conj lam))^[n] (conj x) = conj ((cub lam)^[n] x) := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (cub lam), ih]
      simp only [cub, map_add, map_mul, map_pow]
  refine mem_slit_iff.2 ⟨n, ?_⟩
  rw [he]
  exact ⟨hn.1, by simpa [outR] using hn.2⟩

theorem re_pos_of_mem_cell_two (hl : 0 < lam.re) (hw : w ∈ ball (0 : ℂ) (rad lam))
    (hx : x ∈ rhp) (hf : cub lam x ∈ rhp) (hm : psi lam w ∈ cell lam 2 x) : 0 < w.re := by
  have hpc := (isOpen_cell lam 2 x).isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (cell_left hm))
  have hj := hpc.joinedIn _ (cell_self (cell_left hm)) _ hm
  rcases le_total 0 w.im with hu | hu
  · exact re_pos_upper_of_joined hl hw hu hx hf
      (hj.mono fun _ hz => Or.inr (slit_subset hl (cell_subset _ _ _ hz)))
  have hn := ne_zero_of_re_pos hl
  have hc : conj w ∈ ball (0 : ℂ) (rad (conj lam)) := by
    rw [rad_conj hn]; simpa using hw
  have he : psi (conj lam) (conj w) = conj (psi lam w) := by
    rw [psi_conj hn (by simpa using hw), Complex.conj_conj]
  have hfc : cub (conj lam) (conj x) = conj (cub lam x) := by
    simp only [cub, map_add, map_mul, map_pow]
  refine re_pos_upper_of_joined (lam := conj lam) (ω := conj w) (z := conj x) hl hc
    (by simpa using hu) hx (by rw [hfc]; exact hf) ?_
  rw [he]
  refine (hj.map Complex.continuous_conj.continuousOn).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  right
  have hy' : cub lam (cub lam y) ∈ slit lam := cell_subset _ _ _ hy
  have hyc : cub (conj lam) (cub (conj lam) (conj y)) ∈ slit (conj lam) := by
    simpa only [cub, map_add, map_mul, map_pow] using conj_mem_slit hy'
  exact slit_subset (lam := conj lam) hl hyc

theorem norm_eq_of_notMem_slit (hl : 0 < lam.re) (hw : w ∈ ball (0 : ℂ) (rad lam))
    (h : psi lam w ∉ slit lam) : w = (‖w‖ : ℂ) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hn := ne_zero_of_re_pos hl
  have hψ := isInvCoord_psi hn
  have hr := rad_le_one hn
  have hr0 := rad_pos hn
  have hmem : ∀ n : ℕ, w ^ 2 ^ n ∈ ball (0 : ℂ) (rad lam) := pow_pow_mem_ball two_ne_zero hr hw
  have hbd : ∀ n : ℕ, ‖psi lam (w ^ 2 ^ n)‖ < outR lam := by
    intro n
    have h1 := mem_ball_zero_iff.1 (basin_subset_ball _ (hψ.mem_basin hr hr0 (hmem n)))
    unfold outR; linarith
  have hnext : ∀ n : ℕ, cub lam (psi lam (w ^ 2 ^ n)) = psi lam (w ^ 2 ^ (n + 1)) := by
    intro n; rw [hψ.conj _ (hmem n), ← pow_mul, ← pow_succ]
  have hpos : ∀ n : ℕ, psi lam (w ^ 2 ^ n) ∈ rhp := by
    intro n
    refine mem_rhp_of_notMem_slit hl (hψ.ne_crit hn hr hr0 (hmem n) (pow_ne_zero _ hw0)).1 ?_
      (hbd n) (by rw [hnext]; exact hbd _)
    intro hs
    rw [← hψ.iterate hr hw] at hs
    exact h (room_subset_slit lam n hs)
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have he : w / (‖w‖ : ℂ) = 1 := by
    refine eq_one_of_re_doubling_nonneg (by simp [hp.ne']) (fun n => ?_)
    have h1 := re_pos_of_psi_cub_mem_rhp hl (hmem n) (hpos n) (by rw [hnext]; exact hpos _)
    rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact div_nonneg h1.le (by positivity)
  exact (div_eq_one_iff_eq (by exact_mod_cast hp.ne')).1 he

theorem quadrant_mem_room (hl : 0 < lam.re) (hw : w ∈ ball (0 : ℂ) (rad lam))
    (hr : w.re < 0) (hi : w.im ≠ 0) : psi lam w ∈ room lam 2 := by
  have hn := ne_zero_of_re_pos hl
  rw [room, mem_preimage, (isInvCoord_psi hn).iterate (rad_le_one hn) hw 2]
  by_contra hno
  have he := norm_eq_of_notMem_slit hl (pow_pow_mem_ball two_ne_zero (rad_le_one hn) hw 2) hno
  rw [norm_pow, Complex.ofReal_pow, show (2 : ℕ) ^ 2 = 2 * 2 from rfl, pow_mul, pow_mul] at he
  have him : (w ^ 2).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 he with he | he <;>
      rw [he] <;> simp [← Complex.ofReal_pow]
  rw [sq, Complex.mul_im] at him
  exact mul_ne_zero hr.ne hi (by linarith)

noncomputable def quadrant (e : ℂ) : Set ℂ := {v | v.re < 0} ∩
  (if 0 < e.im then {v | 0 < v.im} else {v | v.im < 0})

theorem quadrant_properties (e : ℂ) : IsOpen (quadrant e) ∧ Convex ℝ (quadrant e) ∧
    ∀ v ∈ quadrant e, v.re < 0 ∧ v.im ≠ 0 := by
  unfold quadrant
  split
  · exact ⟨(isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im),
      (convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _),
      fun v h => ⟨h.1, (show 0 < v.im from h.2).ne'⟩⟩
  · exact ⟨(isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const),
      (convex_halfSpace_re_lt _).inter (convex_halfSpace_im_lt _),
      fun v h => ⟨h.1, (show v.im < 0 from h.2).ne⟩⟩

theorem quadrant_smul {e : ℂ} (hr : e.re < 0) (hi : e.im ≠ 0) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * e ∈ quadrant e := by
  refine ⟨by rw [mem_ofPred_eq, Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg ht hr, ?_⟩
  split
  next h => rw [mem_ofPred_eq, Complex.im_ofReal_mul]; exact mul_pos ht h
  next h =>
    rw [mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg ht ((not_lt.1 h).lt_of_ne hi)

noncomputable def marker (e μ : ℂ) := psi μ (((rad μ / 2 : ℝ) : ℂ) * e)

theorem marker_ball (hl : 0 < lam.re) {e : ℂ} (he : ‖e‖ = 1) :
    ((rad lam / 2 : ℝ) : ℂ) * e ∈ ball (0 : ℂ) (rad lam) := by
  have hr := rad_pos (ne_zero_of_re_pos hl)
  rw [mem_ball_zero_iff, norm_mul, he, mul_one, Complex.norm_of_nonneg (by positivity)]
  linarith

theorem continuousAt_marker (hl : 0 < lam.re) {e : ℂ} (he : ‖e‖ = 1) :
    ContinuousAt (marker e) lam := by
  have hn := ne_zero_of_re_pos hl
  have hr := continuousAt_rad hn
  exact ContinuousAt.comp (g := Function.uncurry psi)
    (f := fun μ => (μ, ((rad μ / 2 : ℝ) : ℂ) * e))
    (continuousAt_uncurry_psi hn (mem_ball_zero_iff.1 (marker_ball hl he))) (by fun_prop)

theorem marker_cell (hl : 0 < lam.re) {e : ℂ} (he : ‖e‖ = 1) (hr : e.re < 0) (hi : e.im ≠ 0)
    (hx : x ∈ ball (0 : ℂ) (rad lam)) (hq : x ∈ quadrant e) :
    marker e lam ∈ cell lam 2 (psi lam x) := by
  have hn := ne_zero_of_re_pos hl
  have hr0 := rad_pos hn
  have hc :=
    (((convex_ball (0 : ℂ) (rad lam)).inter (quadrant_properties e).2.1).isPreconnected).image
    (psi lam) (((isInvCoord_psi hn).diff.continuousOn).mono inter_subset_left)
  refine hc.subset_connectedComponentIn ⟨_, ⟨hx, hq⟩, rfl⟩ ?_
    ⟨_, ⟨marker_ball hl he, quadrant_smul hr hi (by positivity)⟩, rfl⟩
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  exact quadrant_mem_room hl hv ((quadrant_properties e).2.2 _ hv').1
    ((quadrant_properties e).2.2 _ hv').2

theorem IsParam.no_rhp_on_piece (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (hch : code (ζ ^ 2) n ≠ code (ζ ^ 2) (n + 1))
    {μ : ℂ} (hμ : μ ∈ piece (n + 2) lam) : ¬ (critIter n μ ∈ rhp ∧ critIter (n + 1) μ ∈ rhp) := by
  let e := (ζ ^ 2) ^ 2 ^ n
  have hz : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, mem_sphere_zero_iff_norm.1 hζ, one_pow]
  have he : ‖e‖ = 1 := by rw [show e = _ from rfl, norm_pow, hz, one_pow]
  have hi : e.im ≠ 0 := ne_real_of_nondyadic hz hd _
  have hi' := ne_real_of_nondyadic hz hd (n + 1)
  unfold code at hch
  rw [pow_succ (2 : ℕ), pow_mul] at hi' hch
  have hr : e.re < 0 := re_neg_of_change hi' hch
  have hq : e ∈ quadrant e := by simpa using quadrant_smul hr hi one_pos
  have hopen := (quadrant_properties e).1.preimage
    (show Continuous fun w : ℂ => (w ^ 2) ^ 2 ^ n by fun_prop)
  have hz0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  let P := piece (n + 2) lam
  have hP : P ⊆ parRoom (n + 2) := piece_subset _ _
  obtain ⟨w, hw1, ⟨hw0, hwq⟩, hwP⟩ := exists_in_cluster_neighbourhood hw
    ((isOpen_ne.inter hopen).mem_nhds ⟨hz0, hq⟩)
    ((isOpen_piece (n + 2) lam).mem_nhds (h.mem_piece hζ hw hl hd _))
  have hmark : marker e (Ψ w) ∈ cell (Ψ w) 2 (critIter n (Ψ w)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨h1, h2⟩ := h.critIter_eq_psi hw1 hw0 m
    rw [h2]; exact marker_cell (hP hwP).1 he hr hi h1 hwq
  have hab := cell_iff_on (P := P) isPreconnected_connectedComponentIn 2 (fun a ha => (hP ha).1)
    (fun a ha => (hP ha).2.1) (fun a ha => room_anti a (by omega : 2 ≤ n + 2) (hP ha).2.2)
    (fun _ _ => (differentiable_critIter n).continuous.continuousAt)
    (fun a ha => continuousAt_marker (hP ha).1 he)
    (fun a ha => (critIter_mem_room_iff a n 2).2 (hP ha).2.2)
    (fun a ha => by
      have h0 := rad_pos (ne_zero_of_re_pos (hP ha).1)
      have h1 := (quadrant_properties e).2.2 _ (quadrant_smul hr hi
        (show 0 < rad a / 2 by positivity))
      exact quadrant_mem_room (hP ha).1 (marker_ball (hP ha).1 he) h1.1 h1.2) hwP hμ
  rintro ⟨hx, hy⟩
  rw [critIter_succ] at hy
  have hpos := re_pos_of_mem_cell_two (hP hμ).1 (marker_ball (hP hμ).1 he) hx hy (hab.1 hmark)
  rw [Complex.re_ofReal_mul] at hpos
  have := rad_pos (ne_zero_of_re_pos (hP hμ).1)
  exact (mul_neg_of_pos_of_neg (by positivity : 0 < rad μ / 2) hr).not_ge hpos.le

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Compact localisation at a change of digit
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam z ζ : ℂ} {n m : ℕ} {U : Set ℂ} {Ψ Θ : ℂ → ℂ}

def middle (lam : ℂ) : Set ℂ :=
  {z | 1 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 200 ∧ ‖cub lam z‖ ≤ 200 ∧ ‖cub lam (cub lam z)‖ ≤ 200 ∧
    ¬ (z ∈ rhp ∧ cub lam z ∈ rhp)}

theorem closed_middle : IsClosed {p : ℂ × ℂ | p.2 ∈ middle p.1} := by
  have h2 : Continuous (fun p : ℂ × ℂ => cub p.1 (cub p.1 p.2)) :=
    continuous_uncurry_cub.comp (continuous_fst.prodMk continuous_uncurry_cub)
  exact (isClosed_le continuous_const continuous_snd.norm).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter
    ((isClosed_le continuous_uncurry_cub.norm continuous_const).inter
    ((isClosed_le h2.norm continuous_const).inter
    (((isOpen_rhp.preimage continuous_snd).inter
      (isOpen_rhp.preimage continuous_uncurry_cub)).isClosed_compl))))

theorem compact_middle (lam : ℂ) : IsCompact (middle lam) := by
  refine isCompact_iff_isClosed_bounded.2 ⟨closed_middle.preimage (Continuous.prodMk_right lam), ?_⟩
  exact isBounded_iff_forall_norm_le.2 ⟨200, fun _ hz => hz.2.1⟩

theorem middle_subset (hl : 0 < lam.re) : middle lam ⊆ slit lam := by
  rintro z ⟨hz, h0, h1, h2, hneg⟩
  have hR : 200 < outR lam := by unfold outR; linarith [norm_nonneg lam]
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  by_contra hs
  have hp := mem_rhp_of_notMem_slit hl hz0 hs (h0.trans_lt hR) (h1.trans_lt hR)
  have hf : cub lam z ≠ 0 := by
    rw [show cub lam z = z ^ 2 * (lam + z) by unfold cub; ring]
    exact mul_ne_zero (pow_ne_zero _ hz0) (ne_zero_of_re_pos (by
      rw [Complex.add_re]; exact add_pos hl hp))
  exact hneg ⟨hp, mem_rhp_of_notMem_slit hl hf (fun h => hs (mem_slit_of_cub h))
    (h1.trans_lt hR) (h2.trans_lt hR)⟩

theorem eventually_middle_subset {O : Set ℂ} (ho : IsOpen O) (h : middle lam ⊆ O) :
    ∀ᶠ μ in 𝓝 lam, middle μ ⊆ O := by
  have hA : ∀ᶠ μ in 𝓝 lam, ∀ w ∈ closedBall (0 : ℂ) 200, w ∈ middle μ → w ∈ O := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro w _
    by_cases hw : w ∈ middle lam
    · filter_upwards [(ho.preimage continuous_snd).mem_nhds (x := (lam, w)) (h hw)]
        with p hp _ using hp
    · filter_upwards [closed_middle.isOpen_compl.mem_nhds (x := (lam, w)) hw]
        with p hp h using (hp h).elim
  filter_upwards [hA] with μ hμ w hw using hμ w (mem_closedBall_zero_iff.2 hw.2.1) hw

theorem norm_lt_of_mem_next (h : lam ∈ parRoom (n + 1)) : ‖critIter n lam‖ < 200 := by
  have hnext : ‖critIter (n + 1) lam‖ < outR lam := norm_lt_outR_of_mem_slit h.1 h.2.2
  rw [critIter_succ, show cub lam (critIter n lam) = (critIter n lam) ^ 2 * (lam + critIter n lam)
    by unfold cub; ring, norm_mul, norm_pow] at hnext
  by_contra! hn
  have hl := norm_sub_norm_le (critIter n lam) (-lam)
  rw [sub_neg_eq_add, norm_neg, add_comm] at hl
  have hge : (200 : ℝ) ^ 2 * 196 ≤ ‖critIter n lam‖ ^ 2 * ‖lam + critIter n lam‖ :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hn _)
      (by linarith [h.2.1]) (by norm_num) (sq_nonneg _)
  unfold outR at hnext; linarith [h.2.1]

theorem small_critIter (hb : ‖lam‖ < 4) (hn : ‖critIter n lam‖ < 1 / 64) (hm : n < m) :
    ‖critIter m lam‖ < 1 / 128 := by
  have ht : (lam, critIter n lam) ∈ trap :=
    ⟨by linarith, by nlinarith [norm_nonneg (critIter n lam)]⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk, Nat.add_comm (n + 1) k, critIter, Function.iterate_add_apply,
    Function.iterate_succ_apply']
  have h1 := (iterate_mem_trap (cub_mem_trap ht) k).2
  have h2 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)
  exact h1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt
    ((norm_cub_le_of_mem_trap ht).trans_lt (by linarith : ‖critIter n lam‖ / 2 < 1 / 128)))

theorem IsParam.mem_middle_or_small (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    (hn : 1 ≤ n) (hch : code (ζ ^ 2) n ≠ code (ζ ^ 2) (n + 1))
    {μ : ℂ} (hμ : μ ∈ piece (n + 3) lam) :
    critIter n μ ∈ middle μ ∨ ‖critIter n μ‖ < 1 / 64 := by
  refine or_iff_not_imp_right.2 fun hno => ?_
  have hb : ∀ i ≤ n + 2, ‖critIter i μ‖ < 200 := fun i hi => norm_lt_of_mem_next
    (piece_subset _ _ (piece_anti lam (by omega : i + 1 ≤ n + 3) hμ))
  refine ⟨not_lt.1 hno, (hb n (by omega)).le, ?_, ?_, ?_⟩
  · rw [← critIter_succ]; exact (hb _ (by omega)).le
  · rw [← critIter_succ, ← critIter_succ]; exact (hb _ (by omega)).le
  · rw [← critIter_succ]
    exact h.no_rhp_on_piece hζ hw hl hd hn hch (piece_anti lam (by omega : n + 2 ≤ n + 3) hμ)

theorem IsParamComp.norm_critIter_lower (h : IsParamComp U) (hμ : lam ∈ frontier U)
    (hb : ‖lam‖ < 4) (n : ℕ) : 1 / 64 ≤ ‖critIter n lam‖ := by
  by_contra! hn
  exact h.critIter_notMem_basin hμ n (mem_basin_of_mem_trap
    ⟨by linarith, by nlinarith [norm_nonneg (critIter n lam)]⟩)

structure IsScreen (lam : ℂ) (g : ℂ → ℝ) (K V : Set ℂ) : Prop where
  compact : IsCompact K
  subset : K ⊆ slit lam
  size : ∀ z ∈ K, 1 / 128 < ‖z‖ ∧ ‖z‖ < 500
  openV : IsOpen V
  middleV : ∀ᶠ μ in 𝓝 lam, middle μ ⊆ V
  smooth : ContDiff ℝ 1 g
  one : ∀ z ∈ V, g z = 1
  zero : ∀ z ∉ K, g z = 0

theorem exists_screen (hl : 0 < lam.re) : ∃ g K V, IsScreen lam g K V := by
  let D := slit lam ∩ {z : ℂ | 1 / 128 < ‖z‖ ∧ ‖z‖ < 500}
  have hD : IsOpen D := (isOpen_slit lam).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hsub : middle lam ⊆ D := fun w hw =>
    ⟨middle_subset hl hw, by linarith [hw.1], by linarith [hw.2.1]⟩
  obtain ⟨O, ho, hO, hOD, hK⟩ := exists_open_between_and_isCompact_closure
    (compact_middle lam) hD hsub
  obtain ⟨V, hv, hV, hVO, -⟩ := exists_open_between_and_isCompact_closure
    (compact_middle lam) ho hO
  obtain ⟨f, hsf, hf, hfr⟩ := ho.exists_contDiff_support_eq (n := 1)
  obtain ⟨g, hsg, hg, hgr⟩ := isClosed_closure.isOpen_compl.exists_contDiff_support_eq
    (s := (closure V)ᶜ) (n := 1)
  have hne : ∀ z, (f + g) z ≠ 0 := by
    intro z he
    have hf0 := (hfr (mem_range_self (f := f) z)).1
    have hg0 := (hgr (mem_range_self (f := g) z)).1
    rw [Pi.add_apply] at he
    have hff : z ∉ O := by rw [← hsf, Function.mem_support, not_not]; linarith
    have hgg : z ∈ closure V := by
      by_contra h
      have hh : z ∈ Function.support g := by rw [hsg]; exact h
      exact hh (by linarith)
    exact hff (hVO hgg)
  refine ⟨f / (f + g), closure O, V, hK, fun _ h => (hOD h).1, fun _ h => (hOD h).2,
    hv, eventually_middle_subset hv hV, hf.div (hf.add hg) hne, ?_, ?_⟩
  · intro z hz
    have hf' : f z ≠ 0 := show z ∈ Function.support f from hsf.symm ▸ hVO (subset_closure hz)
    have hg' : g z = 0 := by
      by_contra h
      have h1 : z ∈ Function.support g := h
      rw [hsg] at h1; exact h1 (subset_closure hz)
    simp [hg', hf']
  · intro z hz
    have hf' : f z = 0 := by
      by_contra h
      have h1 : z ∈ Function.support f := h
      rw [hsf] at h1; exact hz (subset_closure h1)
    simp [hf']

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Disjointly supported gradients on parameter pieces
-/

section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {lam ζ μ : ℂ} {n m : ℕ} {U K V : Set ℂ} {Ψ Θ : ℂ → ℂ} {g : ℂ → ℝ}

def screen (lam : ℂ) (g : ℂ → ℝ) (n : ℕ) := (piece n lam).indicator (g ∘ critIter n)

theorem screen_on (g : ℂ → ℝ) (hμ : μ ∈ piece n lam) :
    screen lam g n =ᶠ[𝓝 μ] g ∘ critIter n := by
  filter_upwards [(isOpen_piece _ _).mem_nhds hμ] with y hy using indicator_of_mem hy _

theorem IsScreen.off (hg : IsScreen lam g K V) (hμ : μ ∉ piece n lam)
    (hc : μ ∈ closure (piece n lam) → critIter n μ ∈ K → μ ∈ piece n lam) :
    screen lam g n =ᶠ[𝓝 μ] fun _ => 0 := by
  by_cases h : μ ∈ closure (piece n lam)
  · have hne : critIter n μ ∉ K := fun h' => hμ (hc h h')
    filter_upwards [(hg.compact.isClosed.isOpen_compl.preimage
      (differentiable_critIter n).continuous).mem_nhds hne] with y hy
    by_cases hy' : y ∈ piece n lam
    · rw [screen, indicator_of_mem hy', Function.comp_apply]; exact hg.zero _ hy
    · exact indicator_of_notMem hy' _
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact indicator_of_notMem (fun h' => hy (subset_closure h')) _

theorem IsScreen.contDiff (hg : IsScreen lam g K V) {s : ℝ}
    (hc : ∀ μ ∈ ball lam s, μ ∈ closure (piece n lam) → critIter n μ ∈ K → μ ∈ piece n lam) :
    ContDiffOn ℝ 1 (screen lam g n) (ball lam s) := by
  intro μ hμ
  apply ContDiffAt.contDiffWithinAt
  by_cases h : μ ∈ piece n lam
  · have h1 := hg.smooth.comp ((differentiable_critIter n).contDiff.restrict_scalars ℝ)
    exact h1.contDiffAt.congr_of_eventuallyEq (screen_on g h)
  · exact contDiffAt_const.congr_of_eventuallyEq (hg.off h (hc μ hμ))

theorem IsScreen.fderiv_zero (hg : IsScreen lam g K V) {s : ℝ} (hμ : μ ∈ ball lam s)
    (hc : μ ∈ closure (piece n lam) → critIter n μ ∈ K → μ ∈ piece n lam)
    (he : μ ∉ locSet lam s n (K \ V)) : fderiv ℝ (screen lam g n) μ = 0 := by
  by_cases hp : μ ∈ piece n lam
  swap
  · rw [(hg.off hp hc).fderiv_eq]; simp
  have hid := screen_on g hp
  by_cases hk : critIter n μ ∈ K
  · have hv : critIter n μ ∈ V := by_contra fun h => he ⟨⟨hμ, hp⟩, hk, h⟩
    have h1 : g ∘ critIter n =ᶠ[𝓝 μ] fun _ => 1 := by
      filter_upwards [(hg.openV.preimage (differentiable_critIter n).continuous).mem_nhds hv]
        with y hy using hg.one _ hy
    rw [(hid.trans h1).fderiv_eq]; simp
  · have h1 : g ∘ critIter n =ᶠ[𝓝 μ] fun _ => 0 := by
      filter_upwards [(hg.compact.isClosed.isOpen_compl.preimage
        (differentiable_critIter n).continuous).mem_nhds hk] with y hy using hg.zero _ hy
    rw [(hid.trans h1).fderiv_eq]; simp

theorem IsScreen.gradient (hg : IsScreen lam g K V) (hp : μ ∈ piece n lam) :
    ‖fderiv ℝ (screen lam g n) μ‖ ≤ ‖fderiv ℝ g (critIter n μ)‖ * ‖deriv (critIter n) μ‖ := by
  have hc := ((differentiable_critIter n) μ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hd := (hg.smooth.differentiable one_ne_zero (critIter n μ)).hasFDerivAt.comp μ hc
  rw [(screen_on g hp).fderiv_eq, hd.fderiv]
  simpa only [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
    using (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (critIter n μ))
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (critIter n) μ)).restrictScalars ℝ))

theorem IsScreen.energy (hg : IsScreen lam g K V) {b : ℕ → ℕ} (ha : AreaBound lam b K) :
    ∃ t > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ s ≤ t, ∀ n ≥ 4,
      ∫⁻ μ in locSet lam s n (K \ V), ‖fderiv ℝ (screen lam g n) μ‖ₑ ^ 2 ≤ A * 2 ^ b n := by
  obtain ⟨t, ht, C, hC, h⟩ := ha
  obtain ⟨M, hM⟩ := hg.compact.exists_bound_of_continuousOn
    (hg.smooth.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨t, ht, ENNReal.ofReal M ^ 2 * C, by finiteness, fun s hs n hn => ?_⟩
  have hsub : locSet lam s n (K \ V) ⊆ locSet lam t n K := fun _ h =>
    ⟨⟨ball_subset_ball hs h.1.1, h.1.2⟩, h.2.1⟩
  refine (lintegral_mono_set hsub).trans ?_
  have hmeas : MeasurableSet (locSet lam t n K) :=
    (isOpen_ball.inter (isOpen_piece _ _)).measurableSet.inter
      (hg.compact.measurableSet.preimage (differentiable_critIter n).continuous.measurable)
  have hpt : ∀ μ ∈ locSet lam t n K, ‖fderiv ℝ (screen lam g n) μ‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * ‖deriv (critIter n) μ‖ₑ ^ 2 := by
    intro μ hμ
    have h1 := ENNReal.ofReal_le_ofReal (hg.gradient hμ.1.2)
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h1
    have h2 := ENNReal.ofReal_le_ofReal (hM _ hμ.2)
    rw [ofReal_norm] at h2
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans (by rw [mul_pow]; gcongr)
  refine (setLIntegral_mono' hmeas hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc]
  exact mul_le_mul_right (h n hn) _

theorem IsParam.screen_disjoint (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    (hg : IsScreen lam g K V) {s : ℝ} (hs : ∀ y ∈ ball lam s, middle y ⊆ V)
    (hn : 1 ≤ n) (hch : code (ζ ^ 2) n ≠ code (ζ ^ 2) (n + 1)) (hm : n + 3 ≤ m) :
    Disjoint (locSet lam s n (K \ V)) (locSet lam s m (K \ V)) := by
  rw [disjoint_left]
  intro μ hμ hμ'
  have h1 := piece_anti lam hm hμ'.1.2
  rcases h.mem_middle_or_small hζ hw hl hd hn hch h1 with h2 | h2
  · exact hμ.2.2 (hs μ hμ.1.1 h2)
  · have h3 := small_critIter (piece_subset _ _ hμ.1.2).2.1 h2 (by omega : n < m)
    exact h3.not_ge (hg.size _ hμ'.2.1).1.le

theorem IsParam.screen_one (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    (hg : IsScreen lam g K V) (hn : 1 ≤ n) (hch : code (ζ ^ 2) n ≠ code (ζ ^ 2) (n + 1))
    (hp : μ ∈ piece (n + 3) lam) (hμ : μ ∈ frontier U) (hv : middle μ ⊆ V) :
    screen lam g n μ = 1 := by
  have hsmall := h.comp.norm_critIter_lower hμ (piece_subset _ _ hp).2.1 n
  have hm := (h.mem_middle_or_small hζ hw hl hd hn hch hp).resolve_right (not_lt.2 hsmall)
  rw [screen, indicator_of_mem (piece_anti lam (by omega : n ≤ n + 3) hp), Function.comp_apply]
  exact hg.one _ (hv hm)

theorem IsParamComp.screen_zero (h : IsParamComp U) (hμ : lam ∈ frontier U)
    (hg : IsScreen lam g K V) {η : ℝ} (hη : 0 < η) :
    ∃ N, ∀ n ≥ N, ∀ r ≥ η, ∃ y ∈ sphere lam r, screen lam g n y = 0 := by
  obtain ⟨a, ha, m, hm⟩ := h.exists_escape_near hμ hη
  have he := pow_mul_le_norm_critIter hm.le 9
  have hh : 500 < ‖critIter (m + 9) a‖ := by norm_num at he; linarith [norm_nonneg a]
  have h1 := (norm_critIter_le_of_le (Nat.le_add_right m 9) hm.le).1
  refine ⟨m + 9, fun n hn r hr => ?_⟩
  have hx : ∃ y ∈ sphere lam r, 500 < ‖critIter n y‖ := by
    by_contra! hno
    exact hh.not_ge ((norm_critIter_le_of_le hn h1).2.trans
      (norm_critIter_le_of_sphere hno (ball_subset_ball hr ha)))
  obtain ⟨y, hy, hy'⟩ := hx
  refine ⟨y, hy, ?_⟩
  by_cases hp : y ∈ piece n lam
  · rw [screen, indicator_of_mem hp, Function.comp_apply]
    exact hg.zero _ (fun hk => hy'.not_ge (hg.size _ hk).2.le)
  · exact indicator_of_notMem hp _

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Nonperiodic parameter impressions meeting the right half-plane
-/

section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam ζ : ℂ} {U : Set ℂ} {Ψ Θ : ℂ → ℂ}

theorem bump_to_sphere {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) (hx : lam ∈ K)
    {z : ℂ} (hz : z ∈ K) {r : ℝ} (hr : 0 < r) (hd : r < dist z lam) :
    ∃ w ∈ sphere lam r, w ∈ connectedComponentIn (K ∩ closedBall lam r) lam := by
  let F := K ∩ closedBall lam r
  have hF : IsCompact F := hK.inter_right isClosed_closedBall
  have hm : lam ∈ F := ⟨hx, mem_closedBall_self hr.le⟩
  by_contra! hno
  have hsub : connectedComponentIn F lam ⊆ ball lam r := by
    intro w hw
    have h := (connectedComponentIn_subset F lam hw).2
    exact (mem_closedBall.1 h).lt_of_ne (fun e => hno w (mem_sphere.2 e) hw)
  obtain ⟨S, hs, hSF, hSc, O, ho, he⟩ := exists_clopen_of_component_subset hF hm isOpen_ball hsub
  have hEq : K ∩ (O ∩ ball lam r) = S := by
    refine Subset.antisymm ?_ (fun w hw => ⟨(hSF hw).1.1, ?_, (hSF hw).2⟩)
    · rintro w ⟨h1, h2, h3⟩; rw [he]; exact ⟨⟨h1, ball_subset_closedBall h3⟩, h2⟩
    · rw [he] at hw; exact hw.2
  have h1 : K ⊆ O ∩ ball lam r := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hc (O ∩ ball lam r) Sᶜ (ho.inter isOpen_ball)
      hSc.isClosed.isOpen_compl ?_ ?_).resolve_right fun h => h hx hs
    · intro w hw
      by_cases hw' : w ∈ S
      · exact Or.inl (show w ∈ K ∩ (O ∩ ball lam r) from hEq.symm ▸ hw').2
      · exact Or.inr hw'
    · rw [← inter_assoc, hEq, inter_compl_self]
  exact hd.not_ge (mem_ball.1 (h1 hz).2).le

theorem IsParam.cluster_sphere_piece (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    {z : ℂ} (hz : z ∈ clusterAt Ψ ζ) {r : ℝ} (hr : 0 < r) (hr' : r < dist z lam)
    (hb : closedBall lam r ⊆ rhp) (n : ℕ) :
    ∃ w ∈ sphere lam r, w ∈ frontier U ∧ w ∈ piece n lam := by
  have hc := isPreconnected_clusterAt (ζ := ζ) h.diff.continuousOn
    (h.comp.isBounded.subset h.maps.image_subset)
  have hK := h.comp.isBounded.isCompact_closure.of_isClosed_subset isClosed_clusterAt
    ((h.clusterAt_subset_frontier hζ).trans frontier_subset_closure)
  obtain ⟨w, hwr, hwm⟩ := bump_to_sphere hK hc hw hz hr hr'
  have hsub : clusterAt Ψ ζ ∩ closedBall lam r ⊆ parRoom n := fun a ha =>
    piece_subset _ _ (h.mem_piece hζ ha.1 (hb ha.2) hd _)
  exact ⟨w, hwr, h.clusterAt_subset_frontier hζ (connectedComponentIn_subset _ _ hwm).1,
    connectedComponentIn_mono _ hsub hwm⟩

private theorem summable_by_residues {s : ℕ → Bool} {b : ℕ → ℕ} (N : ℕ)
    (h : ∀ i : ℕ, Summable ({n | N ≤ n ∧ s n ≠ s (n + 1) ∧ n % 3 = i}.indicator
      fun n => ((1 : ℝ) / 2) ^ b n)) :
    Summable (fun n => if s n ≠ s (n + 1) then ((1 : ℝ) / 2) ^ b n else 0) := by
  classical
  let f := fun i : ℕ => ({n | N ≤ n ∧ s n ≠ s (n + 1) ∧ n % 3 = i}.indicator
    fun n => ((1 : ℝ) / 2) ^ b n)
  have hs : Summable (fun n => ∑ i ∈ Finset.range 3, f i n) := summable_sum (fun i _ => h i)
  refine hs.congr_atTop ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  by_cases hne : s n = s (n + 1)
  · simp [f, hne]
  have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
  simp [f, indicator_apply, hn, hne, hm, Finset.sum_ite_eq]

theorem IsParam.subsingleton_clusterAt_of_re_pos (h : IsParam U Ψ Θ)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re)
    (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) (hp : ∀ p : ℕ, 0 < p → (ζ ^ 2) ^ 2 ^ p ≠ ζ ^ 2) :
    (clusterAt Ψ ζ).Subsingleton := by
  classical
  by_contra hno
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ clusterAt Ψ ζ, z ≠ lam := by
    by_contra! h'
    exact hno (fun x hx y hy => (h' x hx).trans (h' y hy).symm)
  have hdist := dist_pos.2 hz'
  obtain ⟨g, K, V, hg⟩ := exists_screen hl
  have hfr := h.clusterAt_subset_frontier hζ hw
  have hb := (piece_subset _ _ (h.mem_piece hζ hw hl hd 0)).2.1
  obtain ⟨t, ht, A, hA, hener⟩ := hg.energy (h.areaBound hζ hw hl hd hg.compact hg.subset)
  obtain ⟨d, hd0, hc⟩ := locSet_closure hl hb hg.compact hg.subset
  have hev : ∀ᶠ y in 𝓝 lam, y ∈ rhp ∧ middle y ⊆ V :=
    Eventually.and (isOpen_rhp.mem_nhds hl) hg.middleV
  obtain ⟨s, hs, hsv⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  let a := min (min s d) (min t (dist z lam))
  have ha : 0 < a := lt_min (lt_min hs hd0) (lt_min ht hdist)
  have has : a ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have had : a ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hat : a ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have haz : a ≤ dist z lam := (min_le_right _ _).trans (min_le_right _ _)
  have hrhp : closedBall lam a ⊆ rhp := fun _ hy => (hsv (closedBall_subset_closedBall has hy)).1
  have hv : ∀ y ∈ ball lam a, middle y ⊆ V := fun _ hy =>
    (hsv (closedBall_subset_closedBall has (ball_subset_closedBall hy))).2
  have hclose : ∀ y ∈ ball lam a, ∀ n, y ∈ closure (piece n lam) → critIter n y ∈ K →
      y ∈ piece n lam := fun _ hy =>
        hc _ (closedBall_subset_closedBall had (ball_subset_closedBall hy))
  obtain ⟨N, hN⟩ := h.comp.screen_zero hfr hg (show 0 < a / 2 by positivity)
  let b := borderCount (code (ζ ^ 2))
  let E := fun n => locSet lam a n (K \ V)
  have he : ∀ n, MeasurableSet (E n) := fun n =>
    (isOpen_ball.inter (isOpen_piece n lam)).measurableSet.inter
      ((hg.compact.measurableSet.diff hg.openV.measurableSet).preimage
        (differentiable_critIter n).continuous.measurable)
  have hsph : ∀ r ∈ Ioo (a / 2) a, sphere lam r ⊆ ball lam a := fun r hr y hy =>
    (mem_sphere.1 hy).trans_lt hr.2
  apply not_summable_changes (by rw [norm_pow, mem_sphere_zero_iff_norm.1 hζ, one_pow]) hd hp
  refine summable_by_residues (max 4 N) ?_
  intro i
  let S := {n : ℕ | max 4 N ≤ n ∧ code (ζ ^ 2) n ≠ code (ζ ^ 2) (n + 1) ∧ n % 3 = i}
  have hdisj : S.PairwiseDisjoint E := by
    rintro n ⟨hn, hch, hni⟩ m ⟨hm, hch', hmi⟩ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h.screen_disjoint hζ hw hl hd hg hv (by omega) hch (by omega)
    · exact (h.screen_disjoint hζ hw hl hd hg hv (by omega) hch' (by omega)).symm
  refine summable_of_lengthArea (S := S) (U := screen lam g) (E := E) (b := b)
    (by positivity : 0 < a / 2) (by linarith : a / 2 < a) isOpen_ball hsph hA
    (fun n _ => hg.contDiff fun y hy => hclose y hy n) ?_ (fun n _ => he n) ?_
    (fun n hn => hener a hat n (le_trans (le_max_left _ _) hn.1)) hdisj
  · rintro n ⟨hn, hch, -⟩ r hr
    obtain ⟨w, hwr, hw0⟩ := hN n (by omega) r hr.1.le
    obtain ⟨y, hyr, hyf, hyp⟩ := h.cluster_sphere_piece hζ hw hd hz (by linarith [hr.1])
      (hr.2.trans_le haz) ((closedBall_subset_closedBall hr.2.le).trans hrhp) (n + 3)
    exact ⟨⟨w, hwr, hw0.le⟩, y, hyr,
      (h.screen_one hζ hw hl hd hg (by omega) hch hyp hyf (hv y (hsph _ hr hyr))).ge⟩
  · intro n _ y _ hy hnot
    have hy' : y ∈ ball lam a := by rwa [mem_ball, dist_eq_norm]
    exact hg.fderiv_zero hy' (hclose y hy' n) hnot

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The imaginary axis and the aperiodic case
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ : ℂ}

theorem norm_lt_two_of_mem_paramSet (hp : lam ∈ paramSet) : ‖lam‖ < 2 := by
  by_contra! h
  have hpc := (isOpen_immBasin lam).isConnected_iff_isPathConnected.1 (isConnected_immBasin lam)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 (zero_mem_immBasin lam) (crit lam) hp
  let S := fun n : ℕ => {z : ℂ | (lam, (cub lam)^[n] z) ∈ trap}
  have hmono : Monotone S := by
    refine monotone_nat_of_le_succ fun n z hz => ?_
    change (lam, (cub lam)^[n + 1] z) ∈ trap
    rw [Function.iterate_succ_apply']; exact cub_mem_trap hz
  have hs : range γ ⊆ ⋃ n, S n := by
    rintro _ ⟨t, rfl⟩; exact mem_iUnion.2 (mem_basin_iff.1 (immBasin_subset lam (hγ t)))
  obtain ⟨N, hN⟩ := (isCompact_range γ.continuous).elim_directed_cover S
    (fun n => isOpen_trap.preimage (continuous_const.prodMk ((continuous_cub lam).iterate n)))
    hs hmono.directed_le
  have horbit : ∀ n : ℕ, ∃ z ∈ range γ, 1 ≤ ‖(cub lam)^[n] z‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨_, γ.target_mem_range, ?_⟩
      change 1 ≤ ‖crit lam‖
      unfold crit; rw [norm_div, norm_mul, norm_neg]; norm_num; linarith
    | succ n ih =>
      obtain ⟨z, hz, hn⟩ := ih
      have hc : Continuous fun w => ‖(cub lam)^[n] w‖ := ((continuous_cub lam).iterate n).norm
      have h0 : ‖(cub lam)^[n] 0‖ ≤ 1 := by rw [Function.iterate_fixed (cub_zero lam)]; simp
      obtain ⟨w, hw, he⟩ := (isPreconnected_range γ.continuous).intermediate_value
        γ.source_mem_range hz hc.continuousOn (show (1 : ℝ) ∈ Icc _ _ from ⟨h0, hn⟩)
      change ‖(cub lam)^[n] w‖ = 1 at he
      refine ⟨_, hw, ?_⟩
      rw [Function.iterate_succ_apply', show cub lam ((cub lam)^[n] w) =
        ((cub lam)^[n] w) ^ 2 * (lam + (cub lam)^[n] w) by unfold cub; ring,
        norm_mul, norm_pow, he, one_pow, one_mul]
      have h1 := norm_sub_norm_le lam (-((cub lam)^[n] w))
      rw [norm_neg, sub_neg_eq_add, he] at h1; linarith
  obtain ⟨z, hz, hn⟩ := horbit N
  have hsmall : ‖(cub lam)^[N] z‖ < 1 / 2 := (hN hz).1
  linarith

theorem mem_paramSet_on_axis (hl : lam.re = 0) (hn : ‖lam‖ < 2) : lam ∈ paramSet := by
  let f := fun t : ℝ => -(t : ℂ) * lam
  let q := ‖lam‖ ^ 2 / 4
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := by unfold q; nlinarith [norm_nonneg lam]
  have hsq : lam ^ 2 = -((‖lam‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq]
    apply Complex.ext <;> simp [hl]
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, u ≤ t * q ∧ cub lam (f t) = f u := by
    intro t ht
    let u := t ^ 2 * (1 - t) * ‖lam‖ ^ 2
    have hu : 0 ≤ u := mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 ht.2)) (sq_nonneg _)
    have hle : u ≤ t * q := by
      have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      unfold u q; nlinarith [mul_le_mul_of_nonneg_right h1
        (mul_nonneg ht.1 (sq_nonneg ‖lam‖))]
    refine ⟨u, ⟨hu, hle.trans ((mul_le_of_le_one_right ht.1 hq'.le).trans ht.2)⟩, hle, ?_⟩
    unfold f u cub
    push_cast at hsq ⊢
    linear_combination ((t : ℂ) ^ 2 * (1 - t) * lam) * hsq
  have hf : f '' Icc 0 1 ⊆ basin lam := by
    rintro _ ⟨t, ht, rfl⟩
    have hit : ∀ n : ℕ, ∃ u ∈ Icc (0 : ℝ) 1, u ≤ q ^ n ∧ (cub lam)^[n] (f t) = f u := by
      intro n
      induction n with
      | zero => exact ⟨t, ht, by simpa using ht.2, rfl⟩
      | succ n ih =>
        obtain ⟨u, hu, hu', he⟩ := ih
        obtain ⟨v, hv, hv', hve⟩ := hstep u hu
        refine ⟨v, hv, hv'.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hu' hq), ?_⟩
        rw [Function.iterate_succ_apply', he, hve]
    refine squeeze_zero_norm (a := fun n : ℕ => q ^ n * ‖lam‖) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const ‖lam‖)
    intro n
    obtain ⟨u, hu, hu', he⟩ := hit n
    rw [he, show f u = _ from rfl, norm_mul, norm_neg, Complex.norm_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
  refine subset_immBasin (isPreconnected_Icc.image f (by unfold f; fun_prop))
    ⟨0, by simp, by simp [f]⟩ hf ?_
  exact ⟨2 / 3, by norm_num, by unfold f crit; push_cast; ring⟩

theorem IsParamComp.axis_finite (h : IsParamComp U) :
    {z ∈ frontier U | z.re = 0}.Finite := by
  refine ((finite_singleton (-2 * Complex.I)).insert (2 * Complex.I)).subset ?_
  rintro z ⟨hf, hz⟩
  have hcl : z ∈ closure (ball (0 : ℂ) 2) := closure_mono
    (fun _ hx => mem_ball_zero_iff.2 (norm_lt_two_of_mem_paramSet (h.subset hx)))
    (frontier_subset_closure hf)
  rw [closure_ball _ (by norm_num), mem_closedBall_zero_iff] at hcl
  have hn : ‖z‖ = 2 := hcl.antisymm (le_of_not_gt fun ht =>
    h.frontier_notMem hf (mem_paramSet_on_axis hz ht))
  have hs := Complex.sq_norm z
  rw [hn, Complex.normSq_apply, hz] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show z.im ^ 2 = (2 : ℝ) ^ 2 by nlinarith) with hi | hi
  · left; apply Complex.ext <;> simp [hz, hi]
  · right; apply mem_singleton_iff.2; apply Complex.ext <;> simp [hz, hi]

theorem neg_mem_paramSet (hp : lam ∈ paramSet) : -lam ∈ paramSet := by
  rcases eq_or_ne lam 0 with rfl | hn
  · simpa using hp
  rw [← rad_lt_one_iff (neg_ne_zero.2 hn), rad_neg hn]; exact (rad_lt_one_iff hn).2 hp

theorem IsParam.negate (h : IsParam U Ψ Θ) :
    IsParam ((fun z : ℂ => -z) ⁻¹' U) (fun w => -Ψ w) (fun z => Θ (-z)) := by
  have hU : IsParamComp ((fun z : ℂ => -z) ⁻¹' U) := by
    have he : (fun z : ℂ => -z) ⁻¹' U = (fun z : ℂ => -z) '' U := by ext; simp
    refine ⟨h.comp.isOpen.preimage continuous_neg, ⟨0, by simpa using h.comp.zero_mem⟩,
      he.symm ▸ h.comp.isPreconnected.image _ continuous_neg.continuousOn,
      fun z hz => ?_, fun z hz hp => ?_⟩
    · simpa using neg_mem_paramSet (h.comp.subset hz)
    · exact h.comp.maximal _ (closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_neg) hz) (neg_mem_paramSet hp)
  refine ⟨hU, h.diff.neg, fun w hw => ?_, h.diff_inv.comp differentiable_neg.differentiableOn
    (fun _ hz => hz), fun z hz => h.maps_inv hz, ?_, ?_, by simp [h.zero], ?_, ?_⟩
  · simpa using h.maps hw
  · intro z hz; rw [h.right_inv _ hz, neg_neg]
  · intro w hw; rw [neg_neg, h.left_inv _ hw]
  · intro w hw hn; rw [rad_neg (h.ne_zero hw hn), h.rad_eq w hw hn]
  · exact fun w hw hn => isCritPt_neg (h.ne_zero hw hn) (h.crit w hw hn)

theorem neg_mem_clusterAt (hw : lam ∈ clusterAt Ψ ζ) :
    -lam ∈ clusterAt (fun z => -Ψ z) ζ := by
  refine mem_iInter.2 fun n => ?_
  have h1 := image_closure_subset_closure_image continuous_neg
    (mem_image_of_mem (fun z : ℂ => -z) (mem_iInter.1 hw n))
  rwa [image_image] at h1

theorem IsParam.aperiodic (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hp : ∀ p : ℕ, 0 < p → (ζ ^ 2) ^ 2 ^ p ≠ ζ ^ 2) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) :
    (clusterAt Ψ ζ).Subsingleton := by
  by_contra hno
  have hc := isPreconnected_clusterAt (ζ := ζ) h.diff.continuousOn
    (h.comp.isBounded.subset h.maps.image_subset)
  refine hc.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hno) (h.comp.axis_finite.subset ?_)
  intro z hz
  refine ⟨h.clusterAt_subset_frontier hζ hz, ?_⟩
  rcases lt_trichotomy z.re 0 with hl | hl | hl
  · have hs := h.negate.subsingleton_clusterAt_of_re_pos hζ (neg_mem_clusterAt hz)
      (by simpa using hl) hd hp
    exact (hno (fun x hx y hy => neg_injective (hs (neg_mem_clusterAt hx)
      (neg_mem_clusterAt hy)))).elim
  · exact hl
  · exact (hno (h.subsingleton_clusterAt_of_re_pos hζ hz hl hd hp)).elim

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
