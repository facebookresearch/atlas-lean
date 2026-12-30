/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Cells
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.LengthArea
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
# Parameter pieces and their area bounds
-/

@[expose] public section

/-!
## Counting preimages over a parameter component of fixed depth
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ x y : ℂ}

private theorem encard_bound {A B : Set ℂ} {N d : ℕ} {f : ℂ → ℂ} (hm : MapsTo f A B)
    (hb : B.encard ≤ N) (hf : ∀ y ∈ B, (A ∩ f ⁻¹' {y}).encard ≤ d) : A.encard ≤ ↑(N * d) := by
  classical
  have hB := (encard_le_coe_iff.1 hb).1
  have hsub : A ⊆ ⋃ y ∈ hB.toFinset, A ∩ f ⁻¹' {y} := fun x hx =>
    mem_iUnion₂.2 ⟨f x, hB.mem_toFinset.2 (hm hx), hx, rfl⟩
  calc
    _ ≤ _ := encard_mono hsub
    _ ≤ ∑ y ∈ hB.toFinset, (A ∩ f ⁻¹' {y}).encard := hB.toFinset.set_encard_biUnion_le _
    _ ≤ ∑ _y ∈ hB.toFinset, (d : ℕ∞) :=
      Finset.sum_le_sum fun y hy => hf y (hB.mem_toFinset.1 hy)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hB.encard_eq_coe_toFinset_card, Nat.cast_mul]
      exact mul_le_mul_left hb _

theorem critIter_mem_room_iff (lam : ℂ) (j m : ℕ) :
    critIter j lam ∈ room lam m ↔ crit lam ∈ room lam (j + m) := by
  simp only [room, mem_preimage, critIter, add_comm j m, Function.iterate_add_apply]

open Classical in
private theorem IsParam.encard_pullback_aux (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4)
    (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) (N j m : ℕ) (hN : j + m = N) (y : ℂ) :
    (cell lam m (critIter j lam) ∩ (cub lam)^[m] ⁻¹' {y}).encard ≤
      ((2 ^ ((Finset.Ico j N).filter (fun i => Occ (code (ζ ^ 2)) i (N - i))).card : ℕ) : ℕ∞) := by
  induction m generalizing j with
  | zero =>
    have h1 : (cell lam 0 (critIter j lam) ∩ (cub lam)^[0] ⁻¹' {y}).encard ≤ 1 :=
      (encard_mono (show cell lam 0 (critIter j lam) ∩ (cub lam)^[0] ⁻¹' {y} ⊆ {y}
        from inter_subset_right)).trans (encard_singleton _).le
    simp only [Nat.add_zero] at hN
    subst j; simpa using h1
  | succ m ih =>
    have hj : j < N := by omega
    have hx := (critIter_mem_room_iff lam j (m + 1)).2 (h.crit_mem_room hζ hw hl hd _)
    have hi := ih (j + 1) (by omega)
    have hf : MapsTo (cub lam) (cell lam (m + 1) (critIter j lam) ∩ (cub lam)^[m + 1] ⁻¹' {y})
        (cell lam m (critIter (j + 1) lam) ∩ (cub lam)^[m] ⁻¹' {y}) := by
      rintro z ⟨hz, hy⟩
      rw [critIter_succ]
      refine ⟨cub_mem_cell hz, ?_⟩
      rwa [mem_preimage, Function.iterate_succ_apply] at hy
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hj, Finset.filter_insert]
    split
    next hocc =>
      rw [Finset.card_insert_of_notMem (by simp), pow_succ]
      refine encard_bound hf hi (fun z _ => ?_)
      refine (encard_mono (inter_subset_inter_left _ inter_subset_left)).trans ?_
      simpa using encard_fiber_cell hl hx z
    next hocc =>
      have hn : CubicParameterJordanBoundary.crit lam ∉ cell lam (m + 1) (critIter j lam) := by
        intro hc
        apply hocc
        rw [show N - j = m + 1 by omega]
        exact h.occ_of_crit_mem_cell hζ hw hl hd hc
      exact (encard_le_encard_of_injOn hf ((cub_injOn_cell hl hb hx hn).mono
        inter_subset_left)).trans hi

theorem IsParam.encard_pullback (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4)
    (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) (N j m : ℕ) (hN : j + m = N) (y : ℂ) :
    (cell lam m (critIter j lam) ∩ (cub lam)^[m] ⁻¹' {y}).encard ≤
      ((2 ^ borderCount (code (ζ ^ 2)) N : ℕ) : ℕ∞) := by
  classical
  refine (h.encard_pullback_aux hζ hw hl hb hd N j m hN y).trans ?_
  gcongr
  unfold borderCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ fun i hi =>
    Finset.mem_range.2 (Finset.mem_Ico.1 hi).2)

def parRoom (n : ℕ) : Set ℂ := {μ | 0 < μ.re ∧ ‖μ‖ < 4 ∧ crit μ ∈ room μ n}

noncomputable def piece (n : ℕ) (lam : ℂ) : Set ℂ := connectedComponentIn (parRoom n) lam

theorem isOpen_parRoom (n : ℕ) : IsOpen (parRoom n) := isOpen_rhp.inter
  ((isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_room_pairs n).preimage (continuous_id.prodMk continuous_crit)))

theorem isOpen_piece (n : ℕ) (lam : ℂ) : IsOpen (piece n lam) :=
  (isOpen_parRoom n).connectedComponentIn

theorem piece_anti (lam : ℂ) : Antitone fun n => piece n lam := fun _ _ hij =>
  connectedComponentIn_mono lam fun _ h => ⟨h.1, h.2.1, room_anti _ hij h.2.2⟩

theorem piece_subset (lam : ℂ) (n : ℕ) : piece n lam ⊆ parRoom n := connectedComponentIn_subset _ _

theorem IsParam.mem_piece (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re)
    (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) (n : ℕ) : lam ∈ piece n lam := by
  refine mem_connectedComponentIn (show lam ∈ parRoom n from
    ⟨hl, ?_, h.crit_mem_room hζ hw hl hd n⟩)
  have hsub := closure_mono (h.comp.subset.trans paramSet_subset)
    (frontier_subset_closure (h.clusterAt_subset_frontier hζ hw))
  rw [closure_ball _ (by norm_num), mem_closedBall_zero_iff] at hsub
  linarith

noncomputable def extMark (n : ℕ) (μ : ℂ) : ℂ := critU μ ^ 3 ^ n

theorem extMark_spec {μ : ℂ} (hμ : μ ∈ escParam) (n : ℕ) :
    ‖extMark n μ‖ = radInf μ ^ 3 ^ (n + 1) ∧ critIter (n + 1) μ = (chi μ (extMark n μ))⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := critU_spec hμ
  constructor
  · rw [extMark, norm_pow, h1, pow_succ' (3 : ℕ), pow_mul]
  · rw [extMark, ← (isInfCoord_chi μ).iterate (radInf_le_one μ) h2 h3 n, h4]
    exact Function.iterate_succ_apply _ _ _

theorem radInf_bound_piece {μ : ℂ} {n : ℕ} (hm : μ ∈ parRoom (n + 1)) :
    1 / 5000 < radInf μ ^ 3 ^ n := by
  have hpos := radInf_pos μ
  have hle := radInf_le_one μ
  rcases hle.eq_or_lt with he | he
  · rw [he, one_pow]; norm_num
  have hμ := radInf_lt_one_iff.1 he
  have hbound : ‖critIter (n + 1) μ‖ < outR μ := norm_lt_outR_of_mem_slit hm.1 hm.2.2
  have hU := critU_spec hμ
  have hspec := extMark_spec hμ n
  have hext : extMark n μ ∈ ball (0 : ℂ) (radInf μ) := by
    rw [mem_ball_zero_iff, extMark, norm_pow]
    have h := mem_ball_zero_iff.1 hU.2.1
    exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) (h.le.trans hle)
      (pow_pos (by decide : 0 < 3) n).ne') h
  have hne : extMark n μ ≠ 0 := pow_ne_zero _ hU.2.2.1
  have hchi := (isInfCoord_chi μ).norm_le_mul hpos hle hext
  have hcn := norm_pos_iff.2 ((isInfCoord_chi μ).ne_zero _ hext hne)
  rw [hspec.2, norm_inv, inv_lt_iff_one_lt_mul₀ hcn] at hbound
  have hh : ‖chi μ (extMark n μ)‖ ≤ 20 * (radInf μ ^ 3 ^ n) ^ 2 := by
    refine hchi.trans ?_
    rw [hspec.1, pow_succ (3 : ℕ), pow_mul, div_mul_eq_mul_div, div_le_iff₀ hpos]
    have h := pow_le_of_le_one hpos.le hle (pow_pos (by decide : 0 < 3) n).ne'
    have h' : 4 * (‖μ‖ + 1) * radInf μ ^ 3 ^ n ≤ 20 * radInf μ := by
      exact mul_le_mul (by linarith [hm.2.1]) h (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg (radInf μ ^ 3 ^ n))]
  by_contra! hno
  have hc : ‖chi μ (extMark n μ)‖ ≤ 20 * (1 / 5000 : ℝ) ^ 2 :=
    hh.trans (by gcongr)
  have hR : outR μ ≤ 1000004 := by unfold outR; linarith [hm.2.1]
  nlinarith [mul_le_mul hR hc hcn.le (by norm_num)]

theorem IsParam.encard_extMark (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    {n : ℕ} {u : ℂ} (hu : ‖u‖ < 1 / 5000) (hu0 : u ≠ 0)
    (hg : ∀ μ ∈ piece (n + 1) lam, (chi μ u)⁻¹ ∈ slit μ) :
    {μ | μ ∈ piece (n + 1) lam ∧ μ ∈ escParam ∧ extMark n μ = u}.encard ≤
      ((2 ^ borderCount (code (ζ ^ 2)) (n + 1) * 3 : ℕ) : ℕ∞) := by
  let P := piece (n + 1) lam
  have ha : lam ∈ P := h.mem_piece hζ hw hl hd _
  have hs : P ⊆ parRoom (n + 1) := piece_subset _ _
  have hv : ∀ v : ℂ, v ^ 3 ^ n = u → ∀ μ ∈ P, v ∈ ball (0 : ℂ) (radInf μ) := by
    intro v he μ hμ
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ (3 ^ n) (radInf_pos μ).le ?_
    rw [← norm_pow, he]; exact hu.trans (radInf_bound_piece (hs hμ))
  let A := {v : ℂ | v ^ 3 ^ n = u ∧ (chi lam v)⁻¹ ∈ cell lam n (critVal lam)}
  have hA : A.encard ≤ ((2 ^ borderCount (code (ζ ^ 2)) (n + 1) : ℕ) : ℕ∞) := by
    refine (encard_le_encard_of_injOn (f := fun v => (chi lam v)⁻¹) ?_ ?_).trans
      (h.encard_pullback hζ hw hl (hs ha).2.1.le hd (n + 1) 1 n (by omega) (chi lam u)⁻¹)
    · rintro v ⟨he, hm⟩
      have hv0 : v ≠ 0 := fun he' => hu0 (by rw [← he, he', zero_pow (by positivity)])
      refine ⟨hm, ?_⟩
      rw [mem_preimage, (isInfCoord_chi lam).iterate (radInf_le_one lam) (hv _ he _ ha) hv0 n,
        he]; rfl
    · exact fun v hv' w hw' h => (isInfCoord_chi lam).injOn (radInf_pos lam) (radInf_le_one lam)
        (hv _ hv'.1 _ ha) (hv _ hw'.1 _ ha) (inv_injective h)
  refine encard_bound (f := critU) ?_ hA ?_
  · rintro μ ⟨hμ, hesc, he⟩
    let v := critU μ
    have he' : v ^ 3 ^ n = u := he
    have hv0 : v ≠ 0 := (critU_spec hesc).2.2.1
    have h1 : ∀ a ∈ P, ContinuousAt (fun a => (chi a v)⁻¹) a := fun a h =>
      (differentiableAt_chi_param (mem_ball_zero_iff.1 (hv v he' a h))).continuousAt.inv₀
        ((isInfCoord_chi a).ne_zero _ (hv v he' a h) hv0)
    have h2 : ∀ a ∈ P, (chi a v)⁻¹ ∈ room a n := by
      intro a h
      rw [room, mem_preimage,
        (isInfCoord_chi a).iterate (radInf_le_one a) (hv v he' a h) hv0 n, he']
      exact hg _ h
    have h3 : ∀ a ∈ P, critVal a ∈ room a n := fun a h => cub_mem_room (hs h).2.2
    refine ⟨he', (cell_iff_on (P := P) isPreconnected_connectedComponentIn n
      (fun a h => (hs h).1) (fun a h => (hs h).2.1)
      (fun a h => room_anti a (Nat.le_succ n) (hs h).2.2)
      (fun _ _ => differentiable_critVal.continuous.continuousAt) h1 h3 h2 hμ ha).1 ?_⟩
    rw [show (chi μ v)⁻¹ = critVal μ from (critU_spec hesc).2.2.2]
    exact cell_self (h3 _ hμ)
  · intro v hv'
    have hmem : v ∈ ball (0 : ℂ) 1 := ball_subset_ball (radInf_le_one lam) (hv _ hv'.1 _ ha)
    refine le_trans (encard_mono ?_) (show {μ | μ ∈ escParam ∧ critU μ = v}.encard ≤ (↑3 : ℕ∞)
      from by simpa using encard_critU_le hmem)
    exact fun _ hx => ⟨hx.1.2.1, hx.2⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## A uniform region of the external chart
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ u : ℂ} {n : ℕ}

def window : Set ℂ := {u : ℂ | ‖u‖ < 1 / 5000 ∧ u.re < -(1 / 20000)}

theorem isOpen_window : IsOpen window := (isOpen_lt continuous_norm continuous_const).inter
  (isOpen_lt Complex.continuous_re continuous_const)

theorem window_nonempty : window.Nonempty := by
  refine ⟨((-1 / 10000 : ℝ) : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  · rw [Complex.ofReal_re]; norm_num

theorem ne_zero_of_window (hu : u ∈ window) : u ≠ 0 := by
  rintro rfl; have := hu.2; norm_num at this

theorem half_lt_radInf (hn : 3 ≤ n) (h : lam ∈ parRoom (n + 1)) : 1 / 2 < radInf lam := by
  by_contra! he
  have h1 := radInf_bound_piece h
  have h2 : (1 / 2 : ℝ) ^ 3 ^ n ≤ (1 / 2) ^ (3 ^ 3 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by gcongr)
  have h3 := pow_le_pow_left₀ (radInf_pos lam).le he (3 ^ n)
  norm_num at h2
  linarith

theorem window_subset_chi (hr : 1 / 2 < radInf lam) (hu : u ∈ window) :
    u ∈ ball (0 : ℂ) (radInf lam) := mem_ball_zero_iff.2 (hu.1.trans (by linarith))

theorem window_mem_gate (hb : ‖lam‖ ≤ 4) (hr : 1 / 2 < radInf lam) (hu : u ∈ window) :
    (chi lam u)⁻¹ ∈ gate lam := by
  have hX := isInfCoord_chi lam
  have hr0 := radInf_pos lam
  have hr1 := radInf_le_one lam
  have hu' := window_subset_chi hr hu
  have hu0 := ne_zero_of_window hu
  let g := dslope (chi lam) 0
  have hgd : DifferentiableOn ℂ g (ball 0 (radInf lam)) :=
    ((hX.diff.analyticOnNhd isOpen_ball).dslope 0).differentiableOn
  have hg0 : g 0 = 1 := (dslope_same _ _).trans hX.deriv_zero
  have hg : ∀ z : ℂ, z ≠ 0 → g z = chi lam z / z := fun z hz => by
    rw [show g z = _ from dslope_of_ne _ hz, slope_def_field, hX.zero, sub_zero, sub_zero]
  have hbound : MapsTo g (ball 0 (radInf lam)) (closedBall (g 0) 41) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, hg0]
    rcases eq_or_ne z 0 with rfl | h0
    · simp [hg0]
    refine (norm_sub_le _ _).trans ?_
    rw [hg _ h0, norm_div, norm_one]
    have hh : ‖chi lam z‖ / ‖z‖ ≤ 40 := by
      rw [div_le_iff₀ (norm_pos_iff.2 h0)]
      exact (hX.norm_le_mul hr0 hr1 hz).trans
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr0).2 (by linarith)) (norm_nonneg _))
    linarith
  have hi := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hbound hu'
  rw [hg0, dist_eq_norm, dist_zero_right] at hi
  have hg' : (g u - 1) * u = chi lam u - u := by
    rw [hg _ hu0, sub_mul, div_mul_cancel₀ _ hu0, one_mul]
  have hclose : ‖chi lam u - u‖ ≤ 82 * (1 / 5000 : ℝ) ^ 2 := by
    rw [← hg', norm_mul, sq, ← mul_assoc]
    refine mul_le_mul (hi.trans (mul_le_mul ((div_le_iff₀ hr0).2 (by linarith)) hu.1.le
      (norm_nonneg _) (by norm_num))) hu.1.le (norm_nonneg _) (by norm_num)
  have hre := Complex.re_le_norm (chi lam u - u)
  rw [Complex.sub_re] at hre
  have hneg : (chi lam u).re < -(1 / 25000) := by linarith [hu.2]
  have hnp := Complex.normSq_pos.2 (hX.ne_zero _ hu' hu0)
  constructor
  · change (chi lam u)⁻¹.re < 0
    rw [Complex.inv_re]; exact div_neg_of_neg_of_pos (by linarith) hnp
  · rw [mem_ball_zero_iff, norm_inv]
    have hp : 1 / 25000 ≤ ‖chi lam u‖ := by
      have h := Complex.re_le_norm (-chi lam u)
      rw [Complex.neg_re, norm_neg] at h; linarith
    refine (inv_anti₀ (by norm_num) hp).trans_lt ?_
    unfold outR; norm_num; linarith [norm_nonneg lam]

theorem IsParam.encard_window (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    (hn : 3 ≤ n) (hu : u ∈ window) :
    {μ | μ ∈ piece (n + 1) lam ∧ μ ∈ escParam ∧ extMark n μ = u}.encard ≤
      ((2 ^ borderCount (code (ζ ^ 2)) (n + 1) * 3 : ℕ) : ℕ∞) := by
  refine h.encard_extMark hζ hw hl hd hu.1 (ne_zero_of_window hu) (fun μ hμ => ?_)
  have hm := piece_subset _ _ hμ
  exact gate_subset_slit _ (window_mem_gate hm.2.1.le (half_lt_radInf hn hm) hu)

theorem chi_local_surj (hu : u ∈ ball (0 : ℂ) (radInf lam)) {S : Set (ℂ × ℂ)}
    (hS : S ∈ 𝓝 (lam, u)) : ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, chi lam u),
      ∃ v, (q.1, v) ∈ S ∧ chi q.1 v = q.2 := by
  let p := ((lam, chi lam u), u)
  have h1 : HasStrictFDerivAt (fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.2))
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).prod
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ)) p :=
    (hasStrictFDerivAt_fst.fst).prodMk hasStrictFDerivAt_snd
  have h2 := (hasStrictFDerivAt_uncurry_chi (q := (lam, u)) (mem_ball_zero_iff.1 hu)).comp p h1
  have h3 := h2.sub (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := p)).snd
  let F := fun q : (ℂ × ℂ) × ℂ => chi q.1.1 q.2 - q.1.2
  let D := fderiv ℂ F p
  have hF : HasStrictFDerivAt F D p := by
    have he := h3.hasFDerivAt.fderiv
    unfold D F; exact he.symm ▸ h3
  have hb : D (0, 1) = deriv (chi lam) u := by
    have h4 : HasDerivAt (fun x : ℂ => ((lam, chi lam u), x)) (0, 1) u :=
      (hasDerivAt_const u _).prodMk (hasDerivAt_id' u)
    have h5 := hF.hasFDerivAt.comp_hasDerivAt u h4
    exact h5.unique (((isInfCoord_chi lam).hasDerivAt hu).sub_const (chi lam u))
  have hb0 := ((isInfCoord_chi lam).deriv_ne_zero (radInf_pos lam) (radInf_le_one lam) hu).1
  have hinv : (D ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb0), ?_⟩
    ext; simp [hb]
  let w := hF.implicitFunctionOfProdDomain hinv
  have hw : Tendsto w (𝓝 (lam, chi lam u)) (𝓝 u) := hF.tendsto_implicitFunctionOfProdDomain hinv
  have hws := ((continuous_fst.tendsto (lam, chi lam u)).prodMk_nhds hw).eventually hS
  filter_upwards [hws, hF.eventually_apply_implicitFunctionOfProdDomain hinv] with q hq he
  have he' : chi q.1 (w q) - q.2 = chi lam u - chi lam u := he
  rw [sub_self] at he'
  exact ⟨w q, hq, sub_eq_zero.1 he'⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## A local area bound on escaping critical orbits
-/

section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ u : ℂ} {n : ℕ}

theorem differentiableAt_extMark (n : ℕ) (hμ : lam ∈ escParam) :
    DifferentiableAt ℂ (extMark n) lam := (differentiableAt_critU hμ).pow _

theorem extMark_mem_ball (n : ℕ) (hμ : lam ∈ escParam) :
    extMark n lam ∈ ball (0 : ℂ) (radInf lam) :=
  pow_pow_mem_ball three_ne_zero (radInf_le_one lam) (critU_spec hμ).2.1 n

private theorem extMark_eq_of_chi {w : ℂ} (hw : w ∈ ball (0 : ℂ) (radInf lam)) (hw0 : w ≠ 0)
    (he : chi lam w = (critIter (n + 1) lam)⁻¹) : lam ∈ escParam ∧ extMark n lam = w := by
  have hs := (isInfCoord_chi lam).mem_escSet (radInf_pos lam) (radInf_le_one lam) hw hw0
  rw [he, inv_inv] at hs
  obtain ⟨k, hk⟩ := hs
  have hμ : lam ∈ escParam := by
    refine ⟨k + (n + 1), ?_⟩
    rw [Function.iterate_add_apply]; exact hk
  refine ⟨hμ, (isInfCoord_chi lam).injOn (radInf_pos lam) (radInf_le_one lam)
    (extMark_mem_ball n hμ) hw ?_⟩
  rw [he, (extMark_spec hμ n).2, inv_inv]

noncomputable def extImage (q : ℂ × ℂ) : ℂ := (chi q.1 q.2)⁻¹

theorem extImage_strict (hu : u ∈ ball (0 : ℂ) (radInf lam)) (hu0 : u ≠ 0) :
    HasStrictFDerivAt extImage (fderiv ℂ extImage (lam, u)) (lam, u) := by
  have hd := hasStrictFDerivAt_uncurry_chi (q := (lam, u)) (mem_ball_zero_iff.1 hu)
  have hi := (hasStrictDerivAt_inv ((isInfCoord_chi lam).ne_zero _ hu hu0)).hasStrictFDerivAt
  have hh := hi.comp (lam, u) hd
  have he := hh.hasFDerivAt.fderiv
  exact he.symm ▸ hh

theorem extMark_chart (hu : u ∈ window) (hr : 1 / 2 < radInf lam) :
    ∃ K : ℝ≥0, ∃ s > 0, ∃ r > 0, ∀ μ ∈ ball lam s, ∀ m : ℕ,
      critIter (m + 1) μ ∈ ball (extImage (lam, u)) r →
      μ ∈ escParam ∧ extMark m μ ∈ window ∧
        ‖deriv (critIter (m + 1)) μ‖ ≤ K * max 1 ‖deriv (extMark m) μ‖ := by
  have hub := window_subset_chi hr hu
  have hu0 := ne_zero_of_window hu
  have hchi := (isInfCoord_chi lam).ne_zero _ hub hu0
  have hw : extImage (lam, u) ≠ 0 := inv_ne_zero hchi
  obtain ⟨K, S, hS, hL⟩ := (extImage_strict hub hu0).exists_lipschitzOnWith
  let P := (interior S ∩ chiDom) ∩ Prod.snd ⁻¹' window
  have hP : P ∈ 𝓝 (lam, u) := inter_mem (inter_mem (interior_mem_nhds.2 hS)
    (isOpen_chiDom.mem_nhds (mem_ball_zero_iff.1 hub)))
    ((isOpen_window.preimage continuous_snd).mem_nhds hu)
  have hi : Tendsto (fun q : ℂ × ℂ => (q.1, q.2⁻¹)) (𝓝 (lam, extImage (lam, u)))
      (𝓝 (lam, chi lam u)) := by
    have hh := (continuous_fst.tendsto (lam, extImage (lam, u))).prodMk_nhds
      ((continuous_snd.tendsto (lam, extImage (lam, u))).inv₀ hw)
    simpa only [extImage, inv_inv] using hh
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hi.eventually (chi_local_surj hub hP))
  obtain ⟨s, hs, ha⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨K, s, hs, r, hr', fun μ hμ m hm => ?_⟩
  obtain ⟨v, ⟨⟨hvS, hvD⟩, hvW⟩, he⟩ := hAB
    (show (μ, critIter (m + 1) μ) ∈ A ×ˢ B from ⟨ha hμ, hb hm⟩)
  have hvW' : v ∈ window := hvW
  have hv : v ∈ ball (0 : ℂ) (radInf μ) := mem_ball_zero_iff.2 hvD
  obtain ⟨hesc, rfl⟩ := extMark_eq_of_chi (n := m) hv (ne_zero_of_window hvW') he
  have hd := (extImage_strict hv (ne_zero_of_window hvW')).hasFDerivAt
  have hK := hd.le_of_lipschitzOn (mem_interior_iff_mem_nhds.1 hvS) hL
  have hpair : HasDerivAt (fun a => (a, extMark m a)) (1, deriv (extMark m) μ) μ :=
    HasDerivAt.prodMk (hasDerivAt_id' μ) (differentiableAt_extMark m hesc).hasDerivAt
  have hf := hd.comp_hasDerivAt μ hpair
  have he' : critIter (m + 1) =ᶠ[𝓝 μ] extImage ∘ fun a => (a, extMark m a) := by
    filter_upwards [isOpen_escParam.mem_nhds hesc] with a h using (extMark_spec h m).2
  refine ⟨hesc, hvW', ?_⟩
  rw [he'.deriv_eq, hf.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Prod.norm_def, norm_one]
  exact mul_le_mul_of_nonneg_right hK (le_max_of_le_left zero_le_one)

noncomputable def locSet (lam : ℂ) (s : ℝ) (n : ℕ) (A : Set ℂ) : Set ℂ :=
  ball lam s ∩ piece n lam ∩ critIter n ⁻¹' A

theorem isOpen_locSet (lam : ℂ) (s : ℝ) (n : ℕ) {A : Set ℂ} (hA : IsOpen A) :
    IsOpen (locSet lam s n A) :=
  (isOpen_ball.inter (isOpen_piece _ _)).inter (hA.preimage (differentiable_critIter n).continuous)

def AreaBound (lam : ℂ) (b : ℕ → ℕ) (A : Set ℂ) : Prop :=
  ∃ s > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n ≥ 4,
    ∫⁻ μ in locSet lam s n A, ‖deriv (critIter n) μ‖ₑ ^ 2 ≤ C * 2 ^ b n

theorem AreaBound.mono {b : ℕ → ℕ} {A B : Set ℂ} (h : AreaBound lam b B) (hs : A ⊆ B) :
    AreaBound lam b A := by
  obtain ⟨s, hs', C, hC, h⟩ := h
  exact ⟨s, hs', C, hC, fun n hn => (lintegral_mono_set
    (inter_subset_inter_right _ (preimage_mono hs))).trans (h n hn)⟩

theorem IsParam.exists_areaBound (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1) :
    ∃ y ∈ slit lam, ∃ r > 0, AreaBound lam (borderCount (code (ζ ^ 2))) (ball y r) := by
  obtain ⟨u, hu⟩ := window_nonempty
  have hm := piece_subset _ _ (h.mem_piece hζ hw hl hd 4)
  have hr := half_lt_radInf (n := 3) le_rfl hm
  have hgate := window_mem_gate hm.2.1.le hr hu
  obtain ⟨K, s, hs, r, hr', hchart⟩ := extMark_chart hu hr
  let y := extImage (lam, u)
  let b := borderCount (code (ζ ^ 2))
  let C : ℝ≥0∞ := (K : ℝ≥0∞) ^ 2 * (volume (ball lam s) + 3 * volume window)
  have hv : volume window ≠ ⊤ := ne_top_of_le_ne_top
    (measure_ball_lt_top (x := (0 : ℂ)) (r := 1 / 5000)).ne
    (measure_mono fun _ hz => mem_ball_zero_iff.2 hz.1)
  refine ⟨y, gate_subset_slit lam hgate, r, hr', s, hs, C, ?_, ?_⟩
  · unfold C
    finiteness
  rintro (_ | m) hn
  · omega
  let E := locSet lam s (m + 1) (ball y r)
  have hE : MeasurableSet E := (isOpen_locSet _ _ _ isOpen_ball).measurableSet
  have he : E ⊆ escParam := fun μ hμ => (hchart μ hμ.1.1 m hμ.2).1
  have hmw : MapsTo (extMark m) E window := fun μ hμ => (hchart μ hμ.1.1 m hμ.2).2.1
  have harea : ∫⁻ μ in E, ‖deriv (extMark m) μ‖ₑ ^ 2 ≤
      ((2 ^ b (m + 1) * 3 : ℕ) : ℝ≥0∞) * volume window := by
    refine lintegral_sq_enorm_deriv_le isOpen_escParam
      (fun μ hμ => (differentiableAt_extMark m hμ).differentiableWithinAt) hE he
      isOpen_window.measurableSet hmw (fun v hv => ?_)
    refine le_trans (encard_mono ?_) (h.encard_window hζ hw hl hd (by omega : 3 ≤ m) hv)
    exact fun _ hμ => ⟨hμ.1.1.2, he hμ.1, hμ.2⟩
  have hpt : ∀ μ ∈ E, ‖deriv (critIter (m + 1)) μ‖ₑ ^ 2 ≤
      (K : ℝ≥0∞) ^ 2 * (1 + ‖deriv (extMark m) μ‖ₑ ^ 2) := by
    intro μ hμ
    have h1 := (hchart μ hμ.1.1 m hμ.2).2.2
    have h2 : (max 1 ‖deriv (extMark m) μ‖) ^ 2 ≤ 1 + ‖deriv (extMark m) μ‖ ^ 2 := by
      rcases max_choice 1 ‖deriv (extMark m) μ‖ with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg ‖deriv (extMark m) μ‖]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h3
    have h4 := ENNReal.ofReal_le_ofReal (h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal] at h4
    exact h4
  have hvol : volume E ≤ volume (ball lam s) := measure_mono fun _ hz => hz.1.1
  refine (setLIntegral_mono' hE hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left measurable_const,
    setLIntegral_const, one_mul]
  change _ ≤ C * 2 ^ b (m + 1)
  unfold C
  rw [mul_assoc, add_mul]
  gcongr
  · exact hvol.trans (le_mul_of_one_le_right' (by exact one_le_pow₀ (by norm_num)))
  · refine harea.trans ?_
    push_cast
    exact le_of_eq (by ring)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Area control over compact subsets of the dynamical domain
-/

section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {U : Set ℂ} {Ψ Θ : ℂ → ℂ} {lam ζ y : ℂ} {b : ℕ → ℕ} {A B : Set ℂ}

theorem AreaBound.union (hA : AreaBound lam b A) (hB : AreaBound lam b B) :
    AreaBound lam b (A ∪ B) := by
  obtain ⟨s, hs, C, hC, ha⟩ := hA
  obtain ⟨t, ht, D, hD, hb⟩ := hB
  refine ⟨min s t, lt_min hs ht, C + D, ENNReal.add_ne_top.2 ⟨hC, hD⟩, fun n hn => ?_⟩
  have hsub : locSet lam (min s t) n (A ∪ B) ⊆ locSet lam s n A ∪ locSet lam t n B := by
    rintro z ⟨⟨hz, hz'⟩, h | h⟩
    · exact Or.inl ⟨⟨ball_subset_ball (min_le_left _ _) hz, hz'⟩, h⟩
    · exact Or.inr ⟨⟨ball_subset_ball (min_le_right _ _) hz, hz'⟩, h⟩
  rw [add_mul]
  exact (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add (ha n hn) (hb n hn)))

theorem areaBound_of_compact (hc : IsCompact A)
    (h : ∀ y ∈ A, ∃ r > 0, AreaBound lam b (ball y r)) : AreaBound lam b A := by
  classical
  choose! r hr hB using h
  obtain ⟨t, ht, hsub⟩ := hc.elim_nhds_subcover (fun y => ball y (r y))
    (fun y hy => ball_mem_nhds _ (hr _ hy))
  refine AreaBound.mono ?_ hsub
  clear hsub
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    refine ⟨1, one_pos, 0, by simp, fun n _ => ?_⟩
    simp [locSet]
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hB a (ht a (Finset.mem_insert_self _ _))).union
      (ih fun y hy => ht y (Finset.mem_insert_of_mem hy))

private theorem zone_eq_loc (lam y : ℂ) (s r : ℝ) (n : ℕ) :
    zone (piece n lam) (fun μ => critIter n μ - y) lam s r = locSet lam s n (ball y r) := by
  ext; simp [zone, locSet, mem_ball, dist_eq_norm]

private theorem zone_integral (lam y : ℂ) (s r : ℝ) (n : ℕ) :
    ENNReal.ofReal (∫ μ in locSet lam s n (ball y r), ‖deriv (critIter n) μ‖ ^ 2) =
      ∫⁻ μ in locSet lam s n (ball y r), ‖deriv (critIter n) μ‖ₑ ^ 2 := by
  have hd : Differentiable ℂ (fun μ => critIter n μ - y) :=
    (differentiable_critIter n).sub_const _
  have hi := integrable_zone hd (piece n lam) lam s r
  simp only [zone_eq_loc, deriv_sub_const] at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun μ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem compact_slit_near (hl : 0 < lam.re) (hb : ‖lam‖ < 4) (hK : IsCompact A)
    (hs : A ⊆ slit lam) : ∀ᶠ μ in 𝓝 lam, 0 < μ.re ∧ ‖μ‖ < 4 ∧ A ⊆ slit μ := by
  have h1 : ∀ᶠ μ in 𝓝 lam, ∀ z ∈ A, z ∈ slit μ :=
    hK.eventually_forall_of_forall_eventually fun z hz =>
      isOpen_slit_pairs.mem_nhds (x := (lam, z)) (hs hz)
  filter_upwards [isOpen_rhp.mem_nhds hl, continuous_norm.continuousAt.eventually (gt_mem_nhds hb),
    h1] with μ hμ hμ' hμ'' using ⟨hμ, hμ', fun _ hw => hμ'' _ hw⟩

theorem locSet_closure (hl : 0 < lam.re) (hb : ‖lam‖ < 4) (hK : IsCompact A)
    (hs : A ⊆ slit lam) :
    ∃ d > 0, ∀ μ ∈ closedBall lam d, ∀ n, μ ∈ closure (piece n lam) →
      critIter n μ ∈ A → μ ∈ piece n lam := by
  obtain ⟨d, hd, hv⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (compact_slit_near hl hb hK hs)
  refine ⟨d, hd, fun μ hμ n hn hw => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hv hμ
  exact component_closure_inter (isOpen_parRoom n) ⟨hn, h1, h2, h3 hw⟩

theorem AreaBound.grow (hl : 0 < lam.re) (hb : ‖lam‖ < 4) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall y (3 * r / 2) ⊆ slit lam) (hA : AreaBound lam b (ball y r)) :
    AreaBound lam b (ball y (5 * r / 4)) := by
  obtain ⟨d, hd, hv⟩ := locSet_closure hl hb (isCompact_closedBall _ _) hsub
  obtain ⟨t, ht, C, hC, harea⟩ := hA
  let s := min d t
  have hs : 0 < s := lt_min hd ht
  let a := (s ^ 2 / 2) ^ 3 * r ^ 4
  let g := a + (s ^ 2) ^ 3 * (12 * (3 * r / 2) ^ 4)
  let E := volume.real (ball lam s) * (24 * s ^ 4 * ((3 * r / 2) ^ 2) ^ 3)
  have ha : 0 < a := by unfold a; positivity
  have hg : 0 < g := by unfold g; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨s / 2, by positivity, ENNReal.ofReal ((g * C.toReal + E) / a),
    ENNReal.ofReal_ne_top, fun n hn => ?_⟩
  have hsmall : (∫ μ in locSet lam s n (ball y r), ‖deriv (critIter n) μ‖ ^ 2) ≤
      C.toReal * 2 ^ b n := by
    have hmon : locSet lam s n (ball y r) ⊆ locSet lam t n (ball y r) :=
      fun _ h => ⟨⟨ball_subset_ball (min_le_right _ _) h.1.1, h.1.2⟩, h.2⟩
    have h' := (lintegral_mono_set hmon).trans (harea n hn)
    rw [← zone_integral, ENNReal.ofReal_le_iff_le_toReal (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h'
    exact h'
  have hf : Differentiable ℂ (fun μ => critIter n μ - y) := (differentiable_critIter n).sub_const _
  have he := area_comparison (isOpen_piece n lam) hf hs hr (x := lam) (fun μ hμ hc hm =>
    hv μ (closedBall_subset_closedBall (min_le_left _ _) hμ) n hc (by
      rwa [mem_closedBall, dist_eq_norm]))
  simp only [zone_eq_loc, deriv_sub_const] at he
  have hne : a * (∫ μ in locSet lam (s / 2) n (ball y (5 * r / 4)), ‖deriv (critIter n) μ‖ ^ 2) ≤
      (g * C.toReal + E) * 2 ^ b n := by
    refine he.trans ?_
    rw [add_mul (g * C.toReal) E, mul_assoc g]
    exact add_le_add (mul_le_mul_of_nonneg_left hsmall hg.le)
      (le_mul_of_one_le_right hE (one_le_pow₀ (by norm_num)))
  rw [← zone_integral, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  exact hne

private theorem grow_to_radius (hl : 0 < lam.re) (hb : ‖lam‖ < 4) {r t : ℝ} (hr : 0 < r)
    (hsub : closedBall y (3 * t / 2) ⊆ slit lam) (hA : AreaBound lam b (ball y r)) :
    AreaBound lam b (ball y t) := by
  classical
  let R := fun n : ℕ => (5 / 4 : ℝ) ^ n * r
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / r) (by norm_num : (1 : ℝ) < 5 / 4)
  have hex : ∃ n, t < R n := ⟨n, (div_lt_iff₀ hr).1 hn⟩
  have aux : ∀ j ≤ Nat.find hex, AreaBound lam b (ball y (R j)) := by
    intro j
    induction j with
    | zero => intro _; simpa [R] using hA
    | succ j ih =>
      intro hj
      have hj' := not_lt.1 (Nat.find_min hex (show j < Nat.find hex from hj))
      have he : R (j + 1) = 5 * R j / 4 := by unfold R; rw [pow_succ]; ring
      rw [he]
      exact (ih (by omega)).grow hl hb (by unfold R; positivity)
        ((closedBall_subset_closedBall (by linarith : 3 * R j / 2 ≤ 3 * t / 2)).trans hsub)
  exact (aux _ le_rfl).mono (ball_subset_ball (Nat.find_spec hex).le)

theorem areaBound_propagate (hl : 0 < lam.re) (hb : ‖lam‖ < 4)
    (h : ∃ z ∈ slit lam, ∃ r > 0, AreaBound lam b (ball z r))
    (hA : IsCompact A) (hs : A ⊆ slit lam) : AreaBound lam b A := by
  let V := {w : ℂ | ∃ r > 0, AreaBound lam b (ball w r)}
  have ho : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨r, hr, ha⟩
    filter_upwards [ball_mem_nhds w hr] with z hz
    obtain ⟨t, ht, ht'⟩ := exists_ball_subset_ball hz
    exact ⟨t, ht, ha.mono ht'⟩
  have hcl : closure V ∩ slit lam ⊆ V := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_slit lam).mem_nhds hz')
    obtain ⟨w, ⟨r, hr, ha⟩, hw⟩ := Metric.mem_closure_iff.1 hz (d / 4) (by positivity)
    have hsub : closedBall w (3 * (d / 2) / 2) ⊆ slit lam :=
      (closedBall_subset_closedBall' (by rw [dist_comm]; linarith :
        3 * (d / 2) / 2 + dist w z ≤ d)).trans hd'
    have hg := grow_to_radius hl hb hr hsub ha
    exact ⟨d / 4, by positivity, hg.mono (ball_subset_ball' (by linarith))⟩
  obtain ⟨z, hz, hr⟩ := h
  have hsub := (isConnected_slit hl).isPreconnected.subset_of_closure_inter_subset ho
    ⟨z, hz, hr⟩ hcl
  exact areaBound_of_compact hA (fun _ hx => hsub (hs hx))

theorem IsParam.areaBound (h : IsParam U Ψ Θ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hw : lam ∈ clusterAt Ψ ζ) (hl : 0 < lam.re) (hd : ∀ k : ℕ, (ζ ^ 2) ^ 2 ^ k ≠ 1)
    (hA : IsCompact A) (hs : A ⊆ slit lam) : AreaBound lam (borderCount (code (ζ ^ 2))) A := by
  have hb := (piece_subset _ _ (h.mem_piece hζ hw hl hd 0)).2.1
  exact areaBound_propagate hl hb (h.exists_areaBound hζ hw hl hd) hA hs

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
