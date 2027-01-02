/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.HalfPlane
public import MathlibExt.Geometry.Equichordal.Recovery
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Continuation of chord heights across the real interval

An inverse of `w ↦ w - (W w)⁻¹` through an upper-half-plane point supplies a local sheet.
The upper side is determined by uniqueness. At zero we also use the left inverse on the
actual continuous curves, including the part below the real line. The resulting identity
of opposite chords propagates along the interval by compactness of the boundary values.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

namespace MathlibExt.Geometry.Equichordal

noncomputable section

local notation "U" => upperHalfPlaneSet

private structure Shift (W G : ℂ → ℂ) (C : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ W U
  low : ∀ z ∈ U, (W z).im < 0
  short : ∃ z ∈ U, ((W z)⁻¹).im < z.im
  upper : ∀ z ∈ U, z + (G z)⁻¹ ∈ U ∧ W (z + (G z)⁻¹) = G z
  symm : ∀ z ∈ U, (G (-conj z)).im = (G z).im
  bound : ∀ z ∈ U, ‖G z‖ ≤ C

private structure Sheet (W G : ℂ → ℂ) (x : ℂ) (g : ℂ → ℂ) : Prop where
  hol : AnalyticAt ℂ g x
  upper : ∀ᶠ z in 𝓝 x, z ∈ U → G z = g z
  rel : ∀ᶠ z in 𝓝 x, W (z + (g z)⁻¹) = g z

private structure Reference (A : ℝ) (H : ℂ → ℂ) : Prop where
  hol : ∀ x : ℝ, x ^ 2 < 1 → AnalyticAt ℂ H x
  value : ∀ x : ℝ, x ^ 2 < 1 → (H x).im = -(A / √(1 - x ^ 2))
  axis : ∀ p : ℝ, H (I * p) = -(I * ↑(A / √(1 + p ^ 2)))

variable {W G H : ℂ → ℂ} {A C : ℝ} {x : ℝ}

private lemma branch (h : Shift W G C) {w : ℂ} (hw : w ∈ U) (he : w - (W w)⁻¹ = ↑x) :
    ∃ g, Sheet W G x g ∧ ∀ᶠ v in 𝓝 w, g (v - (W v)⁻¹) = W v := by
  let f (v : ℂ) := v - (W v)⁻¹
  have hn (v) (hv : v ∈ U) : W v ≠ 0 := fun e => (h.low v hv).ne (congrArg im e)
  have hd : DifferentiableOn ℂ (fun v => (W v)⁻¹) U :=
    fun v hv => ((h.hol v hv).inv (hn v hv)).differentiableAt.differentiableWithinAt
  have hm : MapsTo (fun v => (W v)⁻¹) U U := by
    intro v hv
    change 0 < ((W v)⁻¹).im
    rw [inv_im]
    exact div_pos (neg_pos.mpr (h.low v hv)) (normSq_pos.mpr (hn v hv))
  have reg : deriv f w ≠ 0 := shift_regular hd hm (by simp : 0 ≤ (x : ℂ).im) hw he
    (by simpa only [ofReal_im, zero_add] using h.short)
  have hf : AnalyticAt ℂ f w := analyticAt_id.sub ((h.hol w hw).inv (hn w hw))
  let u := hf.hasStrictDerivAt.localInverse _ _ _ reg
  have left : ∀ᶠ v in 𝓝 w, u (f v) = v := hf.hasStrictDerivAt.eventually_left_inverse reg
  have right : ∀ᶠ z in 𝓝 (f w), f (u z) = z := hf.hasStrictDerivAt.eventually_right_inverse reg
  have ha : AnalyticAt ℂ u (f w) := hf.analyticAt_localInverse reg
  have eq : u (f w) = w := left.self_of_nhds
  have hu : ∀ᶠ z in 𝓝 (f w), u z ∈ U := ha.continuousAt.eventually
    (isOpen_upperHalfPlaneSet.mem_nhds (eq.symm ▸ hw))
  change f w = ↑x at he
  rw [← he]
  refine ⟨W ∘ u, ⟨(h.hol _ hu.self_of_nhds).comp ha, ?_, ?_⟩, ?_⟩
  · filter_upwards [hu, right] with z hz hright
    intro hz'
    obtain ⟨hi, hi'⟩ := h.upper z hz'
    have e := shift_unique hd hm hz' hi hz (by rw [hi', add_sub_cancel_right]) hright
    exact (hi'.symm.trans (congrArg W e))
  · filter_upwards [right] with z hz
    change W (z + (W (u z))⁻¹) = W (u z)
    exact congrArg W (eq_sub_iff_add_eq.mp hz.symm)
  · filter_upwards [left] with v hv
    exact congrArg W hv

private def Good (W G H : ℂ → ℂ) (x : ℝ) : Prop :=
  x ^ 2 < 1 ∧ ∃ g k, Sheet W G x g ∧ Sheet W G (-↑x) k ∧
    ∀ᶠ z in 𝓝 (x : ℂ), g z + k (-z) = H z

private lemma Sheet.open_near {z : ℂ} {g : ℂ → ℂ} (hg : Sheet W G z g) :
    ∀ᶠ y in 𝓝 z, Sheet W G y g := by
  filter_upwards [hg.hol.eventually_analyticAt, hg.upper.eventually_nhds,
    hg.rel.eventually_nhds] with y a b c using ⟨a, b, c⟩

private lemma good_open : IsOpen {x | Good W G H x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, g, k, hg, hk, he⟩
  have ht := continuous_ofReal.tendsto x
  filter_upwards [((continuous_id.pow 2).tendsto x).eventually (gt_mem_nhds hx),
    ht.eventually hg.open_near, ht.neg.eventually hk.open_near,
    ht.eventually he.eventually_nhds] with y hy a b c using ⟨hy, g, k, a, b, c⟩

private lemma Sheet.vertical {g : ℂ → ℂ} (hg : Sheet W G x g) :
    Tendsto (fun p : ℝ => G (x + I * p)) (𝓝[>] 0) (𝓝 (g x)) := by
  have ht : Tendsto (fun p : ℝ => (x : ℂ) + I * p) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa using (((continuous_ofReal.tendsto 0).const_mul I).const_add (x : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine (hg.hol.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [ht.eventually hg.upper, self_mem_nhdsWithin] with p hp hp'
  exact (hp (by simpa [upperHalfPlaneSet] using hp')).symm

private lemma boundary (h : Shift W G C) (href : Reference A H) (hx : Good W G H x) :
    ∃ g k, Sheet W G x g ∧ Sheet W G (-↑x) k ∧ g x + k (-↑x) = H x ∧
      ‖g x‖ ≤ C ∧ ‖k (-↑x)‖ ≤ C ∧ (g x).im = -(A / √(1 - x ^ 2)) / 2 ∧
      (k (-↑x)).im = -(A / √(1 - x ^ 2)) / 2 := by
  obtain ⟨hx, g, k, hg, hk, he⟩ := hx
  have eq := he.self_of_nhds
  have hneg : Sheet W G (↑(-x : ℝ)) k := by rwa [ofReal_neg]
  have ht := hg.vertical
  have hu := hneg.vertical
  simp only [ofReal_neg] at hu
  have hpos (y : ℝ) : ∀ᶠ p : ℝ in 𝓝[>] 0, (y : ℂ) + I * p ∈ U := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    simpa [upperHalfPlaneSet] using hp
  have hn := hpos (-x)
  simp only [ofReal_neg] at hn
  refine ⟨g, k, hg, hk, eq, le_of_tendsto ht.norm ((hpos x).mono fun _ hp => h.bound _ hp),
    le_of_tendsto hu.norm (hn.mono fun _ hp => h.bound _ hp), ?_⟩
  have e : (g x).im = (k (-↑x)).im := by
    apply tendsto_nhds_unique_of_eventuallyEq (continuous_im.continuousAt.tendsto.comp ht)
      (continuous_im.continuousAt.tendsto.comp hu)
    filter_upwards [hpos x] with p hp
    have a : -conj ((x : ℂ) + I * p) = -↑x + I * p := by simp [add_comm]
    exact (a ▸ h.symm _ hp : (G (-↑x + I * p)).im = (G (↑x + I * p)).im).symm
  have hi := congrArg im eq
  rw [add_im, href.value x hx] at hi
  constructor <;> linarith

private lemma extend (h : Shift W G C) (ha : 0 < A) (hx : x ^ 2 < 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 x)) (v : ℕ → ℂ)
    (hb : ∀ n, ‖v n‖ ≤ C) (hi : ∀ n, (v n).im = -(A / √(1 - (t n) ^ 2)) / 2)
    (he : ∀ n, W (↑(t n) + (v n)⁻¹) = v n) : ∃ g, Sheet W G x g := by
  obtain ⟨b, _, φ, hφ, hv⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq
    (fun n => mem_closedBall_zero_iff.mpr (hb n))
  have hs := ht.comp hφ.tendsto_atTop
  have hd : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  have bi : b.im = -(A / √(1 - x ^ 2)) / 2 := by
    apply tendsto_nhds_unique_of_eventuallyEq (continuous_im.continuousAt.tendsto.comp hv)
      (((tendsto_const_nhds (x := A)).div
        ((tendsto_const_nhds.sub (hs.pow 2)).sqrt) hd.ne').neg.div_const 2)
    exact Eventually.of_forall fun n => hi (φ n)
  have bl : b.im < 0 := by
    rw [bi]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos ha hd)) (by norm_num)
  have bn : b ≠ 0 := fun e => bl.ne (congrArg im e)
  have hm : (x : ℂ) + b⁻¹ ∈ U := by
    change 0 < ((x : ℂ) + b⁻¹).im
    rw [add_im, ofReal_im, zero_add, inv_im]
    exact div_pos (neg_pos.mpr bl) (normSq_pos.mpr bn)
  have hb' : W (↑x + b⁻¹) = b := tendsto_nhds_unique_of_eventuallyEq
    ((h.hol _ hm).continuousAt.tendsto.comp (hs.ofReal.add (hv.inv₀ bn))) hv
    (Eventually.of_forall fun n => he (φ n))
  obtain ⟨g, hg, _⟩ := branch (x := x) h hm (by rw [hb', add_sub_cancel_right])
  exact ⟨g, hg⟩

private lemma good_closed (h : Shift W G C) (href : Reference A H) (ha : 0 < A) :
    closure {x | Good W G H x} ∩ Ico 0 1 ⊆ {x | Good W G H x} := by
  rintro x ⟨hx, h0, h1⟩
  by_contra bad
  have hx' : x ^ 2 < 1 := by nlinarith
  obtain ⟨t, ht, htx⟩ := mem_closure_iff_seq_limit.mp hx
  choose g k hg hk eq bg bk ig ik using fun n => boundary h href (ht n)
  obtain ⟨a, ha'⟩ := extend h ha hx' htx (fun n => g n (t n)) bg ig
    (fun n => (hg n).rel.self_of_nhds)
  obtain ⟨b, hb'⟩ := extend h ha (by simpa using hx' : (-x) ^ 2 < 1) htx.neg
    (fun n => k n (-↑(t n))) bk (by simpa using ik)
    (fun n => by simpa using (hk n).rel.self_of_nhds)
  rw [ofReal_neg] at hb'
  apply bad
  refine ⟨hx', a, b, ha', hb', ?_⟩
  have han : AnalyticAt ℂ (fun z => a z + b (-z)) x :=
    ha'.hol.add (hb'.hol.comp (analyticAt_id.neg))
  apply (han.frequently_eq_iff_eventually_eq (href.hol x hx')).mp
  have ha₀ : Tendsto (fun n => (t n : ℂ)) atTop (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨htx.ofReal, Eventually.of_forall ?_⟩
    intro n hn
    exact bad ((ofReal_injective hn : t n = x) ▸ ht n)
  refine ha₀.frequently (Eventually.frequently ?_)
  filter_upwards [htx.ofReal.eventually ha'.open_near, htx.ofReal.neg.eventually hb'.open_near]
    with n an bn
  have ea := tendsto_nhds_unique an.vertical (hg n).vertical
  have eb : b (-↑(t n)) = k n (-↑(t n)) := by
    have sb := hk n
    rw [← ofReal_neg] at bn sb ⊢
    exact tendsto_nhds_unique bn.vertical sb.vertical
  exact (congrArg₂ (· + ·) ea eb).trans (eq n)

private lemma start (P : Profiles) (h : Shift W G C) (href : Reference P.A H)
    (hW : ∀ s (p : ℝ), 0 < p → W (I * p) = -(I * ↑(P.A / √(1 + p ^ 2) - P.R true s p))) :
    Good W G H 0 := by
  have axis (s : Bool) : ∃ g, Sheet W G 0 g ∧
      ∀ᶠ p : ℝ in 𝓝 0, g (I * p) = -(I * ↑(P.R false s p)) := by
    let r := P.R false s
    let q (p : ℝ) := p + (r p)⁻¹
    have hq : 0 < q 0 := add_pos_of_nonneg_of_pos le_rfl (inv_pos.mpr (P.pos _ _ _))
    have cq : Continuous q := continuous_id.add ((P.cont false s).inv₀
      (fun p => (P.pos false s p).ne'))
    have hstep (p : ℝ) (hp : 0 < q p) : W (I * q p) = -(I * ↑(r p)) := by
      have e : r p + P.R true s (q p) = P.A / √(1 + (q p) ^ 2) := P.step false s p
      rw [hW s _ hp, ← e, add_sub_cancel_right]
    have eq (p : ℝ) (hp : 0 < q p) : I * q p - (W (I * q p))⁻¹ = I * p := by
      rw [hstep p hp, inv_neg, mul_inv, inv_I]
      unfold q
      push_cast
      ring
    have hu : I * q 0 ∈ U := by change 0 < (I * q 0).im; simpa using hq
    obtain ⟨g, hg, hh⟩ := branch (x := 0) h hu (by simpa using eq 0 hq)
    rw [ofReal_zero] at hg
    refine ⟨g, hg, ?_⟩
    filter_upwards [((cq.tendsto 0).ofReal.const_mul I).eventually hh,
      (cq.tendsto 0).eventually (lt_mem_nhds hq)] with p hv hp
    rw [eq p hp, hstep p hp] at hv
    exact hv
  obtain ⟨g, hg, eg⟩ := axis false
  obtain ⟨k, hk, ek⟩ := axis true
  refine ⟨by norm_num, g, k, by simpa using hg, by simpa using hk, ?_⟩
  rw [ofReal_zero]
  have han : AnalyticAt ℂ (fun z => g z + k (-z)) 0 := by
    have hkn : AnalyticAt ℂ k (-(0 : ℂ)) := by simpa using hk.hol
    exact hg.hol.add (hkn.comp analyticAt_id.neg)
  have h0 : AnalyticAt ℂ H 0 := by simpa using href.hol 0 (by norm_num)
  apply (han.frequently_eq_iff_eventually_eq h0).mp
  have ht : Tendsto (fun p : ℝ => I * p) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_ofReal.tendsto 0).const_mul I).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hp))
  refine ht.frequently (Eventually.frequently ?_)
  have hneg : Tendsto (fun p : ℝ => -p) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
  filter_upwards [eg.filter_mono nhdsWithin_le_nhds,
    (hneg.eventually ek).filter_mono nhdsWithin_le_nhds] with p hp hm
  rw [ofReal_neg, mul_neg] at hm
  rw [hp, hm, href.axis, ← P.opposite false false p]
  push_cast
  simp [mul_add, add_comm]

private lemma blowup (ha : 0 < A) (hc : 0 < C) :
    ∃ x ∈ Ico (0 : ℝ) 1, C < A / (2 * √(1 - x ^ 2)) := by
  let e := min (1/2 : ℝ) (A^2 / (16*C^2))
  have he : 0 < e := by unfold e; positivity
  have hl : e ≤ 1/2 := min_le_left _ _
  have hu := (le_div_iff₀ (show 0 < 16*C^2 by positivity)).mp
    (show e ≤ A^2 / (16*C^2) from min_le_right _ _)
  refine ⟨1-e, ⟨by linarith, by linarith⟩, ?_⟩
  have hp : 0 < 1-(1-e)^2 := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  have hh : (C*(2*√(1-(1-e)^2)))^2 < A^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg C), sq_pos_of_pos ha]
  nlinarith

/-- Let `P` be signed profiles. Suppose `W` is holomorphic from the upper half-plane
to the lower one and `Im(1/W(z)) < Im z` somewhere in the upper half-plane. For every
upper-half-plane `z`, suppose `w = z + 1/G(z)` is there too, `G(z) = W(w)`, `‖G(z)‖ ≤ C`
for a fixed `C > 0`, and `Im G` is invariant under reflection across the imaginary axis.
Let `H(ip) = -i A / √(1+p²)` for real `p`, with `H` analytic at every real `|x| < 1`
and `Im H(x) = -A / √(1-x²)` there. Then it is impossible to have
`W(ip) = -i (A / √(1+p²) - R(true,s,p))` for both sides `s` and all `p > 0`. -/
public theorem no_bounded_shift (P : Profiles) (hc : 0 < C)
    (hw : AnalyticOnNhd ℂ W U) (hl : ∀ z ∈ U, (W z).im < 0)
    (hs : ∃ z ∈ U, ((W z)⁻¹).im < z.im)
    (hu : ∀ z ∈ U, z + (G z)⁻¹ ∈ U ∧ W (z + (G z)⁻¹) = G z)
    (hy : ∀ z ∈ U, (G (-conj z)).im = (G z).im) (hb : ∀ z ∈ U, ‖G z‖ ≤ C)
    (hd : ∀ x : ℝ, x ^ 2 < 1 → AnalyticAt ℂ H x)
    (hr : ∀ x : ℝ, x ^ 2 < 1 → (H x).im = -(P.A / √(1 - x ^ 2)))
    (hi : ∀ p : ℝ, H (I * p) = -(I * ↑(P.A / √(1 + p ^ 2))))
    (hW : ∀ s (p : ℝ), 0 < p → W (I * p) = -(I * ↑(P.A / √(1 + p ^ 2) - P.R true s p))) :
    False := by
  have h : Shift W G C := ⟨hw, hl, hs, hu, hy, hb⟩
  have href : Reference P.A H := ⟨hd, hr, hi⟩
  have allGood := isPreconnected_Ico.subset_of_closure_inter_subset good_open
    ⟨0, ⟨le_rfl, one_pos⟩, start P h href hW⟩ (good_closed h href P.length_pos)
  obtain ⟨x, hx, hlt⟩ := blowup P.length_pos hc
  obtain ⟨g, _, _, _, _, hg, _, he, _⟩ := boundary h href (allGood hx)
  have hle := (neg_le_abs (g x).im).trans ((abs_im_le_norm _).trans hg)
  rw [he] at hle
  linarith [show P.A / (2 * √(1 - x ^ 2)) = P.A / √(1 - x ^ 2) / 2 by ring]

end

end MathlibExt.Geometry.Equichordal
