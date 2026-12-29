/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preservation of sign order on moving strips

The two-point argument uses the signed product only where its factors have the required
signs. A positive maximum lies away from the diagonal and both zero sets. A quadratic
penalty handles infinite endpoints. Only derivatives along individual axes are used.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

/-- `Second f x q` means that `f` has a derivative on a neighborhood of `x` and this
first derivative has derivative `q` at `x`. -/
@[expose] public def Second (f : ℝ → ℝ) (x q : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) ∧ HasDerivAt g q x

variable {f g : ℝ → ℝ} {x y t q r d L a : ℝ}

/-- Combine two second derivatives along the same axis by subtraction. -/
public theorem Second.sub (hf : Second f x q) (hg : Second g x r) :
    Second (fun z => f z - g z) x (q - r) := by
  obtain ⟨u, hu, du⟩ := hf
  obtain ⟨v, hv, dv⟩ := hg
  exact ⟨fun z => u z - v z, (hu.and hv).mono fun _ h => h.1.sub h.2, du.sub dv⟩

/-- Multiplication by a real constant scales the second derivative. -/
public theorem Second.const_mul (hf : Second f x q) (b : ℝ) :
    Second (fun z => b * f z) x (b * q) := by
  obtain ⟨u, hu, du⟩ := hf
  exact ⟨fun z => b * u z, hu.mono fun _ h => h.const_mul b, du.const_mul b⟩

/-- Negation reverses the sign of the second derivative. -/
public theorem Second.neg (hf : Second f x q) : Second (fun z => -f z) x (-q) := by
  simpa using hf.const_mul (-1)

private theorem second_const (b x : ℝ) : Second (fun _ => b) x 0 := by
  exact ⟨fun _ => 0, Eventually.of_forall fun y => hasDerivAt_const y b, hasDerivAt_const x 0⟩

private theorem second_sq (b x : ℝ) : Second (fun z => z ^ 2 + b) x 2 := by
  refine ⟨fun z => 2 * z, Eventually.of_forall fun z => ?_, ?_⟩
  · simpa [pow_two, two_mul] using (((hasDerivAt_id' z).mul (hasDerivAt_id' z)).add_const b)
  · simpa using (hasDerivAt_id' x).const_mul 2

private theorem second_nonpos (hf : Second f x q) (hm : IsLocalMax f x) : q ≤ 0 := by
  obtain ⟨u, hu, du⟩ := hf
  by_contra! hq
  have he : deriv f =ᶠ[𝓝 x] u := hu.mono fun _ h => h.deriv
  have hq' : 0 < deriv (deriv f) x := by rw [he.deriv_eq, du.deriv]; exact hq
  have hi := isStrictLocalMin_of_deriv_deriv_pos hq' hm.deriv_eq_zero
    hu.self_of_nhds.continuousAt
  change ∀ᶠ z in 𝓝[≠] x, f x < f z at hi
  have hm' : ∀ᶠ z in 𝓝[≠] x, f z ≤ f x :=
    (show ∀ᶠ z in 𝓝 x, f z ≤ f x from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨_, lt, le⟩ := (hi.and hm').exists
  exact lt.not_ge le

private theorem time_nonneg (hf : HasDerivAt f q t)
    (hm : ∀ᶠ s in 𝓝[<] t, f s ≤ f t) : 0 ≤ q := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  filter_upwards [hm, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hs) (sub_nonpos.mpr (le_of_lt hst))

private abbrev Point := ℝ × ℝ × ℝ

private def penalty (d a : ℝ) (p : Point) : ℝ :=
  1 + p.1 ^ 2 + p.2.1 ^ 2 + (4 * d + 1) * (p.2.2 - a)

private def damp (a L t : ℝ) := Real.exp (-L * (t - a))

private def perturbed (F : Point → ℝ) (d L a ε : ℝ) (p : Point) : ℝ :=
  damp a L p.2.2 * F p - ε * penalty d a p

private def SubsolutionAt (F : Point → ℝ) (d L : ℝ) (p : Point) : Prop :=
  ∃ v q r : ℝ, HasDerivAt (fun s => F (p.1, p.2.1, s)) v p.2.2 ∧
    Second (fun z => F (z, p.2.1, p.2.2)) p.1 q ∧
    Second (fun z => F (p.1, z, p.2.2)) p.2.1 r ∧ v ≤ d * (q + r) + L * F p

variable {K : Set Point} {F : Point → ℝ} {ε T : ℝ}

private theorem penalty_bound (hd : 0 < d) {p : Point} (hp : a ≤ p.2.2) :
    p.1 ^ 2 + p.2.1 ^ 2 < penalty d a p := by
  unfold penalty
  linarith [mul_nonneg (show 0 ≤ 4 * d + 1 by linarith) (sub_nonneg.mpr hp)]

private theorem attain (hd : 0 < d) (hL : 0 ≤ L) (he : 0 < ε)
    (hK : IsClosed K) (ht : ∀ p ∈ K, a ≤ p.2.2) (hc : ContinuousOn F K)
    (hb : ∃ M : ℝ, ∀ p ∈ K, p.2.2 ≤ T → F p ≤ M)
    {p : Point} (hp : p ∈ K) (hpT : p.2.2 ≤ T) (hpv : 0 < perturbed F d L a ε p) :
    ∃ z ∈ K, z.2.2 ≤ T ∧ 0 < perturbed F d L a ε z ∧
      ∀ w ∈ K, w.2.2 ≤ T → perturbed F d L a ε w ≤ perturbed F d L a ε z := by
  let V := perturbed F d L a ε
  let A := {p ∈ K | p.2.2 ≤ T}
  have ha : IsClosed A := hK.isClosed_le (by fun_prop) continuousOn_const
  have hv : ContinuousOn V A := by
    have hc' : ContinuousOn F A := hc.mono fun _ hz => hz.1
    unfold V perturbed penalty damp
    fun_prop
  let B := {p ∈ A | 0 ≤ V p}
  have hbc : IsClosed B := ha.isClosed_le continuousOn_const hv
  obtain ⟨M, hM⟩ := hb
  let R := Real.sqrt (M / ε)
  have hsub : B ⊆ Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc a T := by
    rintro z ⟨⟨hz, zt⟩, zv⟩
    have bound := penalty_bound hd (ht z hz)
    have pos : 0 < penalty d a z := lt_of_le_of_lt (by positivity) bound
    have dz : damp a L z.2.2 ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (sub_nonneg.mpr (ht z hz)))
    have vz : ε * penalty d a z ≤ damp a L z.2.2 * F z := sub_nonneg.mp zv
    have fz := pos_of_mul_pos_right ((mul_pos he pos).trans_le vz) (Real.exp_pos _).le
    have b : penalty d a z ≤ M / ε := by
      rw [le_div_iff₀ he, mul_comm]
      exact vz.trans ((mul_le_of_le_one_left fz.le dz).trans (hM z hz zt))
    have aux (x : ℝ) (hx : x ^ 2 < M / ε) : x ∈ Icc (-R) R :=
      ⟨by
        have h : -x < R := Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact hx)
        linarith,
        (Real.lt_sqrt_of_sq_lt hx).le⟩
    exact ⟨aux _ (by linarith [sq_nonneg z.2.1]), aux _ (by linarith [sq_nonneg z.1]),
      ht z hz, zt⟩
  have compact := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
    hbc hsub
  have pb : p ∈ B := ⟨⟨hp, hpT⟩, hpv.le⟩
  obtain ⟨z, hz, hm⟩ := compact.exists_isMaxOn ⟨p, pb⟩ (hv.mono fun _ hw => hw.1)
  have zp : 0 < V z := hpv.trans_le (hm pb)
  refine ⟨z, hz.1.1, hz.1.2, zp, fun w hw hwt => ?_⟩
  by_cases h : 0 ≤ V w
  · exact hm ⟨⟨hw, hwt⟩, h⟩
  · exact (not_le.mp h).le.trans zp.le

private theorem no_peak (hd : 0 < d) (he : 0 < ε) {p : Point}
    (hk : K ∈ 𝓝 p) (hs : SubsolutionAt F d L p)
    (hm : ∀ w ∈ K, w.2.2 ≤ p.2.2 → perturbed F d L a ε w ≤ perturbed F d L a ε p) :
    False := by
  rcases p with ⟨x, y, t⟩
  obtain ⟨v, q, r, hv, hq, hr, hsub⟩ := hs
  let V := perturbed F d L a ε
  have peakX : IsLocalMax (fun z => V (z, y, t)) x := by
    have h : ContinuousAt (fun z : ℝ => (z, y, t)) x := by fun_prop
    filter_upwards [h.preimage_mem_nhds hk] with z hz using hm _ hz le_rfl
  have peakY : IsLocalMax (fun z => V (x, z, t)) y := by
    have h : ContinuousAt (fun z : ℝ => (x, z, t)) y := by fun_prop
    filter_upwards [h.preimage_mem_nhds hk] with z hz using hm _ hz le_rfl
  have peakT : ∀ᶠ s in 𝓝[<] t, V (x, y, s) ≤ V (x, y, t) := by
    have h : ContinuousAt (fun z : ℝ => (x, y, z)) t := by fun_prop
    have h' : ∀ᶠ z in 𝓝 t, (x, y, z) ∈ K := h.preimage_mem_nhds hk
    filter_upwards [h'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz zt
    exact hm _ hz (le_of_lt zt)
  let b := damp a L t
  have dx : Second (fun z => penalty d a (z, y, t)) x 2 := by
    convert second_sq (1 + y ^ 2 + (4 * d + 1) * (t - a)) x using 1
    funext z
    unfold penalty
    ring
  have dy : Second (fun z => penalty d a (x, z, t)) y 2 := by
    convert second_sq (1 + x ^ 2 + (4 * d + 1) * (t - a)) y using 1
    funext z
    unfold penalty
    ring
  have dt : HasDerivAt (fun z => penalty d a (x, y, z)) (4 * d + 1) t := by
    simpa [penalty] using ((((hasDerivAt_id' t).sub_const a).const_mul (4 * d + 1)).const_add
      (1 + x ^ 2 + y ^ 2))
  have db : HasDerivAt (damp a L) (b * -L) t := by
    change HasDerivAt (fun s => Real.exp (-L * (s - a))) (Real.exp (-L * (t - a)) * -L) t
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul (-L)).exp
  have xx := second_nonpos ((hq.const_mul b).sub (dx.const_mul ε)) peakX
  have yy := second_nonpos ((hr.const_mul b).sub (dy.const_mul ε)) peakY
  have tt := time_nonneg ((db.mul hv).sub (dt.const_mul ε)) peakT
  have bb : 0 < b := Real.exp_pos _
  change 0 ≤ b * -L * F (x, y, t) + b * v - ε * (4 * d + 1) at tt
  change v ≤ d * (q + r) + L * F (x, y, t) at hsub
  linarith only [tt, he, mul_le_mul_of_nonneg_left hsub bb.le,
    mul_nonpos_of_nonneg_of_nonpos hd.le xx, mul_nonpos_of_nonneg_of_nonpos hd.le yy]

private theorem maximum (hd : 0 < d) (hL : 0 ≤ L)
    (hK : IsClosed K) (ht : ∀ p ∈ K, a ≤ p.2.2) (hc : ContinuousOn F K)
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ p ∈ K, p.2.2 ≤ T → F p ≤ M)
    (hpos : ∀ p ∈ K, 0 < F p → K ∈ 𝓝 p ∧ SubsolutionAt F d L p) :
    ∀ p ∈ K, F p ≤ 0 := by
  intro p hp
  by_contra! h
  have hpn : 0 < penalty d a p :=
    lt_of_le_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) (penalty_bound hd (ht p hp))
  have hz : 0 < damp a L p.2.2 * F p := mul_pos (Real.exp_pos _) h
  let ε := damp a L p.2.2 * F p / (2 * penalty d a p)
  have he : 0 < ε := div_pos hz (by positivity)
  have hv : 0 < perturbed F d L a ε p := by
    unfold perturbed ε
    rw [div_mul_eq_mul_div, sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hz hpn]
  obtain ⟨z, zk, zt, zv, zm⟩ := attain hd hL he hK ht hc (hb _) hp le_rfl hv
  have zpos : 0 < F z := by
    have hz' := penalty_bound hd (ht z zk)
    have hz'' : 0 < penalty d a z := lt_of_le_of_lt (by positivity) hz'
    exact pos_of_mul_pos_right ((mul_pos he hz'').trans (sub_pos.mp zv)) (Real.exp_pos _).le
  obtain ⟨hi, hs⟩ := hpos z zk zpos
  exact no_peak hd he (a := a) hi hs (fun w hw hwz => zm w hw (hwz.trans zt))

variable {S : Set (ℝ × ℝ)} {w : ℝ → ℝ → ℝ}

/-- On a closed space-time set lying at or above time `a`, let `w` be continuous and bounded
above on each finite time interval. If every positive point is interior and satisfies
`wₜ ≤ d wₓₓ + L w`, with `d > 0`, `L ≥ 0` and the separate derivatives in the statement,
then `w ≤ 0` on the set. No spatial bound on the set is needed. -/
public theorem scalarComparison (hd : 0 < d) (hL : 0 ≤ L) (hS : IsClosed S)
    (ht : ∀ x t, (x, t) ∈ S → a ≤ t)
    (hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S)
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ x t, (x, t) ∈ S → t ≤ T → w x t ≤ M)
    (hpos : ∀ x t, (x, t) ∈ S → 0 < w x t → S ∈ 𝓝 (x, t) ∧
      ∃ v q : ℝ, HasDerivAt (w x) v t ∧ Second (fun z => w z t) x q ∧
        v ≤ d * q + L * w x t) : ∀ x t, (x, t) ∈ S → w x t ≤ 0 := by
  let X : Point → ℝ × ℝ := fun p => (p.1, p.2.2)
  have hX : Continuous X := by unfold X; fun_prop
  let K := X ⁻¹' S
  let F : Point → ℝ := fun p => w p.1 p.2.2
  have hF : ContinuousOn F K := hc.comp hX.continuousOn (fun _ h => h)
  have hB (T : ℝ) : ∃ M : ℝ, ∀ p ∈ K, p.2.2 ≤ T → F p ≤ M := by
    obtain ⟨M, hM⟩ := hb T
    exact ⟨M, fun p hp => hM _ _ hp⟩
  have he : ∀ p ∈ K, 0 < F p → K ∈ 𝓝 p ∧ SubsolutionAt F d L p := by
    rintro ⟨x, y, t⟩ hp hf
    obtain ⟨hi, v, q, hv, hq, hle⟩ := hpos x t hp hf
    exact ⟨hX.continuousAt.preimage_mem_nhds hi, v, q, 0, hv, hq,
      second_const (w x t) y, by simpa [F] using hle⟩
  exact fun x t hx => maximum hd hL (hS.preimage hX) (fun _ h => ht _ _ h) hF hB he
    (x, 0, t) hx

/-- `LinearOn` requires continuity on `S`, a uniform bound there, and
`wₜ = d wₓₓ + b w` at each nonzero interior point, with some `b ≤ L` at that point.
No continuity of the coefficient or joint continuity of derivatives is required. -/
public structure LinearOn (S : Set (ℝ × ℝ)) (d L : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S
  bounded : ∃ M : ℝ, ∀ x t, (x, t) ∈ S → |w x t| ≤ M
  equation : ∀ x t, S ∈ 𝓝 (x, t) → w x t ≠ 0 →
    ∃ q b : ℝ, b ≤ L ∧ Second (fun z => w z t) x q ∧ HasDerivAt (w x) (d * q + b * w x t) t

/-- Negation preserves the same equation and coefficient bound. -/
public theorem LinearOn.neg (h : LinearOn S d L w) : LinearOn S d L (fun x t => -w x t) := by
  obtain ⟨hc, ⟨M, hM⟩, he⟩ := h
  refine ⟨hc.neg, ⟨M, fun x t hxt => by simpa using hM x t hxt⟩, ?_⟩
  intro x t hx hn
  obtain ⟨q, b, hb, hs, hv⟩ := he x t hx (neg_ne_zero.mp hn)
  refine ⟨-q, b, hb, hs.neg, ?_⟩
  convert hv.neg using 1
  ring

private def pairs (S : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℝ) : Set Point :=
  {p | (p.1, p.2.2) ∈ S ∧ (p.2.1, p.2.2) ∈ S ∧ p.1 ≤ p.2.1 ∧
    0 ≤ w p.1 p.2.2 ∧ w p.2.1 p.2.2 ≤ 0}

private def product (w : ℝ → ℝ → ℝ) (p : Point) : ℝ := -(w p.1 p.2.2 * w p.2.1 p.2.2)

private theorem pairs_closed (hS : IsClosed S) (h : LinearOn S d L w) :
    IsClosed (pairs S w) ∧ ContinuousOn (product w) (pairs S w) := by
  let X : Point → ℝ × ℝ := fun p => (p.1, p.2.2)
  let Y : Point → ℝ × ℝ := fun p => (p.2.1, p.2.2)
  have hX : Continuous X := by unfold X; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  let A := (X ⁻¹' S ∩ Y ⁻¹' S) ∩ {p : Point | p.1 ≤ p.2.1}
  have ha : IsClosed A := ((hS.preimage hX).inter (hS.preimage hY)).inter
    (isClosed_le continuous_fst (continuous_fst.comp continuous_snd))
  have fx : ContinuousOn (fun p : Point => w p.1 p.2.2) A :=
    h.continuous.comp hX.continuousOn fun _ h => h.1.1
  have fy : ContinuousOn (fun p : Point => w p.2.1 p.2.2) A :=
    h.continuous.comp hY.continuousOn fun _ h => h.1.2
  have eq : pairs S w = {p ∈ {p ∈ A | 0 ≤ w p.1 p.2.2} | w p.2.1 p.2.2 ≤ 0} := by
    ext p
    simp only [pairs, A, X, Y, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [eq]
  exact ⟨(ha.isClosed_le continuousOn_const fx).isClosed_le (fy.mono fun _ h => h.1)
    continuousOn_const, (fx.mul fy).neg.mono fun _ h => h.1.1⟩

private theorem pairs_interior (h : LinearOn S d L w) (hx : S ∈ 𝓝 (x, t))
    (hy : S ∈ 𝓝 (y, t)) (hxy : x < y) (hp : 0 < w x t) (hn : w y t < 0) :
    pairs S w ∈ 𝓝 (x, y, t) := by
  let p : Point := (x, y, t)
  have hX : ContinuousAt (fun z : Point => (z.1, z.2.2)) p := by fun_prop
  have hY : ContinuousAt (fun z : Point => (z.2.1, z.2.2)) p := by fun_prop
  have less : ∀ᶠ z in 𝓝 p, z.1 < z.2.1 :=
    continuousAt_fst.eventually_lt (continuousAt_fst.comp continuousAt_snd) hxy
  have fx : ContinuousAt (fun z : Point => w z.1 z.2.2) p :=
    ContinuousAt.comp (f := fun z : Point => (z.1, z.2.2)) (g := fun z : ℝ × ℝ => w z.1 z.2)
      (x := p) (h.continuous.continuousAt hx) hX
  have fy : ContinuousAt (fun z : Point => w z.2.1 z.2.2) p :=
    ContinuousAt.comp (f := fun z : Point => (z.2.1, z.2.2)) (g := fun z : ℝ × ℝ => w z.1 z.2)
      (x := p) (h.continuous.continuousAt hy) hY
  have pos : ∀ᶠ z in 𝓝 p, 0 < w z.1 z.2.2 := continuousAt_const.eventually_lt fx hp
  have neg : ∀ᶠ z in 𝓝 p, w z.2.1 z.2.2 < 0 := fy.eventually_lt continuousAt_const hn
  filter_upwards [hX.preimage_mem_nhds hx, hY.preimage_mem_nhds hy, less, pos, neg]
    with z zx zy zl zp zn using ⟨zx, zy, zl.le, zp.le, zn.le⟩

private theorem product_subsolution (h : LinearOn S d L w) (hx : S ∈ 𝓝 (x, t))
    (hy : S ∈ 𝓝 (y, t)) (hp : 0 < w x t) (hn : w y t < 0) :
    SubsolutionAt (product w) d (2 * L) (x, y, t) := by
  obtain ⟨p, b, hb, sx, tx⟩ := h.equation x t hx hp.ne'
  obtain ⟨q, c, hc, sy, ty⟩ := h.equation y t hy hn.ne
  refine ⟨_, -(w y t * p), -(w x t * q), (tx.mul ty).neg, ?_, (sy.const_mul (w x t)).neg, ?_⟩
  · change Second (fun z => -(w z t * w y t)) x _
    simp_rw [mul_comm (w _ t) (w y t)]
    exact (sx.const_mul (w y t)).neg
  · dsimp only [product]
    have pos := neg_pos.mpr (mul_neg_of_pos_of_neg hp hn)
    linarith only [mul_le_mul_of_nonneg_right (show b + c ≤ 2 * L by linarith) pos.le]

/-- `OrderedAt S w t` excludes a strictly positive value strictly to the left of a strictly
negative value on the time-`t` slice of `S`. -/
@[expose] public def OrderedAt (S : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x y, (x, t) ∈ S → (y, t) ∈ S → x < y → 0 < w x t → 0 ≤ w y t

/-- For `LinearOn` on a closed strip lying at or above `a` with positive diffusion and
nonnegative coefficient bound, preserve the initial sign order if each violating pair at a
later time consists of two interior points. -/
public theorem LinearOn.orderedAt (h : LinearOn S d L w) (hd : 0 < d) (hL : 0 ≤ L)
    (hS : IsClosed S) (ht : ∀ x t, (x, t) ∈ S → a ≤ t) (h₀ : OrderedAt S w a)
    (side : ∀ x y t, a < t → (x, t) ∈ S → (y, t) ∈ S → x < y → 0 < w x t → w y t < 0 →
      S ∈ 𝓝 (x, t) ∧ S ∈ 𝓝 (y, t)) (t : ℝ) : OrderedAt S w t := by
  obtain ⟨hK, hc⟩ := pairs_closed hS h
  obtain ⟨M, hM⟩ := h.bounded
  have hb (T : ℝ) : ∃ B : ℝ, ∀ p ∈ pairs S w, p.2.2 ≤ T → product w p ≤ B := by
    refine ⟨M * M, ?_⟩
    rintro ⟨x, y, s⟩ ⟨hx, hy, _, hp, hn⟩ _
    change -(w x s * w y s) ≤ M * M
    rw [← mul_neg]
    exact mul_le_mul (le_trans (le_abs_self _) (hM x s hx))
      (le_trans (neg_le_abs _) (hM y s hy)) (neg_nonneg.mpr hn)
      ((abs_nonneg _).trans (hM x s hx))
  have hpos : ∀ p ∈ pairs S w, 0 < product w p →
      pairs S w ∈ 𝓝 p ∧ SubsolutionAt (product w) d (2 * L) p := by
    rintro ⟨x, y, s⟩ ⟨hx, hy, hxy, hp, hn⟩ hprod
    change 0 < -(w x s * w y s) at hprod
    have px : 0 < w x s := lt_of_le_of_ne hp (by intro e; rw [← e] at hprod; simp at hprod)
    have ny : w y s < 0 := lt_of_le_of_ne hn (by intro e; rw [e] at hprod; simp at hprod)
    have lt : x < y := lt_of_le_of_ne hxy (by rintro rfl; exact (lt_asymm px ny))
    have hs : a < s := (ht x s hx).lt_of_ne (by
      rintro rfl
      exact ny.not_ge (h₀ x y hx hy lt px))
    obtain ⟨ix, iy⟩ := side x y s hs hx hy lt px ny
    exact ⟨pairs_interior h ix iy lt px ny, product_subsolution h ix iy px ny⟩
  have bound := maximum hd (by positivity : 0 ≤ 2 * L) hK
    (fun p hp => ht _ _ hp.1) hc hb hpos
  intro x y hx hy hxy hp
  by_contra! hn
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg hp hn)).not_ge
    (bound (x, y, t) ⟨hx, hy, hxy.le, hp.le, hn.le⟩)

/-- For `LinearOn` with positive diffusion and nonnegative coefficient bound, reverse the
signs in the initial order and side condition on a closed strip above `a`. Then no strictly
negative value lies strictly left of a strictly positive value at any time on the strip. -/
public theorem LinearOn.orderedAt_neg (h : LinearOn S d L w) (hd : 0 < d) (hL : 0 ≤ L)
    (hS : IsClosed S) (ht : ∀ x t, (x, t) ∈ S → a ≤ t)
    (h₀ : OrderedAt S (fun x t => -w x t) a)
    (side : ∀ x y t, a < t → (x, t) ∈ S → (y, t) ∈ S → x < y → w x t < 0 → 0 < w y t →
      S ∈ 𝓝 (x, t) ∧ S ∈ 𝓝 (y, t)) (t : ℝ) : OrderedAt S (fun x t => -w x t) t := by
  exact h.neg.orderedAt hd hL hS ht h₀ (fun x y s hs hx hy hxy hp hn =>
    side x y s hs hx hy hxy (neg_pos.mp hp) (neg_neg_iff_pos.mp hn)) t

/-- The interval `I` translated by `s + c t` at times `t ≥ a`. The interval may be unbounded. -/
@[expose] public def movingStrip (a c s : ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.2 ∧ p.1 - (s + c * p.2) ∈ I}

variable {I : Set ℝ} {c s : ℝ}

/-- Translating a closed interval at constant speed after time `a` gives a closed strip. -/
public theorem movingStrip_closed (a c s : ℝ) (hI : IsClosed I) :
    IsClosed (movingStrip a c s I) := by
  exact (isClosed_le continuous_const continuous_snd).inter
    (hI.preimage (show Continuous (fun z : ℝ × ℝ => z.1 - (s + c * z.2)) by fun_prop))

/-- After time `a`, a point whose translated coordinate is interior is interior in space-time. -/
public theorem movingStrip_mem_nhds (ht : a < t) (hx : I ∈ 𝓝 (x - (s + c * t))) :
    movingStrip a c s I ∈ 𝓝 (x, t) := by
  have h : ContinuousAt (fun z : ℝ × ℝ => z.1 - (s + c * z.2)) (x, t) := by fun_prop
  exact inter_mem (continuousAt_snd.preimage_mem_nhds (Ici_mem_nhds ht))
    (h.preimage_mem_nhds hx)

/-- On a moving closed interval, `LinearOn` preserves the initial sign order if the value
at any left endpoint is nonpositive and at any right endpoint is nonnegative at later times.
An absent endpoint imposes no condition. The diffusion must be positive and the coefficient
bound nonnegative. -/
public theorem LinearOn.moving (h : LinearOn (movingStrip a c s I) d L w)
    (hd : 0 < d) (hL : 0 ≤ L) (hI : IsClosed I) (hi : OrdConnected I)
    (h₀ : OrderedAt (movingStrip a c s I) w a)
    (left : ∀ x t, a < t → IsLeast I (x - (s + c * t)) → w x t ≤ 0)
    (right : ∀ y t, a < t → IsGreatest I (y - (s + c * t)) → 0 ≤ w y t)
    (t : ℝ) : OrderedAt (movingStrip a c s I) w t := by
  refine h.orderedAt hd hL (movingStrip_closed _ _ _ hI) (fun _ _ h => h.1) h₀ ?_ t
  intro x y u hu hx hy hxy hp hn
  have lo : ∃ z ∈ I, z < x - (s + c * u) := by
    by_contra! he
    exact hp.not_ge (left x u hu ⟨hx.2, fun z hz => he z hz⟩)
  have up : ∃ z ∈ I, y - (s + c * u) < z := by
    by_contra! he
    exact hn.not_ge (right y u hu ⟨hy.2, fun z hz => he z hz⟩)
  obtain ⟨l, hl, lt⟩ := lo
  obtain ⟨r, hr, gt⟩ := up
  have xy := sub_lt_sub_right hxy (s + c * u)
  exact ⟨movingStrip_mem_nhds hu (mem_of_superset (Icc_mem_nhds lt (xy.trans gt))
    (hi.out hl hr)), movingStrip_mem_nhds hu (mem_of_superset (Icc_mem_nhds (lt.trans xy) gt)
      (hi.out hl hr))⟩

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
