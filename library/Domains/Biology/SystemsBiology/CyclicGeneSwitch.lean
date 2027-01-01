/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Domains.Biology.Ecology.ConsumerResourceInvasion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import MathlibExt.Analysis.Calculus.ContDiffGermExtension
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.LinearAlgebra.Matrix.HurwitzUnstable

/-!
# Inverse square roots of slopes in cyclic feedback

A signed weight treats convex and concave functions together. We compare its derivative
at two points using the mean value theorem, without assuming a strict sign for the second
derivative of a strictly convex function.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace Biology.CyclicGeneSwitch

/-- The reciprocal square root of the absolute derivative on the nonnegative half-line,
using the right derivative at zero. At a vanishing derivative the convention $0^{-1}=0$
applies. The criteria below require every derivative to be nonzero.

Source: J. Guilberteau, C. Pouchol, N. Pouradier Duteil, *Monostability and bistability of
biological switches*, arXiv:2104.04227 (2021): Section 3.2 (definition of $\gamma^{1/2}$-convex
functions), Section 3.3, subsection "An extension to cyclic $n$-dimensional ODEs", Proposition 8.
<https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology
83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>. (not read; unverified) -/
def weight (f : ℝ → ℝ) (x : ℝ) : ℝ := (Real.sqrt |derivWithin f (Ici 0) x|)⁻¹

private structure Regular (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici 0)
  smooth : ContDiffOn ℝ 3 f (Ioi 0)
  maps : MapsTo f (Ici 0) (Ici 0)
  order : MonotoneOn f (Ici 0) ∨ AntitoneOn f (Ici 0)
  ne : ∀ x ∈ Ioi (0 : ℝ), deriv f x ≠ 0

variable {f g : ℝ → ℝ} {x y : ℝ}

-- Differentiate the locally constant sign of the derivative in the form w² f'.
private lemma first_derivative {p : ℝ → ℝ} {q : ℝ} (hp : HasDerivAt p q x) (hn : p x ≠ 0) :
    let w := fun t => (Real.sqrt |p t|)⁻¹
    HasDerivAt w (-(w x * q) / (2 * p x)) x := by
  intro w
  have ha := abs_pos.mpr hn
  have hw : 0 < w x := inv_pos.mpr (Real.sqrt_pos_of_pos ha)
  have hd : DifferentiableAt ℝ w x :=
    ((hp.differentiableAt.abs hn).sqrt ha.ne').inv (Real.sqrt_pos_of_pos ha).ne'
  have hloc : ∃ c : ℝ, (fun t => w t ^ 2 * p t) =ᶠ[𝓝 x] fun _ => c := by
    rcases hn.lt_or_gt with h | h
    · refine ⟨-1, ?_⟩
      filter_upwards [hp.continuousAt.eventually (gt_mem_nhds h)] with t ht
      change (Real.sqrt |p t|)⁻¹ ^ 2 * p t = -1
      rw [inv_pow, Real.sq_sqrt (abs_nonneg _), abs_of_neg ht, inv_neg,
        neg_mul, inv_mul_cancel₀ ht.ne]
    · refine ⟨1, ?_⟩
      filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h)] with t ht
      change (Real.sqrt |p t|)⁻¹ ^ 2 * p t = 1
      rw [inv_pow, Real.sq_sqrt (abs_nonneg _), abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  obtain ⟨c, hc⟩ := hloc
  have he := ((hd.hasDerivAt.pow 2).fun_mul hp).unique
    ((hasDerivAt_const x c).congr_of_eventuallyEq hc)
  refine hd.hasDerivAt.congr_deriv ?_
  apply (eq_div_iff (mul_ne_zero two_ne_zero hn)).mpr
  apply mul_left_cancel₀ hw.ne'
  norm_num at he
  linarith

/-- For a $C^3$ real function on the nonnegative half-line with nonzero derivative, the
reciprocal square root of the absolute derivative is convex if and only if
$f'f'''\le\tfrac32(f'')^2$ everywhere, using right derivatives at zero.

Source: J. Guilberteau, C. Pouchol, N. Pouradier Duteil, *Monostability and bistability of
biological switches*, arXiv:2104.04227 (2021): Section 3.2 (definition of $\gamma^{1/2}$-convex
functions), Section 3.3, subsection "An extension to cyclic $n$-dimensional ODEs", Proposition 8.
<https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology
83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>. (not read; unverified) -/
theorem weight_convex_iff (hc : ContDiffOn ℝ 3 f (Ici 0))
    (hd : ∀ t ∈ Ici (0 : ℝ), 0 < |derivWithin f (Ici 0) t|) :
    let p := derivWithin f (Ici 0)
    let q := derivWithin p (Ici 0)
    let r := derivWithin q (Ici 0)
    ConvexOn ℝ (Ici 0) (weight f) ↔ ∀ t ∈ Ici (0 : ℝ), p t * r t ≤ 3 / 2 * (q t) ^ 2 := by
  intro p q r
  have hp : ContDiffOn ℝ 2 p (Ici 0) := hc.derivWithin (uniqueDiffOn_Ici _) (by norm_num)
  have hq : ContDiffOn ℝ 1 q (Ici 0) := hp.derivWithin (uniqueDiffOn_Ici _) (by norm_num)
  have hr : ContDiffOn ℝ 0 r (Ici 0) := hq.derivWithin (uniqueDiffOn_Ici _) (by norm_num)
  have hn (t : ℝ) (ht : 0 ≤ t) : p t ≠ 0 := abs_pos.mp (hd t ht)
  have hw : ContinuousOn (weight f) (Ici 0) :=
    hp.continuousOn.abs.sqrt.inv₀ fun t ht => (Real.sqrt_pos_of_pos (hd t ht)).ne'
  have dp (t : ℝ) (ht : 0 < t) : HasDerivAt p (q t) t :=
    ((hp.differentiableOn (by norm_num) t ht.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht)
  have dw (t : ℝ) (ht : 0 < t) :
      HasDerivAt (weight f) (-(weight f t * q t) / (2 * p t)) t :=
    first_derivative (dp t ht) (hn t ht.le)
  have dd (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv (weight f))
      (weight f t * (3 * q t ^ 2 - 2 * p t * r t) / (4 * p t ^ 2)) t := by
    have dq : HasDerivAt q (r t) t :=
      ((hq.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht)
    have hn' := hn t ht.le
    have he := ((dw t ht).fun_mul dq).neg.fun_div ((dp t ht).const_mul 2)
      (mul_ne_zero two_ne_zero hn')
    refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with z hz using (dw z hz).deriv
    · simp only [Pi.neg_apply]
      field_simp
      ring
  have iff (t : ℝ) (ht : 0 < t) : 0 ≤ deriv (deriv (weight f)) t ↔
      p t * r t ≤ 3 / 2 * q t ^ 2 := by
    have hp' : 0 < weight f t := inv_pos.mpr (Real.sqrt_pos_of_pos (hd t ht.le))
    rw [(dd t ht).deriv, le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
      (sq_pos_of_ne_zero (hn t ht.le))), zero_mul, mul_nonneg_iff_of_pos_left hp']
    constructor <;> intro h <;> linarith
  constructor
  · intro h t ht
    have hm := (h.subset Ioi_subset_Ici_self (convex_Ioi _)).monotoneOn_deriv
      fun z hz => (dw z hz).differentiableAt
    have hlim : Tendsto (fun z => 3 / 2 * q z ^ 2 - p z * r z) (𝓝[>] t)
        (𝓝 (3 / 2 * q t ^ 2 - p t * r t)) := by
      exact ((continuousOn_const.mul (hq.continuousOn.pow 2)).sub
        (hp.continuousOn.mul hr.continuousOn) t ht).mono (fun _ hz => ht.trans (le_of_lt hz))
    apply sub_nonneg.mp
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' := lt_of_le_of_lt ht hz
    apply sub_nonneg.mpr
    apply (iff z hz').mp
    rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hz')]
    exact hm.derivWithin_nonneg
  · intro h
    apply convexOn_of_deriv2_nonneg (convex_Ici _) hw <;> rw [interior_Ici]
    · exact fun z hz => (dw z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz => (dd z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz => (iff z hz).mpr (h z (le_of_lt hz))

private lemma Regular.diff (h : Regular f) (hx : 0 < x) : DifferentiableAt ℝ f x :=
  (h.smooth.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)

private lemma Regular.oriented (h : Regular f) :
    (StrictMonoOn f (Ici 0) ∧ ∀ x > 0, 0 < deriv f x) ∨
    (StrictAntiOn f (Ici 0) ∧ ∀ x > 0, deriv f x < 0) := by
  rcases h.order with hm | hm
  · have hd (x : ℝ) (hx : 0 < x) : 0 < deriv f x := by
      refine lt_of_le_of_ne ?_ (h.ne x hx).symm
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
      exact hm.derivWithin_nonneg
    exact .inl ⟨strictMonoOn_of_deriv_pos (convex_Ici _) h.cont (by rwa [interior_Ici]), hd⟩
  · have hd (x : ℝ) (hx : 0 < x) : deriv f x < 0 := by
      refine lt_of_le_of_ne ?_ (h.ne x hx)
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
      exact hm.derivWithin_nonpos
    exact .inr ⟨strictAntiOn_of_deriv_neg (convex_Ici _) h.cont (by rwa [interior_Ici]), hd⟩

private lemma Regular.pos (h : Regular f) (hx : 0 < x) : 0 < f x := by
  rcases h.oriented with ⟨hm, -⟩ | ⟨hm, -⟩
  · exact lt_of_le_of_lt (h.maps (show (0 : ℝ) ∈ Ici 0 from le_rfl)) (hm le_rfl hx.le hx)
  · have hy : x < x + 1 := by linarith
    exact lt_of_le_of_lt (h.maps (hx.trans hy).le) (hm hx.le (hx.trans hy).le hy)

private lemma Regular.comp (hf : Regular f) (hg : Regular g) : Regular (f ∘ g) := by
  refine ⟨hf.cont.comp hg.cont hg.maps, hf.smooth.comp hg.smooth (fun _ ht => hg.pos ht),
    hf.maps.comp hg.maps, ?_, ?_⟩
  · rcases hf.order with h | h <;> rcases hg.order with k | k
    · exact .inl fun _ hx _ hy hxy => h (hg.maps hx) (hg.maps hy) (k hx hy hxy)
    · exact .inr fun _ hx _ hy hxy => h (hg.maps hy) (hg.maps hx) (k hx hy hxy)
    · exact .inr fun _ hx _ hy hxy => h (hg.maps hx) (hg.maps hy) (k hx hy hxy)
    · exact .inl fun _ hx _ hy hxy => h (hg.maps hy) (hg.maps hx) (k hx hy hxy)
  · intro t ht
    rw [deriv_comp t (hf.diff (hg.pos ht)) (hg.diff ht)]
    exact mul_ne_zero (hf.ne _ (hg.pos ht)) (hg.ne _ ht)

private lemma weight_eq (f : ℝ → ℝ) (hx : 0 < x) : weight f x = (Real.sqrt |deriv f x|)⁻¹ := by
  rw [weight, derivWithin_of_mem_nhds (Ici_mem_nhds hx)]

private lemma Regular.wp (hf : Regular f) (hx : 0 < x) : 0 < weight f x := by
  rw [weight_eq f hx]
  exact inv_pos.mpr (Real.sqrt_pos_of_pos (abs_pos.mpr (hf.ne _ hx)))

private lemma Regular.wd (hf : Regular f) (hx : 0 < x) : DifferentiableAt ℝ (weight f) x := by
  have hd : ContDiffAt ℝ 1 (deriv f) x :=
    (hf.smooth.contDiffAt (Ioi_mem_nhds hx)).derivWithin (by norm_num)
  have ha := (hd.differentiableAt one_ne_zero).abs (hf.ne _ hx)
  have hp := abs_pos.mpr (hf.ne _ hx)
  have h := (ha.sqrt hp.ne').inv (Real.sqrt_pos_of_pos hp).ne'
  exact h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with z hz using weight_eq f hz)

private def flux (g : ℝ → ℝ) (t : ℝ) := weight g t * deriv g t

private lemma flux_deriv (hg : Regular g) (hx : 0 < x) :
    HasDerivAt (flux g) (-(deriv (weight g) x) * deriv g x) x := by
  have hd : ContDiffAt ℝ 1 (deriv g) x :=
    (hg.smooth.contDiffAt (Ioi_mem_nhds hx)).derivWithin (by norm_num)
  have hp := (hd.differentiableAt one_ne_zero).hasDerivAt
  have hn := hg.ne _ hx
  have e : weight g =ᶠ[𝓝 x] fun t => (Real.sqrt |deriv g t|)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using weight_eq g ht
  have he := (first_derivative hp hn).congr_of_eventuallyEq e
  refine (he.fun_mul hp).congr_deriv ?_
  rw [he.deriv, weight_eq _ hx]
  field_simp
  ring

private lemma flux_change (hg : Regular g) (hx : 0 < x) (hxy : x < y) :
    ∃ t ∈ Ioo x y, flux g y - flux g x = -(deriv (weight g) t) * (g y - g x) := by
  obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (flux g)
    (fun z => -(deriv (weight g) z) * deriv g z) hxy
    (fun z hz => (flux_deriv hg (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => flux_deriv hg (hx.trans hz.1)) g (deriv g)
    (hg.cont.mono fun _ hz => hx.le.trans hz.1) (fun z hz => (hg.diff (hx.trans hz.1)).hasDerivAt)
  refine ⟨t, ht, mul_right_cancel₀ (hg.ne t (hx.trans ht.1)) ?_⟩
  rw [← he]
  ring

private def signed (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := d * weight f x

private lemma Regular.sd (hf : Regular f) (d : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ (signed d f) x := (hf.wd hx).const_mul d

private lemma signed_deriv (hf : Regular f) (d : ℝ) (hx : 0 < x) :
    deriv (signed d f) x = d * deriv (weight f) x := deriv_const_mul d (hf.wd hx)

private lemma comp_deriv (hf : Regular f) (hg : Regular g) (d : ℝ) (hx : 0 < x) :
    deriv (signed d (f ∘ g)) x = deriv (signed d g) x * weight f (g x) +
      flux g x * deriv (signed d f) (g x) := by
  have e : signed d (f ∘ g) =ᶠ[𝓝 x] fun t => signed d g t * (weight f ∘ g) t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp only [Function.comp_apply, signed, weight_eq _ ht, weight_eq _ (hg.pos ht),
      deriv_comp t (hf.diff (hg.pos ht)) (hg.diff ht), abs_mul, Real.sqrt_mul (abs_nonneg _),
      mul_inv_rev, mul_assoc]
  rw [e.deriv_eq, deriv_fun_mul (hg.sd d hx) ((hf.wd (hg.pos hx)).comp x (hg.diff hx)),
    deriv_comp x (hf.wd (hg.pos hx)) (hg.diff hx), signed_deriv hf d (hg.pos hx),
    Function.comp_apply]
  unfold flux signed
  ring

private lemma outer_terms (hf : Regular f) (hg : Regular g) {d : ℝ}
    (hu : ConvexOn ℝ (Ioi 0) (signed d f)) (hx : 0 < x) (hxy : x < y) :
    let u := signed d f
    let m := slope u (g x) (g y)
    let b := flux g y * (deriv u (g y) - m) + flux g x * (m - deriv u (g x))
    g x ≠ g y ∧ 0 ≤ b ∧ (StrictConvexOn ℝ (Ioi 0) u → 0 < b) := by
  intro u m b
  have hy := hx.trans hxy
  have hx' := hg.pos hx
  have hy' := hg.pos hy
  have dx := hf.sd d hx'
  have dy := hf.sd d hy'
  rcases hg.oriented with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h := k hx.le hy.le hxy
    have py := mul_pos (hg.wp hy) (hk _ hy)
    have px := mul_pos (hg.wp hx) (hk _ hx)
    have nb := mul_nonneg px.le (sub_nonneg.mpr (hu.deriv_le_slope hx' hy' h dx))
    exact ⟨h.ne, add_nonneg (mul_nonneg py.le (sub_nonneg.mpr (hu.slope_le_deriv hx' hy' h dy))) nb,
      fun hs => add_pos_of_pos_of_nonneg (mul_pos py
        (sub_pos.mpr (hs.slope_lt_deriv hx' hy' h dy))) nb⟩
  · have h := k hx.le hy.le hxy
    have py := mul_neg_of_pos_of_neg (hg.wp hy) (hk _ hy)
    have px := mul_neg_of_pos_of_neg (hg.wp hx) (hk _ hx)
    have hm : m = slope u (g y) (g x) := slope_comm _ _ _
    unfold b
    rw [hm]
    have nb := mul_nonneg_of_nonpos_of_nonpos px.le
      (sub_nonpos.mpr (hu.slope_le_deriv hy' hx' h dx))
    exact ⟨h.ne', add_nonneg (mul_nonneg_of_nonpos_of_nonpos py.le
      (sub_nonpos.mpr (hu.deriv_le_slope hy' hx' h dy))) nb,
      fun hs => add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg py
        (sub_neg.mpr (hs.deriv_lt_slope hy' hx' h dy))) nb⟩

-- Apply Cauchy's mean value theorem to the inner function and its weighted derivative.
-- The two contributions from the outer secant then have the same sign, even if the
-- inner function reverses the order of the endpoints.
private lemma derivative_order (hf : Regular f) (hg : Regular g) {d : ℝ}
    (hu : ConvexOn ℝ (Ioi 0) (signed d f)) (hv : ConvexOn ℝ (Ioi 0) (signed d g))
    (hx : 0 < x) (hxy : x < y) :
    let D := deriv (signed d (f ∘ g))
    D x ≤ D y ∧ (StrictConvexOn ℝ (Ioi 0) (signed d f) ∨
      StrictConvexOn ℝ (Ioi 0) (signed d g) → D x < D y) := by
  intro D
  obtain ⟨t, ht, eq⟩ := flux_change hg hx hxy
  obtain ⟨hne, hb, hb'⟩ := outer_terms hf hg hu hx hxy
  let m := slope (signed d f) (g x) (g y)
  have hy := hx.trans hxy
  have ht' := hx.trans ht.1
  let v := deriv (signed d g)
  have ds : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (signed d g) z := fun _ hz => hg.sd d hz
  have hm := hv.monotoneOn_deriv ds
  have ha := mul_nonneg (hf.wp (hg.pos hy)).le (sub_nonneg.mpr (hm ht' hy ht.2.le))
  have hc := mul_nonneg (hf.wp (hg.pos hx)).le (sub_nonneg.mpr (hm hx ht' ht.1.le))
  have diff : D y - D x = weight f (g y) * (v y - v t) + weight f (g x) * (v t - v x) +
      (flux g y * (deriv (signed d f) (g y) - m) + flux g x * (m - deriv (signed d f) (g x))) := by
    have he : m * (g y - g x) = d * weight f (g y) - d * weight f (g x) := by
      unfold m
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
      rfl
    have key : (flux g y - flux g x) * m = -v t * (weight f (g y) - weight f (g x)) := by
      rw [eq, show v t = d * deriv (weight g) t from signed_deriv hg d ht']
      linear_combination -deriv (weight g) t * he
    unfold D v
    rw [comp_deriv hf hg d hy, comp_deriv hf hg d hx]
    unfold v at key
    linear_combination key
  refine ⟨sub_nonneg.mp (diff.symm ▸ add_nonneg (add_nonneg ha hc) hb), ?_⟩
  intro h
  apply sub_pos.mp
  rw [diff]
  rcases h with hu' | hv'
  · exact add_pos_of_nonneg_of_pos (add_nonneg ha hc) (hb' hu')
  · have hlt := hv'.strictMonoOn_deriv ds ht' hy ht.2
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (hf.wp (hg.pos hy)) (sub_pos.mpr hlt)) hc) hb

private lemma comp_weight (hf : Regular f) (hg : Regular g) {d : ℝ}
    (hu : ConvexOn ℝ (Ioi 0) (signed d f)) (hv : ConvexOn ℝ (Ioi 0) (signed d g)) :
    ConvexOn ℝ (Ioi 0) (signed d (f ∘ g)) ∧
      (StrictConvexOn ℝ (Ioi 0) (signed d f) ∨ StrictConvexOn ℝ (Ioi 0) (signed d g) →
        StrictConvexOn ℝ (Ioi 0) (signed d (f ∘ g))) := by
  have hd : DifferentiableOn ℝ (signed d (f ∘ g)) (Ioi 0) := fun _ hx =>
    ((hf.comp hg).sd d hx).differentiableWithinAt
  constructor
  · apply MonotoneOn.convexOn_of_deriv (convex_Ioi _) hd.continuousOn (hd.mono interior_subset)
    intro a ha b _ hab
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    exact (derivative_order hf hg hu hv (interior_subset ha) h).1
  · intro hs
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) hd.continuousOn
    exact fun _ ha _ _ h => (derivative_order hf hg hu hv (interior_subset ha) h).2 hs

/-- Starting at the last coordinate, apply the first $k$ functions in order, beginning
with $f_0$. With $k$ functions in a loop this is the return map for the last coordinate.

Source: J. Guilberteau, C. Pouchol, N. Pouradier Duteil, *Monostability and bistability of
biological switches*, arXiv:2104.04227 (2021): Section 3.2 (definition of $\gamma^{1/2}$-convex
functions), Section 3.3, subsection "An extension to cyclic $n$-dimensional ODEs", Proposition 8.
<https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology
83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>. (not read; unverified) -/
def cascade (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => F k ∘ cascade F k

private lemma regular_id : Regular id := by
  refine ⟨continuousOn_id, contDiffOn_id, mapsTo_id _, .inl monotoneOn_id, ?_⟩
  simp

variable {F : ℕ → ℝ → ℝ} {n : ℕ}

private lemma regular_cascade (hr : ∀ i < n, Regular (F i)) : Regular (cascade F n) := by
  induction n with
  | zero => exact regular_id
  | succ k ih => exact (hr k k.lt_succ_self).comp (ih fun i h => hr i (Nat.lt_succ_of_lt h))

private lemma cascade_weight {d : ℝ} (hr : ∀ i < n, Regular (F i))
    (hc : ∀ i < n, ConvexOn ℝ (Ioi 0) (signed d (F i))) :
    ConvexOn ℝ (Ioi 0) (signed d (cascade F n)) ∧
      ((∃ i < n, StrictConvexOn ℝ (Ioi 0) (signed d (F i))) →
        StrictConvexOn ℝ (Ioi 0) (signed d (cascade F n))) := by
  induction n with
  | zero =>
    refine ⟨(convexOn_const d (convex_Ioi _)).congr ?_, by simp⟩
    intro t ht
    simp [signed, cascade, weight_eq _ ht]
  | succ k ih =>
    have hr' := fun i (h : i < k) => hr i (Nat.lt_succ_of_lt h)
    obtain ⟨h, h'⟩ := ih hr' fun i hi => hc i (Nat.lt_succ_of_lt hi)
    obtain ⟨h₀, h₁⟩ := comp_weight (hr k k.lt_succ_self) (regular_cascade hr')
      (hc k k.lt_succ_self) h
    refine ⟨h₀, ?_⟩
    rintro ⟨i, hi, hs⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | he
    · exact h₁ (.inl hs)
    · exact h₁ (.inr (h' ⟨i, he, hs⟩))

private lemma between_fixed (hf : Regular f) (hx : 0 ≤ x) (hxy : x < y)
    (ex : f x = x) (ey : f y = y) : ∃ c ∈ Ioo x y, weight f c = 1 := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hxy (hf.cont.mono fun _ h => hx.trans h.1)
    (fun _ h => (hf.diff (hx.trans_lt h.1)).differentiableWithinAt)
  rw [ey, ex, div_self (sub_ne_zero.mpr hxy.ne')] at he
  exact ⟨c, hc, by simp [weight_eq f (hx.trans_lt hc.1), he]⟩

private lemma below_one {a b c : ℝ} (h : StrictConvexOn ℝ (Ioi 0) f)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (ea : f a = 1) (ec : f c = 1) : f b < 1 := by
  have hseg : b ∈ openSegment ℝ a c := by rw [openSegment_eq_Ioo (hab.trans hbc)]; exact ⟨hab, hbc⟩
  simpa only [ea, ec, max_self] using h.lt_on_openSegment ha ((ha.trans hab).trans hbc)
    (hab.trans hbc).ne hseg

private lemma middle_gain {z : ℝ} (hf : Regular f) (h : StrictConvexOn ℝ (Ioi 0) (weight f))
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (ex : f x = x) (ey : f y = y) (ez : f z = z) :
    1 < deriv f y := by
  have hy := hx.trans_lt hxy
  obtain ⟨p, hp, ep⟩ := between_fixed hf hx hxy ex ey
  obtain ⟨q, hq, eq⟩ := between_fixed hf hy.le hyz ey ez
  have hw := below_one h (hx.trans_lt hp.1) hp.2 hq.1 ep eq
  rcases hf.oriented with ⟨-, hd⟩ | ⟨hm, -⟩
  · rw [weight_eq f hy, abs_of_pos (hd y hy), inv_lt_one₀ (Real.sqrt_pos_of_pos (hd y hy))] at hw
    exact (Real.sqrt_lt_sqrt_iff zero_le_one).mp (by simpa using hw)
  · have hlt := hm hx hy.le hxy
    rw [ex, ey] at hlt
    exact (hxy.not_ge hlt.le).elim

private lemma ordered_subset {s : Set ℝ} {k : ℕ} (h : (k : ℕ∞) ≤ s.encard) :
    ∃ e : Fin k ↪o ℝ, ∀ i, e i ∈ s := by
  obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq h
  have hfin := finite_of_encard_eq_coe ht
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_inj] at ht
  exact ⟨hfin.toFinset.orderEmbOfFin ht, fun i => hts (hfin.mem_toFinset.mp
    (hfin.toFinset.orderEmbOfFin_mem ht i))⟩

private lemma fixed_count (hf : Regular f) (h : StrictConvexOn ℝ (Ioi 0) (weight f)) :
    {z ∈ Ici (0 : ℝ) | f z = z}.encard ≤ 3 := by
  by_contra! hh
  obtain ⟨e, he⟩ := ordered_subset (k := 4) (s := {z ∈ Ici (0 : ℝ) | f z = z})
    (by norm_cast; exact_mod_cast Order.add_one_le_of_lt hh)
  have aux (i j : Fin 4) (hij : i < j) :=
    between_fixed hf (he i).1 (e.strictMono hij) (he i).2 (he j).2
  obtain ⟨p, hp, ep⟩ := aux 0 1 (by decide)
  obtain ⟨q, hq, eq⟩ := aux 1 2 (by decide)
  obtain ⟨r, hr, er⟩ := aux 2 3 (by decide)
  have hlt := below_one h (lt_of_le_of_lt (he 0).1 hp.1) (hp.2.trans hq.1) (hq.2.trans hr.1) ep er
  exact hlt.ne eq

private lemma weight_increasing (hf : Regular f) (h : StrictConcaveOn ℝ (Ioi 0) (weight f)) :
    StrictMonoOn (weight f) (Ioi 0) := by
  have nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ deriv (weight f) t := by
    by_contra! hn
    let u := t + weight f t / (-deriv (weight f) t)
    have htu : t < u := lt_add_of_pos_right _ (div_pos (hf.wp ht) (neg_pos.mpr hn))
    have hl := h.slope_lt_deriv ht (ht.trans htu) htu (hf.wd ht)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htu)] at hl
    have he : deriv (weight f) t * (u - t) = -weight f t := by
      unfold u
      rw [add_sub_cancel_left]
      field_simp [hn.ne]
    linarith [hf.wp (ht.trans htu)]
  intro a ha b hb hab
  have hs := h.deriv_lt_slope ha hb hab (hf.wd hb)
  rw [slope_def_field] at hs
  have he := (lt_div_iff₀ (sub_pos.mpr hab)).mp ((nonneg b hb).trans_lt hs)
  linarith

private lemma fixed_unique (hf : Regular f) (h : StrictConcaveOn ℝ (Ioi 0) (weight f))
    (hzero : 0 < f 0) : {z ∈ Ici (0 : ℝ) | f z = z}.encard ≤ 1 := by
  have aux {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (ea : f a = a) (eb : f b = b) : False := by
    have ha' : 0 < a := ha.lt_of_ne fun he => hzero.ne' (he ▸ ea : f 0 = 0)
    obtain ⟨p, hp, ep⟩ := exists_deriv_eq_slope f ha'
      (hf.cont.mono Icc_subset_Ici_self) (fun _ ht => (hf.diff ht.1).differentiableWithinAt)
    obtain ⟨q, hq, eq⟩ := between_fixed hf ha hab ea eb
    have hw := weight_increasing hf h hp.1 (ha'.trans hq.1) (hp.2.trans hq.1)
    rcases hf.oriented with ⟨-, hd⟩ | ⟨hm, -⟩
    · have hp' := hd p hp.1
      rw [weight_eq f hp.1, abs_of_pos hp', eq, inv_lt_one₀ (Real.sqrt_pos_of_pos hp')] at hw
      have hlt : 1 < deriv f p := (Real.sqrt_lt_sqrt_iff zero_le_one).mp (by simpa using hw)
      rw [ep, ea, sub_zero, lt_div_iff₀ ha'] at hlt
      linarith
    · have hlt := hm ha (ha.trans hab.le) hab
      rw [ea, eb] at hlt
      exact hab.not_ge hlt.le
  apply encard_le_one_iff.mpr
  rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
  exact le_antisymm (le_of_not_gt fun hba => aux hb hba eb ea)
    (le_of_not_gt fun hab => aux ha hab ea eb)

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLyapunovStableOn)

/-- The vector field for a cyclic system with $n+1$ coordinates, numbered from zero. Each
coordinate has unit decay and input from the preceding coordinate, with the last feeding
the first. Only the first $n+1$ functions are used. Clipping the input at zero extends the
system from the nonnegative orthant without using values of the regulators at negative inputs.

Source: J. Guilberteau, C. Pouchol, N. Pouradier Duteil, *Monostability and bistability of
biological switches*, arXiv:2104.04227 (2021): Section 3.2 (definition of $\gamma^{1/2}$-convex
functions), Section 3.3, subsection "An extension to cyclic $n$-dimensional ODEs", Proposition 8.
<https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology
83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>. (not read; unverified) -/
def field (F : ℕ → ℝ → ℝ) (n : ℕ) (q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  F i.val (max 0 (q (Fin.cases (Fin.last n) Fin.castSucc i))) - q i

private abbrev prev (i : Fin (n + 1)) : Fin (n + 1) := Fin.cases (Fin.last n) Fin.castSucc i

private def profile (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) (i : Fin (n + 1)) :=
  cascade F (i.val + 1) x

private lemma profile_prev (h : cascade F (n + 1) x = x) (i : Fin (n + 1)) :
    profile F n x (prev i) = cascade F i.val x := by
  cases i using Fin.cases with
  | zero => exact h
  | succ i => rfl

private lemma profile_eq {q : Fin (n + 1) → ℝ} (hq : 0 ≤ q) (he : field F n q = 0) :
    q = profile F n (q (Fin.last n)) := by
  have h (i : Fin (n + 1)) : q i = F i.val (q (prev i)) := by
    have e : F i.val (max 0 (q (prev i))) - q i = 0 := congrFun he i
    rw [max_eq_right (show 0 ≤ q (prev i) from hq (prev i))] at e
    exact (sub_eq_zero.mp e).symm
  funext i
  induction i using Fin.induction with
  | zero => exact h 0
  | succ i ih =>
    rw [h i.succ]
    exact congrArg (F i.succ.val) ih

private lemma regular_prefix (hr : ∀ i < n + 1, Regular (F i)) {k : ℕ} (h : k ≤ n + 1) :
    Regular (cascade F k) := regular_cascade fun i hi => hr i (hi.trans_le h)

private lemma correspondence (hr : ∀ i < n + 1, Regular (F i)) :
    BijOn (fun q : Fin (n + 1) → ℝ => q (Fin.last n)) {q ∈ Ici 0 | field F n q = 0}
      {x ∈ Ici (0 : ℝ) | cascade F (n + 1) x = x} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨hq, he⟩
    exact ⟨hq (Fin.last n), (congrFun (profile_eq hq he) (Fin.last n)).symm⟩
  · rintro q ⟨hq, he⟩ r ⟨hr', he'⟩ h
    exact (profile_eq hq he).trans ((congrArg (profile F n) h).trans (profile_eq hr' he').symm)
  · rintro z ⟨hz, he⟩
    refine ⟨profile F n z, ⟨?_, ?_⟩, he⟩
    · exact fun i => (regular_prefix hr (Nat.succ_le_of_lt i.isLt)).maps hz
    · funext i
      change F i.val (max 0 (profile F n z (prev i))) - cascade F (i.val + 1) z = 0
      rw [profile_prev he, max_eq_right ((regular_prefix hr i.isLt.le).maps hz)]
      exact sub_self _

-- Restrict an escaping segment to the first sphere it meets inside the agreement region.
private lemma unstable_of_extension {J : Type*} [Fintype J] [DecidableEq J]
    {q : J → ℝ} {H G : (J → ℝ) → J → ℝ} {A : Matrix J J ℝ}
    (hp : ∀ i, 0 < q i) (hH : H q = 0) (hG : ContDiff ℝ 1 G) (he : G =ᶠ[𝓝 q] H)
    (hd : HasFDerivAt G A.toLin'.toContinuousLinearMap q) (hu : A.IsHurwitzUnstable) :
    ¬IsLyapunovStableOn H (Ici 0) q := by
  have hn : ∀ᶠ w : J → ℝ in 𝓝 q, 0 ≤ w := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (hp i))).mono
      (fun _ h => le_of_lt h)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (he.and hn)
  obtain ⟨b, hb, esc⟩ :=
    MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt
      (he.self_of_nhds.trans hH) hG hd hu
  let ε := min b r
  have hε : 0 < ε := lt_min hb hr
  intro stable
  obtain ⟨δ, hδ, stay⟩ := stable ε hε
  obtain ⟨p, hnear, T, hT, u, hu0, du, hfar⟩ := esc (min δ ε) (lt_min hδ hε)
  rw [← hu0] at hnear
  obtain ⟨hδ', hε'⟩ := lt_min_iff.mp hnear
  have hc : ContinuousOn (fun t => ‖u t - q‖) (Icc 0 T) := fun t ht =>
    ((du t ht).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  let S := {t ∈ Icc 0 T | ε ≤ ‖u t - q‖}
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, (min_le_left b r).trans hfar⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hclosed.csInf_mem hne hbdd
  have hpos : 0 < sInf S := h₀.lt_of_ne fun h => hε'.not_ge (h.symm ▸ h₂)
  have hbefore (t : ℝ) (ht : t ∈ Ico 0 (sInf S)) : ‖u t - q‖ < ε := by
    by_contra! h
    exact ht.2.not_ge (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans h₁⟩, h⟩)
  have close (t : ℝ) (ht : t ∈ Icc 0 (sInf S)) : u t ∈ Metric.closedBall q r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine le_trans ?_ (min_le_right b r)
    rcases ht.2.eq_or_lt with h | h
    · subst t
      have htend : ContinuousAt (fun t => ‖u t - q‖) (sInf S) :=
        ((du _ ⟨h₀, h₁⟩).continuousAt.sub continuousAt_const).norm
      refine le_of_tendsto (htend.continuousWithinAt (s := Iio (sInf S))) ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with s hs using (hbefore s ⟨hs.1.le, hs.2⟩).le
    · exact (hbefore t ⟨ht.1, h⟩).le
  refine h₂.not_gt (stay _ hpos u ?_ (hball (close 0 ⟨le_rfl, h₀⟩)).2 hδ' _ ⟨h₀, le_rfl⟩)
  intro t ht
  have ht' := du t ⟨ht.1, ht.2.trans h₁⟩
  rw [(hball (close t ht)).1] at ht'
  exact ht'.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt

private lemma gain_unstable (hr : ∀ i < n + 1, Regular (F i)) {q : Fin (n + 1) → ℝ}
    (hq : 0 ≤ q) (he : field F n q = 0) (hx : 0 < q (Fin.last n))
    (hgain : 1 < deriv (cascade F (n + 1)) (q (Fin.last n))) :
    ¬IsLyapunovStableOn (field F n) (Ici 0) q := by
  let z := q (Fin.last n)
  have hprof := profile_eq hq he
  have hfixed : cascade F (n + 1) z = z := (congrFun hprof (Fin.last n)).symm
  have hval (i : Fin (n + 1)) : q (prev i) = cascade F i.val z :=
    (congrFun hprof (prev i)).trans (profile_prev hfixed i)
  have hp (i : Fin (n + 1)) : 0 < q i := by
    rw [congrFun hprof i]
    exact (regular_prefix hr (Nat.succ_le_of_lt i.isLt)).pos hx
  -- Extend only the germs at the strictly positive coordinates of this equilibrium.
  have ext (i : Fin (n + 1)) : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧
      g =ᶠ[𝓝 (q (prev i))] F i.val := by
    have hci : ContDiffOn ℝ 1 (F i.val) (Ioi 0) := (hr i i.isLt).smooth.of_le (by norm_num)
    exact hci.exists_contDiff_eventuallyEq (n := 1) isOpen_Ioi (hp (prev i))
  choose g hg hg' using ext
  let G (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := g i (w (prev i)) - w i
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr fun i =>
    ((hg i).comp (contDiff_apply ℝ (fun _ => ℝ) (prev i))).sub (contDiff_apply ℝ _ i)
  have hnear : G =ᶠ[𝓝 q] field F n := by
    have hh : ∀ᶠ w in 𝓝 q, ∀ i, G w i = field F n w i := by
      apply eventually_all.mpr
      intro i
      have ht : Tendsto (fun w : Fin (n + 1) → ℝ => w (prev i)) (𝓝 q) (𝓝 (q (prev i))) :=
        (continuous_apply _).tendsto _
      filter_upwards [ht.eventually (hg' i), ht.eventually (lt_mem_nhds (hp (prev i)))]
        with w hw hw'
      change g i (w (prev i)) - w i = F i.val (max 0 (w (prev i))) - w i
      rw [max_eq_right hw'.le, hw]
    exact hh.mono fun _ h => funext h
  let D (i : Fin (n + 1)) := deriv (F i.val) (q (prev i))
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.pi fun i =>
    D i • ContinuousLinearMap.proj (prev i) - ContinuousLinearMap.proj i
  have hd : HasFDerivAt G L q := by
    apply hasFDerivAt_pi.mpr
    intro i
    have h : HasDerivAt (g i) (D i) (q (prev i)) :=
      ((hr i i.isLt).diff (hp (prev i))).hasDerivAt.congr_of_eventuallyEq (hg' i)
    exact (h.comp_hasFDerivAt q (hasFDerivAt_apply (prev i) q)).sub (hasFDerivAt_apply i q)
  let A := LinearMap.toMatrix' L.toLinearMap
  have hA : A.toLin' = L.toLinearMap := Matrix.toLin'_toMatrix' _
  refine unstable_of_extension hp he hG hnear (A := A) ?_ ?_
  · rw [hA]
    exact hd
  let d (k : ℕ) := deriv (cascade F k) z
  have hstep (i : Fin (n + 1)) : d (i.val + 1) = D i * d i.val := by
    unfold d D
    rw [hval, cascade, deriv_comp z ((hr i i.isLt).diff ((regular_prefix hr i.isLt.le).pos hx))
      ((regular_prefix hr i.isLt.le).diff hx)]
  let R := d (n + 1) ^ ((↑(n + 1 : ℕ) : ℝ)⁻¹)
  have hR : 1 < R := Real.one_lt_rpow hgain (by positivity)
  have hpow : R ^ (n + 1) = d (n + 1) :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hgain.le) n.succ_ne_zero
  -- Divide the derivative of each prefix by the corresponding power of the loop gain's
  -- positive root. The last entry is one, so the eigenvector closes around the cycle.
  let v (i : Fin (n + 1)) := d (i.val + 1) / R ^ (i.val + 1)
  have hlast : v (Fin.last n) = 1 := by
    change d (n + 1) / R ^ (n + 1) = 1
    rw [hpow, div_self (zero_lt_one.trans hgain).ne']
  have hv (i : Fin (n + 1)) : v (prev i) = d i.val / R ^ i.val := by
    cases i using Fin.cases with
    | zero => simpa only [prev, Fin.cases_zero, Fin.val_zero, d, cascade, deriv_id,
        pow_zero, div_one] using hlast
    | succ i => rfl
  apply Matrix.isHurwitzUnstable_of_pos_mem_spectrum (sub_pos.mpr hR)
  rw [← Matrix.spectrum_toLin', hA, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => one_ne_zero
    (hlast.symm.trans (congrFun h (Fin.last n)))⟩
  funext i
  change D i * v (prev i) - v i = (R - 1) * v i
  rw [hv, sub_mul, one_mul]
  apply congrArg (· - v i)
  unfold v
  rw [hstep, pow_succ]
  have hpos := zero_lt_one.trans hR
  field_simp

private lemma stable_count (hr : ∀ i < n + 1, Regular (F i))
    (hw : StrictConvexOn ℝ (Ioi 0) (weight (cascade F (n + 1)))) :
    {q ∈ Ici 0 | field F n q = 0 ∧ IsLyapunovStableOn (field F n) (Ici 0) q}.encard ≤ 2 := by
  let S := {q ∈ Ici 0 | field F n q = 0 ∧ IsLyapunovStableOn (field F n) (Ici 0) q}
  let last := fun q : Fin (n + 1) → ℝ => q (Fin.last n)
  have hi : InjOn last S := by
    apply (correspondence hr).injOn.mono
    exact fun _ hq => ⟨hq.1, hq.2.1⟩
  change S.encard ≤ 2
  rw [← hi.encard_image]
  by_contra! hh
  obtain ⟨e, he⟩ := ordered_subset (k := 3) (s := last '' S)
    (by norm_cast; exact_mod_cast Order.add_one_le_of_lt hh)
  have h (i : Fin 3) : e i ∈ {z ∈ Ici (0 : ℝ) | cascade F (n + 1) z = z} := by
    obtain ⟨q, hq, heq⟩ := he i
    rw [← heq]
    exact (correspondence hr).mapsTo (show q ∈ _ from ⟨hq.1, hq.2.1⟩)
  have h₀₁ : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h₁₂ : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hg := middle_gain (regular_cascade hr) hw (h 0).1 h₀₁ h₁₂ (h 0).2 (h 1).2 (h 2).2
  obtain ⟨q, ⟨hq, hq', stable⟩, hlast⟩ := he 1
  have hx : 0 < e 1 := lt_of_le_of_lt (h 0).1 h₀₁
  rw [← hlast] at hx hg
  exact gain_unstable hr hq hq' hx hg stable

private theorem cyclic_bounds (n : ℕ) (F : ℕ → ℝ → ℝ)
    (hc : ∀ i < n + 2, ContDiffOn ℝ 3 (F i) (Ici 0))
    (hm : ∀ i < n + 2, MapsTo (F i) (Ici 0) (Ici 0))
    (ho : ∀ i < n + 2, MonotoneOn (F i) (Ici 0) ∨ AntitoneOn (F i) (Ici 0))
    (hd : ∀ i < n + 2, ∀ z ∈ Ici (0 : ℝ), 0 < |derivWithin (F i) (Ici 0) z|) :
    let G := cascade F (n + 2)
    let V := field F (n + 1)
    let eqs := {q ∈ Ici 0 | V q = 0}
    BijOn (fun q => q (Fin.last (n + 1))) eqs {x ∈ Ici 0 | G x = x} ∧
    ((∀ i < n + 2, ConvexOn ℝ (Ici 0) (weight (F i))) →
      (∃ i < n + 2, StrictConvexOn ℝ (Ici 0) (weight (F i))) →
      eqs.encard ≤ 3 ∧ {q ∈ eqs | IsLyapunovStableOn V (Ici 0) q}.encard ≤ 2) ∧
    ((∀ i < n + 2, ConcaveOn ℝ (Ici 0) (weight (F i))) →
      (∃ i < n + 2, StrictConcaveOn ℝ (Ici 0) (weight (F i))) →
      0 < G 0 → eqs.encard ≤ 1 ∧ {q ∈ eqs | IsLyapunovStableOn V (Ici 0) q}.encard ≤ 2) := by
  intro G V eqs
  have hr (i : ℕ) (hi : i < n + 2) : Regular (F i) := by
    refine ⟨(hc i hi).continuousOn, (hc i hi).mono Ioi_subset_Ici_self, hm i hi, ho i hi, ?_⟩
    intro z hz
    have h := hd i hi z (le_of_lt hz)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hz), abs_pos] at h
  have hb := correspondence (n := n + 1) hr
  have hcard : eqs.encard = {z ∈ Ici 0 | G z = z}.encard :=
    hb.injOn.encard_image.symm.trans (congrArg encard hb.image_eq)
  refine ⟨hb, ?_, ?_⟩
  · rintro h ⟨i, hi, hi'⟩
    have one (u : ℝ → ℝ) : signed 1 u = weight u := funext fun _ => one_mul _
    have hw : StrictConvexOn ℝ (Ioi 0) (weight G) := by
      have hs : ∀ i < n + 2, ConvexOn ℝ (Ioi 0) (signed 1 (F i)) := by
        intro j hj
        rw [one]
        exact (h j hj).subset Ioi_subset_Ici_self (convex_Ioi _)
      have hi'' : StrictConvexOn ℝ (Ioi 0) (signed 1 (F i)) := by
        rw [one]
        exact hi'.subset Ioi_subset_Ici_self (convex_Ioi _)
      simpa only [one] using (cascade_weight hr hs).2 ⟨i, hi, hi''⟩
    refine ⟨hcard.trans_le (fixed_count (regular_cascade hr) hw), ?_⟩
    apply le_trans _ (stable_count hr hw)
    exact encard_mono fun _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
  · rintro h ⟨i, hi, hi'⟩ hzero
    have neg (u : ℝ → ℝ) : signed (-1) u = -weight u := funext fun _ => neg_one_mul _
    have hs : ∀ i < n + 2, ConvexOn ℝ (Ioi 0) (signed (-1) (F i)) := by
      intro j hj
      rw [neg]
      exact ((h j hj).subset Ioi_subset_Ici_self (convex_Ioi _)).neg
    have hi'' : StrictConvexOn ℝ (Ioi 0) (signed (-1) (F i)) := by
      rw [neg]
      exact (hi'.subset Ioi_subset_Ici_self (convex_Ioi _)).neg
    have hw : StrictConcaveOn ℝ (Ioi 0) (weight G) := by
      simpa only [neg, neg_neg] using ((cascade_weight hr hs).2 ⟨i, hi, hi''⟩).neg
    have hle := hcard.trans_le (fixed_unique (regular_cascade hr) hw hzero)
    exact ⟨hle, (encard_mono (sep_subset _ _)).trans (hle.trans one_le_two)⟩

/-- Consider $m=n+2$ monotone $C^3$ maps $f_i$ of the nonnegative half-line to itself,
indexed from zero, with nonvanishing derivatives, including the right derivative at zero.
Suppose an even number of these $m$ maps are decreasing. In the cyclic system
$x_i'=f_i(x_{i-1})-x_i$ with indices modulo $m$, projection onto the last coordinate
bijects the nonnegative equilibria with the nonnegative fixed points of
$G=f_{m-1}\circ\cdots\circ f_0$.

If all reciprocal square roots of the absolute derivatives are convex and at least one is
strictly convex, there are at most three equilibria. If all are concave, at least one
strictly so, and $G(0)>0$, there is at most one equilibrium. In either case, if $G'(x)\ne1$
at each nonnegative fixed point, at most two equilibria are Lyapunov stable relative to
nonnegative initial states on finite forward solution segments.

The parity and fixed-point derivative restrictions are retained for the stated criterion.
The proof does not need them: a decreasing return has at most one fixed point, and the
middle of three fixed points in the convex case has derivative strictly above one.
The instability argument uses
`MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt`.

Source: J. Guilberteau, C. Pouchol, N. Pouradier Duteil, *Monostability and bistability of
biological switches*, arXiv:2104.04227 (2021): Section 3.2 (definition of $\gamma^{1/2}$-convex
functions), Section 3.3, subsection "An extension to cyclic $n$-dimensional ODEs", Proposition 8.
<https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology
83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>. (not read; unverified) -/
theorem gamma_half_convexity_criterion_for_cyclic_odes (n : ℕ) (F : ℕ → ℝ → ℝ)
    (hc : ∀ i < n + 2, ContDiffOn ℝ 3 (F i) (Ici 0))
    (hm : ∀ i < n + 2, MapsTo (F i) (Ici 0) (Ici 0))
    (ho : ∀ i < n + 2, MonotoneOn (F i) (Ici 0) ∨ AntitoneOn (F i) (Ici 0))
    (hd : ∀ i < n + 2, ∀ z ∈ Ici (0 : ℝ), 0 < |derivWithin (F i) (Ici 0) z|)
    (_heven : Even {i : Fin (n + 2) | StrictAntiOn (F i.val) (Ici 0)}.ncard) :
    let G := cascade F (n + 2)
    let V := field F (n + 1)
    let eqs := {q ∈ Ici 0 | V q = 0}
    BijOn (fun q => q (Fin.last (n + 1))) eqs {x ∈ Ici 0 | G x = x} ∧
    ((∀ i < n + 2, ConvexOn ℝ (Ici 0) (weight (F i))) →
      (∃ i < n + 2, StrictConvexOn ℝ (Ici 0) (weight (F i))) → eqs.encard ≤ 3 ∧
      ((∀ x ∈ Ici 0, G x = x → derivWithin G (Ici 0) x ≠ 1) →
        {q ∈ eqs | IsLyapunovStableOn V (Ici 0) q}.encard ≤ 2)) ∧
    ((∀ i < n + 2, ConcaveOn ℝ (Ici 0) (weight (F i))) →
      (∃ i < n + 2, StrictConcaveOn ℝ (Ici 0) (weight (F i))) → 0 < G 0 → eqs.encard ≤ 1 ∧
      ((∀ x ∈ Ici 0, G x = x → derivWithin G (Ici 0) x ≠ 1) →
        {q ∈ eqs | IsLyapunovStableOn V (Ici 0) q}.encard ≤ 2)) := by
  obtain ⟨hb, hconv, hconc⟩ := cyclic_bounds n F hc hm ho hd
  exact ⟨hb, fun h s => ⟨(hconv h s).1, fun _ => (hconv h s).2⟩,
    fun h s h0 => ⟨(hconc h s h0).1, fun _ => (hconc h s h0).2⟩⟩

end Biology.CyclicGeneSwitch
