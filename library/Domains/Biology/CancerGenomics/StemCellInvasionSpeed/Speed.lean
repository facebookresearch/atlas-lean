/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Shooting
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.BarrierDissipation

/-!
# The two families of comparison arcs

A shot from rest strictly between one half and one has a finite zero to the left at any
positive speed. At or above the linear speed it stays positive on the right. At positive
speeds below the threshold, exponential conjugation would make a positive tail strictly
concave with curvature bounded away from zero relative to its height. This forces a finite
zero on the right for either type of start.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

variable {P : Law} {c a b x y t : ℝ} {U : Shot P c}

/-- A differentiable real function bounded above on a right half-line cannot have its
derivative bounded below there by a positive constant. This follows from
`MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge` at a level above
the bound. -/
public theorem no_positive_growth {f g : ℝ → ℝ} {a b m : ℝ} (hm : 0 < m)
    (hd : ∀ t, HasDerivAt f (g t) t) (hb : ∀ t ≥ a, f t ≤ b)
    (hg : ∀ t ≥ a, m ≤ g t) : False := by
  have h := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
    (t₀ := a) (L := b + 1) (f := f) (f' := g) hm (fun t _ => hd t) (fun t ht _ => hg t ht.le)
  obtain ⟨t, ht, hle⟩ := ((eventually_ge_atTop a).and h).exists
  exact (lt_add_one b).not_ge (hle.trans (hb t ht))

private theorem weighted {f g : ℝ → ℝ} (k : ℝ) (hd : ∀ t, HasDerivAt f (g t) t)
    (h : ∀ t ∈ Icc x y, 0 ≤ g t + k * f t) (hxy : x ≤ y) :
    Real.exp (k * x) * f x ≤ Real.exp (k * y) * f y := by
  let F := fun z => Real.exp (k * z) * f z
  have hF (z : ℝ) : HasDerivAt F (Real.exp (k * z) * (g z + k * f z)) z := by
    convert (((hasDerivAt_id' z).const_mul k).exp.mul (hd z)) using 1
    ring
  have hm : MonotoneOn F (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ => (hF z).continuousAt.continuousWithinAt)
      (fun z _ => (hF z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(hF z).deriv]
    exact mul_nonneg (Real.exp_pos _).le (h z (interior_subset hz))
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

namespace Shot

/-- A shot starts above the half level and either starts at rest below one or has strictly
positive `p` at height one. -/
@[expose] public def Starts (U : Shot P c) : Prop :=
  1 / 2 < U.u 0 ∧ ((U.u 0 < 1 ∧ U.p 0 = 0) ∨ (U.u 0 = 1 ∧ 0 < U.p 0))

/-- An integrating factor makes the negative spatial derivative nondecreasing. -/
public theorem weighted_p (U : Shot P c) (h : x ≤ y) :
    Real.exp (c / P.d * x) * U.p x ≤ Real.exp (c / P.d * y) * U.p y := by
  apply weighted _ U.dp _ h
  intro z _
  have hd := P.hd
  field_simp
  linarith [P.nonneg (U.u z)]

/-- If `p(0) ≤ b` and `P.r ≤ c b`, then `p(t) ≤ b` for every `t ≥ 0`. -/
public theorem p_upper (h₀ : U.p 0 ≤ b) (hb : P.r ≤ c * b) (ht : 0 ≤ t) : U.p t ≤ b := by
  have hd := P.hd
  have h := weighted (c / P.d) (f := fun z => b - U.p z)
    (g := fun z => -((P.f (U.u z) - c * U.p z) / P.d))
    (fun z => (U.dp z).const_sub b) (fun z _ => by
      field_simp
      linarith [P.le_rate (U.u z)]) ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h₀)).trans h) (Real.exp_pos _))

/-- The derivative of `d p - c u` is the reaction. -/
public theorem flux_deriv (U : Shot P c) (t : ℝ) :
    HasDerivAt (fun z => P.d * U.p z - c * U.u z) (P.f (U.u t)) t := by
  convert ((U.dp t).const_mul P.d).sub ((U.du t).const_mul c) using 1
  have hd := P.hd
  field_simp
  ring

namespace Starts

/-- Under `Starts`, the initial value of `p` is nonnegative. -/
public theorem initial_p (h : U.Starts) : 0 ≤ U.p 0 := h.2.elim (·.2.ge) (·.2.le)

/-- Under `Starts`, the initial height is at most one. -/
public theorem initial_u (h : U.Starts) : U.u 0 ≤ 1 := h.2.elim (·.1.le) (·.1.le)

private theorem not_stationary (h : U.Starts) (hp : U.p t = 0) (hf : P.f (U.u t) = 0) :
    False := by
  have he := Shot.unique (U := U) (V := rest P c (U.u t) hf) (t := t) rfl hp
  have hu : U.u 0 = U.u t := congrArg Prod.fst (congrFun he 0)
  have hp₀ : U.p 0 = 0 := congrArg Prod.snd (congrFun he 0)
  rcases h.2 with h₁ | h₁
  · apply (P.pos (U.u 0) ⟨by linarith [h.1], h₁.1⟩).ne'
    rwa [hu]
  · exact h₁.2.ne' hp₀

/-- Under `Starts`, the negative slope `p` is nonnegative for `t ≥ 0`. -/
public theorem p_nonneg (h : U.Starts) (ht : 0 ≤ t) : 0 ≤ U.p t := by
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le h.initial_p).trans (U.weighted_p ht)) (Real.exp_pos _)

/-- Under `Starts`, the negative slope `p` is strictly positive for `t > 0`. -/
public theorem p_pos (h : U.Starts) (ht : 0 < t) : 0 < U.p t := by
  refine (h.p_nonneg ht.le).lt_of_ne fun he => ?_
  have hm : IsLocalMin U.p t := by
    filter_upwards [Ici_mem_nhds ht] with z hz using he.ge.trans (h.p_nonneg hz)
  have hd := hm.hasDerivAt_eq_zero (U.dp t)
  rw [← he, mul_zero, sub_zero] at hd
  exact h.not_stationary he.symm ((div_eq_zero_iff.mp hd).resolve_right P.hd.ne')

/-- Each shot satisfying `Starts` decreases strictly on the right half-line. -/
public theorem decreasing (h : U.Starts) : StrictAntiOn U.u (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (f := U.u) U.continuous.fst.continuousOn
  intro z hz
  rw [(U.du z).deriv, neg_lt_zero]
  exact h.p_pos (by simpa only [interior_Ici, mem_Ioi] using hz)

/-- Each shot satisfying `Starts` stays at most one on the right half-line. -/
public theorem u_le_one (h : U.Starts) (ht : 0 ≤ t) : U.u t ≤ 1 :=
  (h.decreasing.antitoneOn self_mem_Ici ht ht).trans h.initial_u

/-- A shot satisfying `Starts` with `p(0) = 0` has `p(t) < 0` for `t < 0`. -/
public theorem p_neg (h : U.Starts) (h₀ : U.p 0 = 0) (ht : t < 0) : U.p t < 0 := by
  have le (s : ℝ) (hs : s ≤ 0) : U.p s ≤ 0 := by
    have hw := U.weighted_p hs
    rw [h₀, mul_zero] at hw
    exact nonpos_of_mul_nonpos_right hw (Real.exp_pos _)
  refine (le t ht.le).lt_of_ne fun he => ?_
  have hm : IsLocalMax U.p t := by
    filter_upwards [Iic_mem_nhds ht] with z hz using (le z hz).trans he.ge
  have hd := hm.hasDerivAt_eq_zero (U.dp t)
  rw [he, mul_zero, sub_zero] at hd
  exact h.not_stationary he ((div_eq_zero_iff.mp hd).resolve_right P.hd.ne')

/-- A shot satisfying `Starts` with `p(0) = 0` increases strictly on `(-∞,0]`. -/
public theorem increasing (h : U.Starts) (h₀ : U.p 0 = 0) : StrictMonoOn U.u (Iic 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (f := U.u) U.continuous.fst.continuousOn
  intro z hz
  rw [(U.du z).deriv, neg_pos]
  exact h.p_neg h₀ (by simpa only [interior_Iic, mem_Iio] using hz)

/-- At positive speed, a shot satisfying `Starts` with `p(0) = 0` reaches height zero
at a strictly negative coordinate. -/
public theorem left_zero (h : U.Starts) (hc : 0 < c) (h₀ : U.p 0 = 0) :
    ∃ l < 0, U.u l = 0 := by
  have hpos : 0 < U.u 0 := by linarith [h.1]
  have ha := h.p_neg h₀ (show (-1 : ℝ) < 0 by norm_num)
  obtain ⟨s, hs, hu⟩ : ∃ s ≥ 1, U.u (-s) ≤ 0 := by
    by_contra! he
    refine no_positive_growth (f := fun z => -U.u (-z)) (g := fun z => -U.p (-z))
      (a := 1) (b := 0) (neg_pos.mpr ha) ?_ (fun t ht => neg_nonpos.mpr (he t ht).le) ?_
    · intro z
      simpa [Function.comp_def] using! ((U.du (-z)).comp z (hasDerivAt_id' z).neg).neg
    intro z hz
    apply neg_le_neg
    have hz' : -z ≤ -1 := neg_le_neg hz
    have hle := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz' (div_pos hc P.hd).le)
    exact le_of_mul_le_mul_left ((U.weighted_p hz').trans
      (mul_le_mul_of_nonpos_right hle ha.le)) (Real.exp_pos _)
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc (f := U.u) (show -s ≤ 0 by linarith)
    U.continuous.fst.continuousOn (show (0 : ℝ) ∈ Icc (U.u (-s)) (U.u 0) from ⟨hu, hpos.le⟩)
  exact ⟨l, hl.2.lt_of_ne (by rintro rfl; exact hpos.ne' he), he⟩

/-- For a shot satisfying `Starts` at positive speed, every positive level below the starting
height is crossed at a strictly positive coordinate. -/
public theorem reaches (h : U.Starts) (hc : 0 < c) (hx : 0 < x) (hx₀ : x < U.u 0) :
    ∃ t > 0, U.u t = x := by
  obtain ⟨t, ht, hu⟩ : ∃ t ≥ 0, U.u t ≤ x := by
    by_contra! he
    have hu1 : U.u 1 < 1 := (h.decreasing self_mem_Ici zero_le_one zero_lt_one).trans_le h.initial_u
    obtain ⟨z, hz, hzmin⟩ := (isCompact_Icc (a := x) (b := U.u 1)).exists_isMinOn
      (nonempty_Icc.mpr (he 1 zero_le_one).le) P.lip.continuous.continuousOn
    have hzpos := P.pos z ⟨hx.trans_le hz.1, hz.2.trans_lt hu1⟩
    let B := max (U.p 0) (P.r / c)
    have hb : P.r ≤ c * B := by
      rw [mul_comm, ← div_le_iff₀ hc]
      exact le_max_right _ _
    refine no_positive_growth (a := 1) (b := P.d * B) hzpos U.flux_deriv ?_ ?_
    · intro t ht
      have ht' := zero_le_one.trans ht
      exact (sub_le_self _ (mul_nonneg hc.le (hx.trans (he t ht')).le)).trans
        (mul_le_mul_of_nonneg_left (p_upper (le_max_left _ _) hb ht') P.hd.le)
    · intro t ht
      exact hzmin (show U.u t ∈ Icc x (U.u 1) from
        ⟨(he t (zero_le_one.trans ht)).le,
          h.decreasing.antitoneOn zero_le_one (zero_le_one.trans ht) ht⟩)
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' (f := U.u) ht U.continuous.fst.continuousOn
    (show x ∈ Icc (U.u t) (U.u 0) from ⟨hu, hx₀.le⟩)
  refine ⟨z, hz.1.lt_of_ne ?_, he⟩
  intro heq
  rw [← heq] at he
  exact hx₀.ne' he

/-- A shot satisfying `Starts` at positive speed that stays positive on the right half-line
tends to zero from above there. -/
public theorem tail (h : U.Starts) (hc : 0 < c) (hu : ∀ s ≥ 0, 0 < U.u s) :
    Tendsto U.u atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    filter_upwards [eventually_ge_atTop 0] with t ht using hx.trans (hu t ht)
  · intro x hx
    obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hx (hu 0 le_rfl))
    obtain ⟨z, hz, he⟩ := h.reaches hc hy (lt_min_iff.mp hy').2
    filter_upwards [eventually_ge_atTop z] with t ht
    exact (h.decreasing.antitoneOn hz.le (hz.le.trans ht) ht).trans_lt
      (he.trans_lt (lt_min_iff.mp hy').1)
  · filter_upwards [eventually_ge_atTop 0] with t ht using hu t ht

/-- For a shot satisfying `Starts`, if `p - k u ≤ b` initially and
`max (speed - c) 0 * k ≤ (c - d k) b`, then the same bound holds at each `t ≥ 0`
with `u(t) ≥ 0`. -/
public theorem barrier (h : U.Starts) (h₀ : U.p 0 ≤ P.k * U.u 0 + b)
    (hgap : max (P.speed - c) 0 * P.k ≤ (c - P.d * P.k) * b)
    (ht : 0 ≤ t) (hu : 0 ≤ U.u t) : U.p t ≤ P.k * U.u t + b := by
  let H (z : ℝ) := P.k * U.u z + b - U.p z
  let H' (z : ℝ) := P.k * -U.p z - (P.f (U.u z) - c * U.p z) / P.d
  have hd := P.hd
  have dh (z : ℝ) : HasDerivAt H (H' z) z :=
    (((U.du z).const_mul P.k).add_const b).sub (U.dp z)
  have hi (z : ℝ) (hz : z ∈ Icc 0 t) :
      0 ≤ H' z + (c - P.d * P.k) / P.d * H z := by
    have hz₀ := hu.trans (h.decreasing.antitoneOn hz.1 ht hz.2)
    have hz₁ := h.u_le_one hz.1
    have ha := mul_le_mul_of_nonneg_right (le_max_left (P.speed - c) 0) P.hk.le
    have hg : (P.speed - c) * P.k * U.u z ≤ (c - P.d * P.k) * b :=
      (mul_le_mul_of_nonneg_right ha hz₀).trans
        ((mul_le_of_le_one_right (mul_nonneg (le_max_right _ _) P.hk.le) hz₁).trans hgap)
    unfold Law.speed at hg
    unfold H H'
    field_simp
    linarith only [P.upper _ hz₀, hg, congrArg (fun a => a * U.u z) P.scale]
  have hw := weighted ((c - P.d * P.k) / P.d) dh hi ht
  have hz : 0 ≤ H 0 := sub_nonneg.mpr h₀
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le hz).trans hw) (Real.exp_pos _))

/-- At or above the linear speed a shot satisfying `Starts` with `p(0) = 0` has `u(t) > 0`
for every `t ≥ 0`. -/
public theorem positive (h : U.Starts) (hc : P.speed ≤ c) (h₀ : U.p 0 = 0)
    (ht : 0 ≤ t) : 0 < U.u t := by
  have h₁ : 0 < U.u 0 := by linarith [h.1]
  by_contra! he
  obtain ⟨z, hz, ze⟩ := intermediate_value_Icc' (f := U.u) ht U.continuous.fst.continuousOn
    (show (0 : ℝ) ∈ Icc (U.u t) (U.u 0) from ⟨he, h₁.le⟩)
  have hz' : 0 < z := hz.1.lt_of_ne (by intro h; rw [← h] at ze; exact h₁.ne' ze)
  have hp := h.barrier (b := 0) (by rw [h₀, add_zero]; exact (mul_pos P.hk h₁).le)
    (by rw [max_eq_right (sub_nonpos.mpr hc), zero_mul, mul_zero]) hz.1 ze.ge
  rw [ze, mul_zero, add_zero] at hp
  exact (h.p_pos hz').not_ge hp

private theorem no_positive_tail (h : U.Starts) (hc : 0 < c) (hl : c < P.speed)
    (hu : ∀ s ≥ 0, 0 < U.u s) : False := by
  have hd := P.hd
  let μ := c / (2 * P.d)
  have hm : 0 < μ := by unfold μ; positivity
  have hμ : μ < P.k := by
    rw [show μ = c / (2 * P.d) from rfl, div_lt_iff₀ (by positivity)]
    unfold Law.speed at hl
    linarith
  have gap : P.d * μ ^ 2 < P.r := by
    rw [← P.scale]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hμ hm.le (by decide)) hd
  obtain ⟨m, hm₁, hm₂⟩ := exists_between gap
  obtain ⟨s, hs⟩ := eventually_atTop.mp
    (((P.slope.comp (h.tail hc hu)).eventually_const_lt hm₂).and (eventually_ge_atTop 0))
  let E (z : ℝ) := Real.exp (μ * z)
  let W (z : ℝ) := E z * U.u z
  let Z (z : ℝ) := E z * (U.p z - μ * U.u z)
  let D (z : ℝ) := E z * (P.f (U.u z) - P.d * μ ^ 2 * U.u z) / P.d
  have dE (z : ℝ) : HasDerivAt E (E z * μ) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul μ).exp
  have dW (z : ℝ) : HasDerivAt W (-Z z) z := by
    convert (dE z).mul (U.du z) using 1
    unfold Z
    ring
  have dZ (z : ℝ) : HasDerivAt Z (D z) z := by
    convert (dE z).mul ((U.dp z).sub ((U.du z).const_mul μ)) using 1
    simp only [D, μ, Pi.sub_apply]
    field_simp
    ring
  have pos (z : ℝ) (hz : s ≤ z) : 0 < W z := mul_pos (Real.exp_pos _) (hu z (hs z hz).2)
  let δ := (m - P.d * μ ^ 2) / P.d
  have hδ : 0 < δ := div_pos (sub_pos.mpr hm₁) hd
  have low (z : ℝ) (hz : s ≤ z) : δ * W z ≤ D z := by
    have hi : m < P.f (U.u z) / U.u z := (hs z hz).1
    have hi' := (lt_div_iff₀ (hu z (hs z hz).2)).mp hi
    unfold δ W D
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd.le
    linarith only [mul_lt_mul_of_pos_left hi' (show 0 < E z from Real.exp_pos _)]
  have monoZ : MonotoneOn Z (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (dZ z).continuousAt.continuousWithinAt)
      (fun z _ => (dZ z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(dZ z).deriv]
    exact (mul_pos hδ (pos z (interior_subset hz))).le.trans (low z (interior_subset hz))
  have nonpos (z : ℝ) (hz : s ≤ z) : Z z ≤ 0 := by
    by_contra! hpos
    exact no_positive_growth (a := z) (b := 0) (f := fun y => -W y) (g := Z) hpos
      (fun y => by simpa using! (dW y).neg) (fun y hy => neg_nonpos.mpr (pos y (hz.trans hy)).le)
      (fun y hy => monoZ hz (hz.trans hy) hy)
  have monoW : MonotoneOn W (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (dW z).continuousAt.continuousWithinAt)
      (fun z _ => (dW z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(dW z).deriv]
    exact neg_nonneg.mpr (nonpos z (interior_subset hz))
  exact no_positive_growth (mul_pos hδ (pos s le_rfl)) dZ nonpos fun z hz =>
    (mul_le_mul_of_nonneg_left (monoW self_mem_Ici hz hz) hδ.le).trans (low z hz)

/-- At every positive speed below the linear speed, any shot satisfying `Starts` hits zero
at a strictly positive coordinate. -/
public theorem right_zero (h : U.Starts) (hc : 0 < c) (hl : c < P.speed) :
    ∃ r > 0, U.u r = 0 := by
  have h₀ := h.1
  obtain ⟨z, hz, hn⟩ : ∃ z ≥ 0, U.u z ≤ 0 := by
    by_contra! he
    exact h.no_positive_tail hc hl he
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hz U.continuous.fst.continuousOn
    (show (0 : ℝ) ∈ Icc (U.u z) (U.u 0) from ⟨hn, by linarith⟩)
  exact ⟨r, hr.1.lt_of_ne (by rintro rfl; change U.u 0 = 0 at he; linarith), he⟩

end Starts

end Shot

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
