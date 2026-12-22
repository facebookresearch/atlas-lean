/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
import MathlibExt.Analysis.Numerical.Certified
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Optimizing the Brownian resetting rate

The input to the optimization is the closed mean first-passage time for resets to the starting
point. Its positive critical point must be distinguished from the zero root of the balance
equation. Exact rational Taylor enclosures certify the numerical values.
-/

open Real Set Filter MetaMathlibExt
open scoped Topology

namespace ProbabilityTheory.BrownianResetting

/-- **Mean search time as a function of the resetting rate.** For diffusion coefficient $D>0$,
initial distance $x>0$ and reset rate $r>0$, the mean-time formula is
$T(r)=(\exp(x\sqrt{r/D})-1)/r$.

Source: Evans, Majumdar and Schehr, *Stochastic Resetting and Applications*,
[§3.3, (3.22)–(3.23), p. 22](https://www.pure.ed.ac.uk/ws/files/139969031/1910.07993.pdf#page=23). -/
@[expose] public noncomputable def meanTime (D x r : ℝ) : ℝ := (exp (sqrt (r / D) * x) - 1) / r

/-- **Dimensionless mean search time.** The reduced search-time function on $z>0$ is
$g(z)=(e^z-1)/z^2$.

Source: Evans and Majumdar, *Diffusion with optimal resetting*,
[§2, (14) and (16), p. 5](https://www.lptms.universite-paris-saclay.fr/satya-majumdar/files/2010/12/evans11.pdf#page=6),
with time measured in units of $x^2/D$, for diffusion coefficient $D$ and initial distance $x$. -/
@[expose] public noncomputable def reducedTime (z : ℝ) : ℝ := (exp z - 1) / z ^ 2

private noncomputable def balance (z : ℝ) := z / 2 - 1 + exp (-z)

private lemma dh (z : ℝ) : HasDerivAt balance (1 / 2 - exp (-z)) z := by
  unfold balance
  convert (((hasDerivAt_id z).div_const 2).sub_const 1).add ((hasDerivAt_id z).neg.exp) using 1 <;>
    first | rfl | simp [sub_eq_add_neg, div_eq_mul_inv]

private lemma dg {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt reducedTime (2 * exp z / z ^ 3 * balance z) z := by
  unfold reducedTime
  have hd := ((hasDerivAt_exp z).sub_const 1).div ((hasDerivAt_id z).pow 2) (pow_ne_zero _ hz)
  convert hd using 1 <;> first | rfl | (dsimp [balance]; rw [exp_neg]; field_simp; ring)

private lemma dg₂ {z : ℝ} (hz : 0 < z) (h : balance z = 0) :
    deriv (deriv reducedTime) z = 2 * exp z / z ^ 3 * (1 / 2 - exp (-z)) := by
  have hd : DifferentiableAt ℝ (fun y : ℝ ↦ 2 * exp y / y ^ 3) z := by
    fun_prop (disch := positivity)
  have he := hd.hasDerivAt.mul (dh z)
  have hh : deriv reducedTime =ᶠ[𝓝 z] (fun y ↦ 2 * exp y / y ^ 3 * balance y) := by
    filter_upwards [eventually_gt_nhds hz] with y hy using (dg hy.ne').deriv
  simpa only [h, mul_zero, zero_add] using (he.congr_of_eventuallyEq hh).deriv

open MathlibExt.Analysis.Numerical.Certified in
private lemma endpoint_signs : balance 1.59362426003 < 0 ∧ 0 < balance 1.593624260045 := by
  have hi : (expInterval (-1.59362426003 / 2) 18).upper ≤ (0.450763652020 : ℚ) := by
    norm_num [expInterval, RatInterval.ofCenter, expPartialSum, expRemainderBound,
      Finset.sum_range_succ, Nat.factorial]
  have lo : (0.450763652016 : ℚ) ≤ (expInterval (-1.593624260045 / 2) 18).lower := by
    norm_num [expInterval, RatInterval.ofCenter, expPartialSum, expRemainderBound,
      Finset.sum_range_succ, Nat.factorial]
  have ehi := (encloses_expInterval (q := -1.59362426003 / 2) (by norm_num) (n := 18)
    (by norm_num)).2.trans (Rat.cast_le.mpr hi)
  have elo := (Rat.cast_le.mpr lo).trans (encloses_expInterval (q := -1.593624260045 / 2)
    (by norm_num) (n := 18) (by norm_num)).1
  have eh : exp (-1.59362426003 / 2) ≤ 0.450763652020 := by norm_num at ehi ⊢; exact ehi
  have el : 0.450763652016 ≤ exp (-1.593624260045 / 2) := by norm_num at elo ⊢; exact elo
  have hex (x : ℝ) : exp (-x) = exp (-x / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  constructor
  · rw [balance, hex]
    nlinarith [sq_le_sq' (by linarith [exp_pos (-1.59362426003 / 2)] :
      -(0.450763652020 : ℝ) ≤ exp (-1.59362426003 / 2)) eh]
  · rw [balance, hex]
    nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (0.450763652016 : ℝ)) el 2]

private lemma shape : StrictAntiOn balance (Iic (log 2)) ∧ StrictMonoOn balance (Ici (log 2)) := by
  have hc : Continuous balance := continuous_iff_continuousAt.2 fun z ↦ (dh z).continuousAt
  have he : exp (-log 2) = 1 / 2 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
    intro z hz; rw [interior_Iic] at hz; rw [(dh z).deriv]
    have := exp_lt_exp.mpr (neg_lt_neg (show z < log 2 from hz)); linarith
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro z hz; rw [interior_Ici] at hz; rw [(dh z).deriv]
    have := exp_lt_exp.mpr (neg_lt_neg (show log 2 < z from hz)); linarith

private lemma root : ∃ z ∈ Icc (1.59362426003 : ℝ) 1.593624260045, balance z = 0 := by
  exact intermediate_value_Icc (by norm_num) (continuous_iff_continuousAt.2
    (fun z ↦ (dh z).continuousAt)).continuousOn ⟨endpoint_signs.1.le, endpoint_signs.2.le⟩

private lemma balance_signs {z : ℝ} (hz : log 2 < z) (hb : balance z = 0) :
    (∀ y, 0 < y → y < z → balance y < 0) ∧ (∀ y, z < y → 0 < balance y) := by
  have hzero : balance 0 = 0 := by norm_num [balance]
  constructor
  · intro y hy hyz
    by_cases h : y ≤ log 2
    · simpa only [hzero] using shape.1 (show 0 ∈ Iic (log 2) from log_nonneg (by norm_num)) h hy
    · simpa only [hb] using shape.2 (le_of_not_ge h) hz.le hyz
  · intro y hy; simpa only [hb] using shape.2 hz.le (hz.trans hy).le hy

private lemma minimum {z : ℝ} (hz : log 2 < z) (hb : balance z = 0) :
    ∀ y, 0 < y → y ≠ z → reducedTime z < reducedTime y := by
  have hz0 : 0 < z := (log_pos (by norm_num : (1 : ℝ) < 2)).trans hz
  have hc (y : ℝ) (hy : 0 < y) := (dg hy.ne').continuousAt
  obtain ⟨h₁, h₂⟩ := balance_signs hz hb
  have ha : StrictAntiOn reducedTime (Ioc 0 z) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc ..) (fun y hy ↦ (hc _ hy.1).continuousWithinAt)
    intro y hy; rw [interior_Ioc] at hy; rw [(dg hy.1.ne').deriv]
    have hypos : 0 < y := hy.1
    exact mul_neg_of_pos_of_neg (by positivity) (h₁ _ hy.1 hy.2)
  have hm : StrictMonoOn reducedTime (Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun y hy ↦ (hc _ (hz0.trans_le hy)).continuousWithinAt)
    intro y hy; rw [interior_Ici] at hy
    have hzy : z < y := hy
    have hy0 := hz0.trans hzy
    rw [(dg hy0.ne').deriv]; exact mul_pos (by positivity) (h₂ _ hzy)
  intro y hy hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact ha ⟨hy, h.le⟩ ⟨hz0, le_rfl⟩ h
  · exact hm le_rfl h.le h

/-- **Dimensionless parameter for the optimal resetting rate.** The parameter $z_*$ is defined
by $2+W_0(-2e^{-2})$, where $W_0$ is the principal real Lambert function.

Source: Evans and Majumdar, *Diffusion with optimal resetting*,
[§2, (17), pp. 5–6](https://www.lptms.universite-paris-saclay.fr/satya-majumdar/files/2010/12/evans11.pdf#page=6),
for the equation $z/2=1-e^{-z}$; the principal-branch expression is derived here. -/
@[expose] public noncomputable def optimalFactor : ℝ := 2 + lambertW (-2 * exp (-2))

private lemma optimum_spec : optimalFactor ∈ Icc (1.59362426003 : ℝ) 1.593624260045 ∧
    balance optimalFactor = 0 := by
  obtain ⟨z, hbounds, h⟩ := root
  have he : exp (-z) = 1 - z / 2 := by unfold balance at h; linarith
  have hw : (z - 2) * exp (z - 2) = -2 * exp (-2) := by
    rw [sub_eq_add_neg z 2, exp_add]
    have hc : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
    rw [he] at hc
    linear_combination -2 * exp (-2) * hc
  have hid : optimalFactor = z := by
    have := lambertW_mul_exp_self (y := z - 2) (by linarith [hbounds.1])
    rw [hw] at this; unfold optimalFactor; linarith
  exact hid ▸ ⟨hbounds, h⟩

/-- **Critical point and curvature of the reduced mean search time.** Let $z_*=2+W_0(-2e^{-2})$.
Write $g(z)=(e^z-1)/z^2$ for $z>0$.
The balance function $h(z)=z/2-1+e^{-z}$ has derivatives $h'(z)=1/2-e^{-z}$ and
$h''(z)=e^{-z}$. It is strictly convex, vanishes at $0$, decreases up to
$\log 2$, where it equals $(\log 2-1)/2<0$, and increases thereafter to infinity. Its only
positive zero is $z_*\in(\log 2,2)$. For $z>0$ the derivative of $g$ is $2e^zh(z)/z^3$; it is
negative below $z_*$ and positive above. At $z_*$ its second derivative is
$2e^{z_*}(1/2-e^{-z_*})/z_*^3>0$, and $1.59362426003\le z_*\le 1.593624260045$.

Source: Evans and Majumdar, *Diffusion with optimal resetting*,
[§2, (16)–(17), pp. 5–6](https://www.lptms.universite-paris-saclay.fr/satya-majumdar/files/2010/12/evans11.pdf#page=6),
for the dimensionless variable, optimality equation and positive root; the shape of $h$, the
sign pattern of $g'$, the curvature and the tighter numerical enclosure are derived here. -/
public theorem reducedTime_optimum :
    let h := fun z : ℝ ↦ z / 2 - 1 + exp (-z)
    let a := optimalFactor
    h 0 = 0 ∧ (∀ z, deriv h z = 1 / 2 - exp (-z) ∧ deriv (deriv h) z = exp (-z)) ∧
      StrictConvexOn ℝ univ h ∧ StrictAntiOn h (Iic (log 2)) ∧ StrictMonoOn h (Ici (log 2)) ∧
      h (log 2) = (log 2 - 1) / 2 ∧ h (log 2) < 0 ∧ Tendsto h atTop atTop ∧
      a ∈ Ioo (log 2) 2 ∧ a ∈ Icc 1.59362426003 1.593624260045 ∧
      (∀ z, 0 < z → (z / 2 = 1 - exp (-z) ↔ z = a)) ∧
      (∀ z, 0 < z → deriv reducedTime z = 2 * exp z / z ^ 3 * h z) ∧
      (∀ z, 0 < z → z < a → deriv reducedTime z < 0) ∧
      (∀ z, a < z → 0 < deriv reducedTime z) ∧
      deriv (deriv reducedTime) a = 2 * exp a / a ^ 3 * (1 / 2 - exp (-a)) ∧
      0 < deriv (deriv reducedTime) a := by
  intro h a
  obtain ⟨hb, hz⟩ := optimum_spec
  change a ∈ Icc _ _ at hb
  have ha : log 2 < a := by linarith [hb.1, log_two_lt_d9]
  have ha0 : 0 < a := by linarith [hb.1]
  have d2 (z : ℝ) : deriv (deriv balance) z = exp (-z) := by
    rw [show deriv balance = fun z ↦ 1 / 2 - exp (-z) from funext fun y ↦ (dh y).deriv]
    convert (((hasDerivAt_id z).neg.exp).const_sub (1 / 2)).deriv using 1 <;> simp
  have hv : StrictConvexOn ℝ univ balance := strictConvexOn_of_deriv2_pos convex_univ
    (fun y _ ↦ (dh y).continuousAt.continuousWithinAt) (fun z _ ↦ by
      change 0 < deriv (deriv balance) z
      rw [d2]; exact exp_pos _)
  have hc : h (log 2) = (log 2 - 1) / 2 := by
    simp only [h, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  have hd : Tendsto h atTop atTop := by
    have ht : Tendsto (fun y : ℝ ↦ y / 2 - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) (tendsto_id.atTop_div_const (by norm_num))
    exact tendsto_atTop_mono (fun y ↦ le_add_of_nonneg_right (exp_pos (-y)).le) ht
  obtain ⟨hn, hp⟩ := balance_signs ha hz
  have he : exp (-a) < 1 / 2 := by
    have := exp_lt_exp.mpr (neg_lt_neg ha)
    rw [exp_neg (log 2), exp_log (by norm_num : (0 : ℝ) < 2)] at this; linarith
  refine ⟨by norm_num [h], fun z ↦ ⟨(dh z).deriv, d2 z⟩, hv, shape.1, shape.2, hc,
    by linarith [log_two_lt_d9], hd, ⟨ha, by linarith [hb.2]⟩, hb, ?_,
    fun z hz ↦ (dg hz.ne').deriv, ?_, ?_, dg₂ ha0 hz, ?_⟩
  · intro y hy
    change balance a = 0 at hz
    constructor
    · intro hh
      rcases lt_trichotomy y a with hlt | rfl | hgt
      · have := hn _ hy hlt; unfold balance at this; linarith
      · rfl
      · have := hp _ hgt; unfold balance at this; linarith
    · rintro rfl; unfold balance at hz; linarith
  · intro y hy hyz
    rw [(dg hy.ne').deriv]; exact mul_neg_of_pos_of_neg (by positivity) (hn _ hy hyz)
  · intro y hy
    have hy0 := ha0.trans hy
    rw [(dg hy0.ne').deriv]; exact mul_pos (by positivity) (hp _ hy)
  · rw [dg₂ ha0 hz]; exact mul_pos (by positivity) (sub_pos.mpr he)

private lemma rescale {D x r : ℝ} (hD : 0 < D) (hx : 0 < x) (hr : 0 < r) :
    let z := sqrt (r / D) * x
    r = z ^ 2 * D / x ^ 2 ∧ meanTime D x r = x ^ 2 / D * reducedTime z := by
  intro z
  have hz : z ^ 2 = r / D * x ^ 2 := by
    rw [show z = _ from rfl, mul_pow, sq_sqrt (div_pos hr hD).le]
  constructor
  · rw [hz]; field_simp
  · unfold meanTime reducedTime; rw [hz]; field_simp; rfl

/-- **Unique optimal resetting rate and minimum mean search time.** For $D,x>0$, let
$z_*=2+W_0(-2e^{-2})$ and $r_*=Dz_*^2/x^2$. Write $g(z)=(e^z-1)/z^2$ for $z>0$.
For $r>0$, the mean-time formula $T(r)=(e^{x\sqrt{r/D}}-1)/r$ equals $(x^2/D)g(x\sqrt{r/D})$.
It has a unique minimum at $r_*$, with $T(r_*)=(x^2/D)/[z_*(2-z_*)]$. To six decimal places
the rate in units of $D/x^2$ is $2.539638$ and the minimum time in units of $x^2/D$ is $1.544139$.

Source: Evans, Majumdar and Schehr, *Stochastic Resetting and Applications*,
[§3.3, (3.22)–(3.26), p. 22](https://www.pure.ed.ac.uk/ws/files/139969031/1910.07993.pdf#page=23),
for the mean time and its optimizer; the closed form of $z_*$, the minimum value and numerical
enclosures are derived here. -/
public theorem optimal_rate {D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    let a := optimalFactor
    let r := a ^ 2 * D / x ^ 2
    0 < r ∧ (∀ s, 0 < s → meanTime D x s = x ^ 2 / D * reducedTime (sqrt (s / D) * x)) ∧
      meanTime D x r = x ^ 2 / D / (a * (2 - a)) ∧
      (∀ s, 0 < s → s ≠ r → meanTime D x r < meanTime D x s) ∧
      |a ^ 2 - 2.539638| < 0.0000005 ∧ |1 / (a * (2 - a)) - 1.544139| < 0.0000005 := by
  intro a r
  obtain ⟨hb, hbal⟩ := optimum_spec
  change a ∈ Icc _ _ at hb
  have ha0 : 0 < a := by linarith [hb.1]
  have ha2 : 0 < 2 - a := by linarith [hb.2]
  have hr : 0 < r := by dsimp only [r]; positivity
  have hlog : log 2 < a := by linarith [hb.1, log_two_lt_d9]
  have hvar : sqrt (r / D) * x = a := by
    rw [show r / D = (a / x) ^ 2 by dsimp only [r]; field_simp]
    rw [sqrt_sq (div_pos ha0 hx).le]; field_simp
  have hred : reducedTime a = 1 / (a * (2 - a)) := by
    change a / 2 - 1 + exp (-a) = 0 at hbal
    have he : (2 - a) * exp a = 2 := by
      rw [exp_neg] at hbal; field_simp at hbal; linarith
    dsimp [reducedTime]; field_simp [ha0.ne', ha2.ne']; nlinarith
  have hstar := (rescale hD hx hr).2
  rw [hvar] at hstar
  refine ⟨hr, fun s hs ↦ (rescale hD hx hs).2, ?_, ?_, ?_, ?_⟩
  · rw [hstar, hred]; ring
  · intro s hs hn
    let y := sqrt (s / D) * x
    have hy : 0 < y := by dsimp only [y]; positivity
    have he : y ≠ a := by
      intro h; apply hn
      exact (rescale hD hx hs).1.trans (congrArg (fun u : ℝ ↦ u ^ 2 * D / x ^ 2) h)
    rw [hstar, (rescale hD hx hs).2]
    exact mul_lt_mul_of_pos_left (minimum hlog hbal y hy he) (by positivity)
  · rw [abs_lt]; constructor
    · nlinarith [pow_le_pow_left₀ (by norm_num) hb.1 2]
    · nlinarith [pow_le_pow_left₀ ha0.le hb.2 2]
  · rw [abs_lt]
    have hd : 0 < a * (2 - a) := mul_pos ha0 ha2
    have hlow := mul_le_mul hb.1 (sub_le_sub_left hb.2 2) (by linarith [hb.2]) (by linarith [hb.1])
    have hupp := mul_le_mul hb.2 (sub_le_sub_left hb.1 2) ha2.le (by norm_num)
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith

end ProbabilityTheory.BrownianResetting
