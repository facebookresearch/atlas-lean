/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pitchfork in circular inference

With equal positive switching rates and no stimulus, descending feedback competes with the
hyperbolic-sine leak of the posterior log-odds. For positive log-odds, an equilibrium is an
intersection of a horizontal line with `sinh L / L`. Strict convexity controls both the number
of intersections and the sign of the derivative there.

The results concern the deterministic equation, not switching under noisy input. They use only
positivity of the sensory weight where the probabilistic model takes it to be a reliability.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Neuroscience.CircularInferencePitchfork

/-- For real switching rates `rOn, rOff`, sensory weight `w`, descending and ascending loop
strengths `p, s`, baseline input gain `g`, stimulus `u`, and log-odds `x`, the circular-inference
right-hand side is `rOn exp(-x) - rOff exp(x) + rOn - rOff + 2wp x + g(1 + 2ws)u`.
Here `g` already includes the attenuation by `2w - 1`; the formula takes it as an input.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eqs. (4)–(6) and S1 Text (S27), https://doi.org/10.1371/journal.pcbi.1008480. -/
noncomputable def logOddsDrift (rOn rOff w p s g u x : ℝ) : ℝ :=
  rOn * exp (-x) - rOff * exp x + (rOn - rOff) + 2 * w * p * x + g * (1 + 2 * w * s) * u

/-- For a common switching rate `r`, sensory weight `w`, descending-loop strength `p`, zero
stimulus, and real log-odds `x`, the symmetric drift is `2(wp x - r sinh x)`. The formula
is defined for all real parameter values.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eq. (6) and S2 Text (S30), https://doi.org/10.1371/journal.pcbi.1008480. -/
noncomputable def drift (r w p x : ℝ) : ℝ := 2 * (w * p * x - r * sinh x)

/-- With both switching rates equal to `r` and stimulus zero, the full drift equals the
symmetric drift for all real `r, w, p, s, g, x`, irrespective of ascending feedback and gain.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eqs. (5)–(6) and S2 Text (S30), https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem logOddsDrift_symmetric (r w p s g x : ℝ) :
    logOddsDrift r r w p s g 0 x = drift r w p x := by
  unfold logOddsDrift drift
  rw [Real.sinh_eq]
  ring

private lemma drift_neg (r w p x : ℝ) : drift r w p (-x) = -drift r w p x := by
  simp only [drift, sinh_neg]
  ring

private lemma drift_zero (r w p : ℝ) : drift r w p 0 = 0 := by simp [drift]

/-- For arbitrary real common rate `r`, sensory weight `w`, descending-loop strength `p`, and
log-odds `x`, the zero-input drift has derivative `2(wp - r cosh x)` in `x`.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
S2 Text (S28), https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem hasDerivAt_drift (r w p x : ℝ) :
    HasDerivAt (drift r w p) (2 * (w * p - r * cosh x)) x := by
  change HasDerivAt (fun y : ℝ => 2 * (w * p * y - r * sinh y)) _ x
  simpa using! ((((hasDerivAt_id x).const_mul (w * p)).sub
    ((hasDerivAt_sinh x).const_mul r)).const_mul 2)

private lemma sinh_convex : StrictConvexOn ℝ (Ici 0) sinh := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
  rw [Real.deriv_sinh]
  exact cosh_strictMonoOn.mono interior_subset

private lemma ratio_mono : StrictMonoOn (fun x => sinh x / x) (Ioi 0) := by
  intro x hx y hy hxy
  simpa using sinh_convex.secant_strict_mono (a := 0) (by simp) hx.le hy.le hx.ne' hy.ne' hxy

private lemma ratio_lt_cosh {x : ℝ} (hx : 0 < x) : sinh x / x < cosh x := by
  simpa [slope_def_field] using
    sinh_convex.slope_lt_of_hasDerivAt (x := 0) (by simp) hx.le hx (hasDerivAt_sinh x)

private lemma ratio_attains {k : ℝ} (hk : 1 < k) : ∃ x > 0, sinh x / x = k := by
  have hk₀ : 0 < k := by linarith
  let q := dslope sinh 0
  have hq₀ : q 0 = 1 := by simp [q, dslope_same, Real.deriv_sinh]
  have hq {x : ℝ} (hx : 0 < x) : q x = sinh x / x := by
    simp [q, dslope_of_ne _ hx.ne', slope_def_field]
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.mpr differentiableAt_sinh
    · exact (continuousAt_dslope_of_ne hx).mpr continuous_sinh.continuousAt
  have h₂ : 0 < 2 * k := by positivity
  have hkq : k < q (2 * k) := by
    rw [hq h₂, lt_div_iff₀ h₂, sinh_two_mul]
    have hs := self_lt_sinh_iff.mpr hk₀
    have hcos : k < cosh k := hs.trans (sinh_lt_cosh k)
    nlinarith [mul_lt_mul_of_pos_right hs (cosh_pos k), mul_lt_mul_of_pos_left hcos hk₀]
  obtain ⟨x, hx, heq⟩ := intermediate_value_Ioo h₂.le hc.continuousOn
    (show k ∈ Ioo (q 0) (q (2 * k)) from ⟨hq₀ ▸ hk, hkq⟩)
  exact ⟨x, hx.1, (hq hx.1).symm.trans heq⟩

private lemma root_iff_ratio {r w p x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    drift r w p x = 0 ↔ sinh x / x = w * p / r := by
  rw [div_eq_div_iff hx.ne' hr.ne']
  unfold drift
  constructor <;> intro h <;> linarith only [h]

/-- With equal rate `r > 0`, weight `w > 0`, zero stimulus, and descending feedback `p ≤ r/w`,
zero is the only equilibrium. Its derivative is `2(wp - r)`, negative strictly below threshold
and zero at threshold. The equality case is derived here.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eq. (8) and S2 Text (S28)–(S30), https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem equilibrium_at_or_below {r w p : ℝ} (hr : 0 < r) (hw : 0 < w) (hp : p ≤ r / w) :
    (∀ x, drift r w p x = 0 ↔ x = 0) ∧ deriv (drift r w p) 0 = 2 * (w * p - r) := by
  have hwp : w * p ≤ r := by simpa [mul_comm] using (le_div_iff₀ hw).mp hp
  have noPos {x : ℝ} (hx : 0 < x) : drift r w p x ≠ 0 := by
    intro hz
    have h := (root_iff_ratio hr hx).mp hz
    have h₁ : 1 < sinh x / x := (one_lt_div hx).mpr (self_lt_sinh_iff.mpr hx)
    linarith [div_le_one_of_le₀ hwp hr.le]
  refine ⟨fun x => ⟨fun hz => ?_, fun h => h ▸ drift_zero r w p⟩, ?_⟩
  · rcases lt_trichotomy x 0 with hx | hx | hx
    · exact (noPos (neg_pos.mpr hx) (by rw [drift_neg, hz, neg_zero])).elim
    · exact hx
    · exact (noPos hx hz).elim
  · simpa using (hasDerivAt_drift r w p 0).deriv

/-- For equal rate `r > 0`, weight `w > 0`, zero input, and `p > r/w`, the origin has positive
slope. There is a positive `b` such that the equilibria are exactly `0, b, -b`; the derivative
is negative at both nonzero equilibria. These are the scalar linear stability signs.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eq. (8), Fig. 4A and S2 Text (S28)–(S30), https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem equilibria_above {r w p : ℝ} (hr : 0 < r) (hw : 0 < w) (hp : r / w < p) :
    0 < deriv (drift r w p) 0 ∧ ∃ b > 0,
      (∀ x, drift r w p x = 0 ↔ x = 0 ∨ x = b ∨ x = -b) ∧
        deriv (drift r w p) b < 0 ∧ deriv (drift r w p) (-b) < 0 := by
  have hwp : r < w * p := by simpa [mul_comm] using (div_lt_iff₀ hw).mp hp
  obtain ⟨b, hb, he⟩ := ratio_attains ((one_lt_div hr).mpr hwp)
  have root := (root_iff_ratio (w := w) (p := p) hr hb).mpr he
  have uniq {x : ℝ} (hx : 0 < x) (hz : drift r w p x = 0) : x = b :=
    ratio_mono.injOn hx hb (((root_iff_ratio hr hx).mp hz).trans he.symm)
  have hcos := ratio_lt_cosh hb
  rw [he, div_lt_iff₀ hr] at hcos
  refine ⟨?_, b, hb, fun x => ⟨fun hz => ?_, ?_⟩, ?_, ?_⟩
  · rw [(hasDerivAt_drift ..).deriv, cosh_zero, mul_one]
    linarith
  · rcases lt_trichotomy x 0 with hx | hx | hx
    · have hn := uniq (neg_pos.mpr hx) (by rw [drift_neg, hz, neg_zero])
      exact Or.inr (Or.inr (by linarith))
    · exact Or.inl hx
    · exact Or.inr (Or.inl (uniq hx hz))
  · rintro (rfl | rfl | rfl)
    · exact drift_zero ..
    · exact root
    · rw [drift_neg, root, neg_zero]
  · rw [(hasDerivAt_drift ..).deriv]
    linarith
  · rw [(hasDerivAt_drift ..).deriv, cosh_neg]
    linarith

/-- For fixed equal rate `r > 0`, weight `w > 0` and zero input, if `x` and `y` are positive
equilibria at descending feedbacks `p < q`, respectively, then `x < y`. Thus the two symmetric
branches separate as the feedback increases.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Results after Eq. (8) and Fig. 4A, https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem positive_equilibrium_lt {r w p q x y : ℝ} (hr : 0 < r) (hw : 0 < w)
    (hpq : p < q) (hx : 0 < x) (hy : 0 < y) (hxp : drift r w p x = 0)
    (hyq : drift r w q y = 0) : x < y := by
  apply (ratio_mono.lt_iff_lt hx hy).mp
  rw [(root_iff_ratio hr hx).mp hxp, (root_iff_ratio hr hy).mp hyq]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpq hw) hr

/-- For equal rate `r > 0`, weight `w > 0` and zero input, the positive branch approaches zero
at onset: for each `ε > 0` there is a feedback `q > r/w` such that every positive equilibrium
at `r/w < p < q` is less than `ε`. This limit is derived here from the equilibrium equation.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eq. (8), Fig. 4A and S2 Text (S30), https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem positive_equilibrium_at_onset {r w ε : ℝ} (hr : 0 < r) (hw : 0 < w) (hε : 0 < ε) :
    ∃ q > r / w, ∀ p ∈ Ioo (r / w) q, ∀ x > 0, drift r w p x = 0 → x < ε := by
  let q := (sinh ε / ε * r) / w
  have he : 1 < sinh ε / ε := (one_lt_div hε).mpr (self_lt_sinh_iff.mpr hε)
  have hq : r / w < q := div_lt_div_of_pos_right (by nlinarith) hw
  have hz : drift r w q ε = 0 := by
    apply (root_iff_ratio hr hε).mpr
    dsimp [q]
    field_simp
  exact ⟨q, hq, fun _ hp _ hx hz' => positive_equilibrium_lt hr hw hp.2 hx hε hz' hz⟩

private lemma mul_sinh_gap_nonneg (x : ℝ) : 0 ≤ x * (sinh x - x) := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h (sub_nonneg.mpr (self_le_sinh_iff.mpr h))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (sinh_le_self_iff.mpr h))

/-- Below threshold (`r > 0`, `w > 0`, `p < r/w`), any real trajectory satisfying the symmetric
zero-input ODE on the entire forward half-line tends to zero, with no restriction on its
initial log-odds. Convergence of forward solutions is derived here by an integrating factor.

Sources: Leptourgos, Bouttier, Jardri & Denève, PLoS Comput Biol 16 (2020), e1008480,
Eq. (8), Fig. 3C and S2 Text (S28)–(S30), https://doi.org/10.1371/journal.pcbi.1008480. -/
theorem tendsto_zero_of_subcritical {r w p : ℝ} (hr : 0 < r) (hw : 0 < w) (hp : p < r / w)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (drift r w p (u t)) (Ici 0) t) :
    Tendsto u atTop (𝓝 0) := by
  let k := 4 * (r - w * p)
  have hk : 0 < k := by
    have hwp := (lt_div_iff₀ hw).mp hp
    dsimp [k]
    linarith
  let E := fun t => exp (k * t) * u t ^ 2
  have hE (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt E
      (-(4 * r * exp (k * t) * (u t * (sinh (u t) - u t)))) (Ici 0) t := by
    have h := ((((hasDerivAt_id t).const_mul k).exp).hasDerivWithinAt (s := Ici 0)).fun_mul
      ((hu t ht).fun_pow 2)
    apply h.congr_deriv
    dsimp [k, drift]
    ring
  have hanti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht => (hE t ht).continuousWithinAt)
      (fun t ht => (hE t (interior_subset ht)).mono interior_subset)
      (fun t _ => neg_nonpos.mpr (mul_nonneg (by positivity) (mul_sinh_gap_nonneg (u t))))
  have hbound (t : ℝ) (ht : 0 ≤ t) : u t ^ 2 ≤ u 0 ^ 2 * exp (-(k * t)) := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    simpa only [E, mul_zero, exp_zero, one_mul] using
      hanti (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
  have he : Tendsto (fun t : ℝ => exp (-(k * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hk).mpr tendsto_id)
  have hs : Tendsto (fun t => u t ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun t => sq_nonneg (u t)) ((eventually_ge_atTop 0).mono hbound)
    simpa using he.const_mul (u 0 ^ 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Function.comp_def] using
    (continuous_sqrt.tendsto 0).comp hs

end Domains.Biology.Neuroscience.CircularInferencePitchfork
