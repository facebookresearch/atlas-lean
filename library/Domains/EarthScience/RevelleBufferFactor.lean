/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhyslibExt.EarthScience.CarbonateSpeciation
public import PhyslibExt.EarthScience.HenryLaw

/-!
# Revelle buffer factor at fixed alkalinity

The logarithmic sensitivity of carbonate-system CO₂ to dissolved inorganic carbon at fixed
alkalinity; the Henry constant cancels from the logarithmic derivative.
-/

namespace WantedExt.EarthScience

@[nolint defsWithUnderscore docBlame]
public noncomputable def carbonate_co2_at_log_dic (K1 K2 Kw A0 : ℝ)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hKw : 0 < Kw) (t : ℝ) : ℝ :=
  let c := Real.exp t
  let h := Classical.choose
    (_root_.EarthScience.alkalinity_unique_root c K1 K2 Kw A0
      (le_of_lt (Real.exp_pos t)) hK1 hK2 hKw)
  c * h ^ 2 / (h ^ 2 + K1 * h + K1 * K2)

/-- **Revelle buffer factor at fixed alkalinity.** In the ideal closed carbonate–water
system at fixed temperature and salinity, let `K1, K2, Kw > 0`, `C > 0`, and `A0 : ℝ`.
For each `c > 0`, let `h(c)` be the unique positive root of
`c * (K1 * h + 2 * K1 * K2) / Z(h) + Kw / h - h = A0`, where
`Z(h) = h ^ 2 + K1 * h + K1 * K2`. Write
`q(t) = exp(t) * h(exp(t)) ^ 2 / Z(h(exp(t)))` for dissolved aqueous CO₂ at DIC `exp(t)`,
and assume `q` is differentiable at `log C`.

The Revelle buffer factor is the real number `R` defined, for every fixed Henry constant
`H > 0` in the concentration/pressure convention, by
`R = logDeriv (fun t => q(t) / H) (log C) = (d/dt) log(q(t) / H)` at `t = log C`.
Here `pCO₂(exp(t)) = q(t) / H`, so this is the logarithmic sensitivity of atmospheric
`pCO₂` to DIC at fixed alkalinity. Taking `H = 1` gives the equivalent aqueous CO₂
sensitivity. The differentiability hypothesis specifies where this sensitivity is defined.

Sources: R. Revelle and H. E. Suess, Tellus 9(1) (1957), 18–27,
https://doi.org/10.3402/tellusa.v9i1.9075;
J. L. Sarmiento and N. Gruber, *Ocean Biogeochemical Dynamics* (2006), Section 8.3,
https://doi.org/10.2307/j.ctt3fgxqx;
E. S. Egleston, C. L. Sabine and F. M. M. Morel, Global Biogeochem. Cycles 24(1)
(2010), GB1002, https://doi.org/10.1029/2008GB003407. -/
@[expose, nolint unusedArguments defsWithUnderscore]
public noncomputable def revelle_buffer_factor (K1 K2 Kw A0 C : ℝ)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hKw : 0 < Kw) (hC : 0 < C)
    (hdiff : DifferentiableAt ℝ (carbonate_co2_at_log_dic K1 K2 Kw A0 hK1 hK2 hKw)
      (Real.log C)) :
    {R : ℝ // ∀ H : ℝ, 0 < H →
      R = logDeriv (fun t => carbonate_co2_at_log_dic K1 K2 Kw A0 hK1 hK2 hKw t / H)
        (Real.log C)} :=
  ⟨logDeriv (carbonate_co2_at_log_dic K1 K2 Kw A0 hK1 hK2 hKw) (Real.log C), fun H hH => by
    simp only [logDeriv_apply, deriv_div_const]
    rw [div_div_div_cancel_right₀ hH.ne']⟩

end WantedExt.EarthScience
