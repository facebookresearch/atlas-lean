/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PreexistingResistance
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pre-existing resistant cells relative to the naive estimate at tumour detection

In a tumour founded by one sensitive cell, write `b` and `d` for the pretreatment division and
death rates and `u` for the mutation probability per sensitive division. Resistant cells do not
revert and have the same rates. To neglect depletion of sensitive cells by mutation, use their
mean at mutation probability zero in the influx of new clones. For `0 ≤ d < b` and time `t ≥ 0`, the
resulting burden is `u b t exp ((b - d) t)`. This is a first-order calculation, not the exact
finite-`u` mean.

Detection is at a deterministic time set by the mutation-free mean, not the first time a sample
path reaches size `M`. The ratio of the exact resistant mean to `u M` at detection tends to
`log M / (1 - d / b)` as `u` decreases to zero. The factor need not exceed one for small tumours.

Sources: L. A. Diaz Jr et al., *The molecular evolution of acquired resistance to targeted EGFR
blockade in colorectal cancers*, Nature 486 (2012), 537–540, Supplementary Appendix §§1–2
(branching model); Y. Iwasa, M. A. Nowak and F. Michor, *Evolution of resistance during clonal
expansion*, Genetics 172 (2006), 2557–2566 (resistance burden at detection).
-/

@[expose] public section

set_option autoImplicit false
-- Lake calls this setting `weak.linter.mathlibStandardSet`.
set_option linter.mathlibStandardSet true

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (popSize noiseLaw integral_popSize)
open Domains.Biology.CancerGenomics.PreexistingResistance

namespace Domains.Biology.CancerGenomics.PreExistingResistantCells

private theorem baseline_mean {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) :
    ∫ ω, (sensitiveCount b d 0 t ω : ℝ) ∂modelLaw = Real.exp ((b - d) * t) := by
  simpa only [zero_mul, sub_zero] using
    integral_sensitiveCount (hd.trans hdb.le) hd (by linarith) (le_refl 0) zero_le_one ht

/-- For death and division rates `0 ≤ d < b` and time `t ≥ 0`, the sensitive mean with mutations
suppressed in the one-founder tumour is `exp ((b - d) t)`. Its derivative on the nonnegative
half-line is `b - d` times that mean, including the right derivative at zero.
Source: Diaz et al. (2012), Supplementary Appendix §§1–2, for the branching model; the derivative
of its mutation-free mean is derived here. -/
theorem sensitiveMean_dynamics {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) :
    (∫ ω, (sensitiveCount b d 0 t ω : ℝ) ∂modelLaw) = Real.exp ((b - d) * t) ∧
      HasDerivWithinAt (fun s ↦ ∫ ω, (sensitiveCount b d 0 s ω : ℝ) ∂modelLaw)
        ((b - d) * (∫ ω, (sensitiveCount b d 0 t ω : ℝ) ∂modelLaw)) (Ici 0) t := by
  refine ⟨baseline_mean hd hdb ht, ?_⟩
  rw [baseline_mean hd hdb ht]
  have hlin : HasDerivAt (fun x : ℝ ↦ (b - d) * x) (b - d) t := by
    simpa using (hasDerivAt_id t).const_mul (b - d)
  have hexp : HasDerivWithinAt (fun x ↦ Real.exp ((b - d) * x))
      ((b - d) * Real.exp ((b - d) * t)) (Ici 0) t := by
    simpa only [mul_comm (b - d) (Real.exp _)] using hlin.exp.hasDerivWithinAt (s := Ici 0)
  exact hexp.congr (fun s hs ↦ baseline_mean hd hdb hs) (baseline_mean hd hdb ht)

/-- The first-order pre-existing resistant burden integrates, from $0$ to $t$, $u b$ times the
mean sensitive count at mutation probability zero times the mean size of a one-founder clone of
age $t - s$, both with division rate $b$ and death rate $d$. This oriented integral is defined for
real $b$, $d$, $u$, $t$; $u$ represents a per-division probability in the tumour model.
Sources: Diaz et al. (2012), Supplementary Appendix §§1–2, for the branching model, and Iwasa,
Nowak and Michor (2006) for detection burden; this definition retains only first-order influx. -/
noncomputable def firstOrderBurden (b d u t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, u * b * (∫ ω, (sensitiveCount b d 0 s ω : ℝ) ∂modelLaw) *
    (∫ ω, (popSize 1 b d (t - s) ω : ℝ) ∂(noiseLaw 0))

/-- For `0 ≤ d < b`, `t ≥ 0` and any real mutation coefficient `u`, the first-order resistant
burden of the growing tumour is `u b t exp ((b - d) t)`. Source: Diaz et al. (2012),
Supplementary Appendix §§1–2, for the branching model. The equality is derived here by replacing
both one-founder means in the influx integral by their birth–death values. -/
theorem firstOrderBurden_eq {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) (u : ℝ) :
    firstOrderBurden b d u t = u * b * t * Real.exp ((b - d) * t) := by
  calc
    firstOrderBurden b d u t = ∫ s in (0 : ℝ)..t,
        u * b * Real.exp ((b - d) * s) * Real.exp ((b - d) * (t - s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      simp only [baseline_mean hd hdb hs.1,
        (integral_popSize 0 1 (hd.trans hdb.le) hd (by linarith) (sub_nonneg.mpr hs.2)).2,
        Nat.cast_one, one_mul]
    _ = _ := integral_mutationInflow u b (b - d) t

/-- For `0 ≤ d < b`, `M ≥ 1` and any real mutation coefficient `u`, at `T = log M / (b - d)`
the mutation-free sensitive mean is `M`. The first-order resistant burden of the tumour at `T`
equals both `u b M log M / (b - d)` and `u M log M / (1 - d / b)`.
Sources: Diaz et al. (2012) for the branching model and Iwasa, Nowak and Michor (2006) for
resistance at detection; these first-order identities are derived here, including `M = 1`. -/
theorem firstOrderBurden_at_detection {b d M : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hM : 1 ≤ M)
    (u : ℝ) :
    let T := Real.log M / (b - d)
    (∫ ω, (sensitiveCount b d 0 T ω : ℝ) ∂modelLaw) = M ∧
      firstOrderBurden b d u T = u * b * M * Real.log M / (b - d) ∧
      firstOrderBurden b d u T = u * M * Real.log M / (1 - d / b) := by
  dsimp only
  have hr := sub_pos.mpr hdb
  have ht := div_nonneg (Real.log_nonneg hM) hr.le
  have hsize : Real.exp ((b - d) * (Real.log M / (b - d))) = M := by
    rw [mul_div_cancel₀ _ hr.ne', Real.exp_log (zero_lt_one.trans_le hM)]
  refine ⟨(baseline_mean hd hdb ht).trans hsize, ?_⟩
  rw [firstOrderBurden_eq hd hdb ht]
  rcases eq_or_lt_of_le hM with h | h
  · subst M
    simp
  · obtain ⟨_, h₁, h₂⟩ := integral_mutationInflow_at_detection hd hdb h rfl u
    exact ⟨h₁, h₁.trans h₂⟩

/-- For `0 ≤ d < b`, `M ≥ 1` and positive mutation coefficient `u`, the first-order resistant
burden at tumour detection strictly exceeds the naive estimate `u M` exactly when
`M > exp (1 - d / b)`. Source: Iwasa, Nowak and Michor (2006) for the detection setting;
this sharp threshold is derived here from the first-order formula. -/
theorem naive_lt_firstOrderBurden_iff {b d M u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hM : 1 ≤ M)
    (hu : 0 < u) :
    u * M < firstOrderBurden b d u (Real.log M / (b - d)) ↔ Real.exp (1 - d / b) < M := by
  have hden := sub_pos.mpr ((div_lt_one (hd.trans_lt hdb)).mpr hdb)
  have hMpos := zero_lt_one.trans_le hM
  rw [(firstOrderBurden_at_detection hd hdb hM u).2.2, lt_div_iff₀ hden]
  calc
    u * M * (1 - d / b) < u * M * Real.log M ↔ 1 - d / b < Real.log M := by
      exact mul_lt_mul_iff_right₀ (mul_pos hu hMpos)
    _ ↔ Real.exp (1 - d / b) < M := by rw [← Real.exp_lt_exp, Real.exp_log hMpos]

/-- At fixed division rate $b$, fixed detection size $M > 1$ and fixed positive mutation
coefficient $u$, raising the tumour death rate from $d_1$ to $d_2$, with $0 \le d_1 < d_2 < b$,
strictly increases the first-order resistant burden. Each burden is evaluated at its own
deterministic detection time $\log M / (b - d_i)$. Source: Iwasa, Nowak and Michor (2006) for
the effect of cell death; strict monotonicity here is derived from the first-order formula. -/
theorem firstOrderBurden_lt_of_death_lt {b d₁ d₂ M u : ℝ} (hd : 0 ≤ d₁) (h₁₂ : d₁ < d₂)
    (hdb : d₂ < b) (hM : 1 < M) (hu : 0 < u) :
    firstOrderBurden b d₁ u (Real.log M / (b - d₁)) <
      firstOrderBurden b d₂ u (Real.log M / (b - d₂)) := by
  rw [(firstOrderBurden_at_detection hd (h₁₂.trans hdb) hM.le u).2.1,
    (firstOrderBurden_at_detection (hd.trans h₁₂.le) hdb hM.le u).2.1]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos (mul_pos hu (hd.trans_lt (h₁₂.trans hdb)))
    (zero_lt_one.trans hM)) (Real.log_pos hM)) (sub_pos.mpr hdb) (by linarith)

/-- For `0 ≤ d < b` and `M > 1`, let `T = log M / (b - d)`. As the per-division mutation
probability `u` tends to zero from above, the exact mean resistant count at `T`, divided by the
naive estimate `u M`, tends to `log M / (1 - d / b)`. Sources: Diaz et al. (2012) and Iwasa,
Nowak and Michor (2006) for the branching and detection models; the limit with this normalization
is derived here, not an equality for a fixed positive mutation probability. -/
theorem tendsto_resistantCount_div_naive {b d M : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hM : 1 < M) :
    let T := Real.log M / (b - d)
    Tendsto (fun u : ℝ ↦ (∫ ω, (resistantCount b d u T ω : ℝ) ∂modelLaw) / (u * M))
      (𝓝[>] 0) (𝓝 (Real.log M / (1 - d / b))) := by
  let F := Real.log M / (1 - d / b)
  have hF : F ≠ 0 := (div_pos (Real.log_pos hM)
    (sub_pos.mpr ((div_lt_one (hd.trans_lt hdb)).mpr hdb))).ne'
  have h := (integral_resistantCount_at_detection hd hdb hM rfl 0).2.2.mul_const F
  rw [one_mul] at h
  apply h.congr
  intro u
  rw [show u * M * Real.log M / (1 - d / b) = u * M * F by dsimp [F]; ring]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hF]

end Domains.Biology.CancerGenomics.PreExistingResistantCells
