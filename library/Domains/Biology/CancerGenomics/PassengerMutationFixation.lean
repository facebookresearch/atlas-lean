/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SurvivingPassengerFixation

/-!
# Turnover and fixation of surviving passenger mutations

In the Poisson approximation of Bozic, Gerold and Nowak, `kthFractionLaw k u δ` is the law
of the eventual cell fraction of the `k`-th surviving neutral passenger. Here `u` is the
passenger rate and `δ = d / b` is the death-to-birth ratio in a clonal expansion. Fixation is
the atom at one, not the value of the distribution function at one.

`SurvivingPassengerFixation.fixation_kth_surviving_passenger` gives the Gamma arrival-size law,
the conditional law at a given size, the fixation integral and its closed form, fixation of
earlier surviving passengers, the interior distribution function, its left limit at one, and
the median. We use that same law to compare turnover ratios and bound the probabilities in
the paper's exome example. The bounds are exact in the approximation, not estimates of its
error relative to a finite tumour.

Source: I. Bozic, J. M. Gerold and M. A. Nowak, *Quantifying clonal and subclonal passenger
mutations in cancer evolution*, PLoS Computational Biology 12 (2016), e1004731, Results,
Eqs. (1)–(2) and the exome example following Eq. (1); Methods, Eqs. (18)–(22).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.CancerGenomics.PassengerMutationFraction
open Domains.Biology.CancerGenomics.SurvivingPassengerFixation

namespace Domains.Biology.CancerGenomics.PassengerMutationFixation

/-- In the large-time model for a surviving neutral passenger during a clonal expansion,
condition on a natural number $i$ of surviving competitor lineages. For any common exponential
rate $r > 0$, almost surely under `conditionalFractionLaw r i`, the passenger's cell fraction
is one if and only if $i = 0$. This event characterization is derived here from the conditional
fraction law of Bozic, Gerold and Nowak (2016), Methods, Eqs. (8)–(10). -/
theorem ae_fixation_iff_no_surviving_competitors {r : ℝ} (hr : 0 < r) (i : ℕ) :
    ∀ᵐ x ∂conditionalFractionLaw r i, x = 1 ↔ i = 0 := by
  by_cases hi : i = 0
  · subst i
    simp [conditionalFractionLaw]
  · have hi' := Nat.pos_of_ne_zero hi
    rw [conditionalFractionLaw_eq_beta hr hi']
    simp only [hi, iff_false, ae_iff, not_not]
    change betaMeasure 1 i ({1} : Set ℝ) = 0
    rw [betaMeasure_one_nat_eq_withDensity hi']
    exact withDensity_absolutelyContinuous _ _ (by simp)

/-- For every natural rank $k \ge 1$ and real passenger rate $u > 0$, the fixation probability
of the $k$-th surviving passenger in the Poisson approximation of Bozic, Gerold and Nowak (2016),
the atom at one of `kthFractionLaw k u δ`, is strictly increasing in the turnover ratio
$\delta = d / b$ on $(0, 1)$. Derived here from the fixation probability in that approximation,
Eq. (1); the source notes after Eq. (1) that it increases with $\delta$. -/
theorem fixation_strictMonoOn_turnover {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun δ ↦ (kthFractionLaw k u δ).real {1}) (Ioo 0 1) := by
  intro δ hδ ε hε hδε
  change (kthFractionLaw k u δ).real {1} < (kthFractionLaw k u ε).real {1}
  rw [kthFractionLaw_real_singleton_one_eq hk hu ⟨hδ.1, hδ.2.le⟩,
    kthFractionLaw_real_singleton_one_eq hk hu ⟨hε.1, hε.2.le⟩]
  have hden : 0 < u - Real.log ε := sub_pos.mpr ((Real.log_neg hε.1 hε.2).trans hu)
  have hlt := sub_lt_sub_left (Real.log_lt_log hδ.1 hδε) u
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_left hu hden hlt)
    (div_pos hu (hden.trans hlt)).le (by omega)

-- Bracket log x using rational powers near x and the tangent bound log t ≤ t - 1,
-- applied at b and at 1/a. Only the two rational certificates depend on the turnover.
private lemma log_mem_of_pow_bracket {a b x : ℝ} (n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hax : a ^ n < x) (hxb : x < b ^ n) :
    Real.log x ∈ Ioo ((n : ℝ) * (1 - a⁻¹)) (n * (b - 1)) := by
  have hl := Real.log_lt_log (pow_pos ha n) hax
  have hr := Real.log_lt_log ((pow_pos ha n).trans hax) hxb
  rw [Real.log_pow] at hl hr
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hi
  have lower : 1 - a⁻¹ ≤ Real.log a := by linarith
  exact ⟨(mul_le_mul_of_nonneg_left lower n.cast_nonneg).trans_lt hl,
    hr.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) n.cast_nonneg)⟩

/-- At exome passenger rate $u = 0.015$ and for every natural rank $k \ge 1$, the fixation
probability of the $k$-th surviving passenger in the Poisson approximation lies strictly
between $0.043^k$ and $0.044^k$ at turnover $\delta = 0.72$, and strictly between $0.598^k$
and $0.599^k$ at $\delta = 0.99$. Bozic, Gerold and Nowak (2016), Results, Eq. (1), give the
rounded first-passenger comparison. These rational bounds for all ranks are derived here. -/
theorem exome_fixation_bounds {k : ℕ} (hk : 1 ≤ k) :
    (kthFractionLaw k 0.015 0.72).real {1} ∈ Ioo (0.043 ^ k) (0.044 ^ k) ∧
    (kthFractionLaw k 0.015 0.99).real {1} ∈ Ioo (0.598 ^ k) (0.599 ^ k) := by
  have bounds {δ l r A B : ℝ} (hδ : δ ∈ Ioo 0 1) (hl : 0 < l) (hr : 0 < r)
      (hlog : Real.log δ ∈ Ioo A B) (hA : l * (0.015 - A) ≤ 0.015)
      (hB : 0.015 ≤ r * (0.015 - B)) :
      (kthFractionLaw k 0.015 δ).real {1} ∈ Ioo (l ^ k) (r ^ k) := by
    have hd : 0 < 0.015 - Real.log δ := sub_pos.mpr ((Real.log_neg hδ.1 hδ.2).trans (by norm_num))
    have h₁ := (lt_div_iff₀ hd).2
      ((mul_lt_mul_of_pos_left (sub_lt_sub_left hlog.1 _) hl).trans_le hA)
    have h₂ := (div_lt_iff₀ hd).2
      (hB.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_left hlog.2 _) hr))
    rw [kthFractionLaw_real_singleton_one_eq hk (by norm_num) ⟨hδ.1, hδ.2.le⟩]
    exact ⟨pow_lt_pow_left₀ h₁ hl.le (by omega), pow_lt_pow_left₀ h₂ (hl.trans h₁).le (by omega)⟩
  constructor
  · apply bounds (by constructor <;> norm_num) (by norm_num) (by norm_num)
      (log_mem_of_pow_bracket (a := 0.98975) (b := 0.9898) 32 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) <;> norm_num
  · apply bounds (by constructor <;> norm_num) (by norm_num) (by norm_num)
      (log_mem_of_pow_bracket (a := 0.9996859) (b := 0.9996860) 32 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) <;> norm_num

end Domains.Biology.CancerGenomics.PassengerMutationFixation
