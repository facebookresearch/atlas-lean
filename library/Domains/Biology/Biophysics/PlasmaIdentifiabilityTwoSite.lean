/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Identifiability of the plasma profile from two ISF sites, for right-derivative solutions

When a drug moves between plasma and the interstitial fluid (ISF) only by passive exchange, the
ISF concentration `C` at a site with rate constant `k > 0` obeys `C' = k * (CP - C)` as a right
derivative at every time, where `CP` is the plasma concentration. Both profiles vanish before
`t = 0`; `CP` may jump at onset (as after an intravenous bolus), while `C` is continuous with
`C 0 = 0` (`IsSingleSiteSolution`); two sites share one plasma profile (`IsTwoSiteSolution`).

From one site the rate and the plasma profile cannot be recovered: every nonzero site profile
also arises, for some rate, from a different plasma profile. From two sites with different rates
whose profiles differ, `k1`, `k2` and `CP` are uniquely identifiable from the ordered pair
`(C1, C2)` (`plasma_identifiability_two_site`). The zero plasma profile gives zero site profiles
for every pair of rates, and for distinct rates the profiles differ exactly when `CP ≠ 0`.

## Proof

Both sites give `CP = Cᵢ + Dᵢ / kᵢ` at every time, where `Dᵢ` is the right derivative of `Cᵢ`,
which is unique on each `Ici t`. If another parameter value gives the same pair of site profiles,
then `(1 / k₁ - 1 / k₁') * D₁ = (1 / k₂ - 1 / k₂') * D₂` everywhere. Unless both coefficients
vanish, `C₂ = l * C₁` and either `C₁ = C₂` pointwise, or `C₁' = c * C₁` with `C₁ = 0` before
`t = 0`, so `C₁ = C₂ = 0` by uniqueness (Grönwall's inequality,
`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`); either way this contradicts `C₁ ≠ C₂`.
So the rates agree, and with them the plasma profiles.

## References

* M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, "Methods of estimating plasma
  pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial
  fluid drug concentrations", Clin. Transl. Sci. 18 (2025), e70248, Definition 2, Theorem 2,
  Proposition S2 and Eq. (2), https://doi.org/10.1111/cts.70248.
-/

@[expose] public section

open Set

namespace WantedExt.Biology.PlasmaIdentifiabilityTwoSiteWanted

/-- Single-site passive exchange with plasma: rate `k > 0`, plasma profile `CP`,
site profile `C`. Both are zero before `t = 0`; `CP` may jump at onset (as after an
instantaneous bolus), while `C` is continuous with `C 0 = 0` and satisfies the
right-derivative equation `C' = k * (CP - C)` at every time. -/
def IsSingleSiteSolution (k : ℝ) (CP C : ℝ → ℝ) : Prop :=
  0 < k ∧ (∀ t : ℝ, t < 0 → CP t = 0 ∧ C t = 0) ∧ C 0 = 0 ∧ Continuous C ∧
    ∀ t : ℝ, HasDerivWithinAt C (k * (CP t - C t)) (Set.Ici t) t

/-- Two-site passive exchange with a shared plasma profile. -/
def IsTwoSiteSolution (k1 k2 : ℝ) (CP C1 C2 : ℝ → ℝ) : Prop :=
  IsSingleSiteSolution k1 CP C1 ∧ IsSingleSiteSolution k2 CP C2

/- Right-derivative values on `Ici t` are unique. -/
private theorem right_deriv_unique {C : ℝ → ℝ} {t u v : ℝ}
    (h₁ : HasDerivWithinAt C u (Ici t) t) (h₂ : HasDerivWithinAt C v (Ici t) t) :
    u = v :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici t) h₁ h₂

/- A continuous profile with right derivative `c * C` at every time that vanishes before
`t = 0` is zero, by Grönwall's inequality on `[-1, t]`. -/
private theorem eq_zero_of_linear_right_deriv {C : ℝ → ℝ} (c : ℝ)
    (hcont : Continuous C) (hz : ∀ t : ℝ, t < 0 → C t = 0)
    (hd : ∀ t : ℝ, HasDerivWithinAt C (c * C t) (Ici t) t) : C = 0 := by
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · simp [hz t ht]
  · have hmem : t ∈ Icc (-1 : ℝ) t := ⟨by linarith, le_refl t⟩
    have hcont' : ContinuousOn C (Icc (-1 : ℝ) t) := hcont.continuousOn
    have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := C)
      (f' := fun x => c * C x) (K := |c|) (a := -1) (b := t) hcont'
      (fun x _ => hd x) (hz (-1) (by norm_num))
      (fun x _ => by simp [norm_mul, Real.norm_eq_abs]) t hmem
    simpa using key

/- A continuous profile with zero right derivative at every time that vanishes before `t = 0`
is zero. -/
private theorem eq_zero_of_zero_right_deriv {C : ℝ → ℝ}
    (hcont : Continuous C) (hz : ∀ t : ℝ, t < 0 → C t = 0)
    (hd : ∀ t : ℝ, HasDerivWithinAt C 0 (Ici t) t) : C = 0 :=
  eq_zero_of_linear_right_deriv 0 hcont hz fun t => (hd t).congr_deriv (by ring)

/- The core of the two-site argument. Let `C₁, C₂` be continuous, vanish before `t = 0` and
have right derivatives `D₁, D₂` at every time, where `C₁ + u₁ * D₁ = C₂ + u₂ * D₂` and
`a * D₁ = b * D₂` with `b ≠ 0`. Then `C₁ = C₂`: `C₂ - (a / b) * C₁` has zero right derivative,
so `C₂ = (a / b) * C₁`, and the first relation forces `C₁ = C₂`: either the resulting
coefficient of `D₁` vanishes and `(1 - a / b) * C₁ = 0` gives `C₁ = C₂` pointwise, or
`C₁' = c * C₁` with `C₁ = 0` before `t = 0`, so `C₁ = C₂ = 0` by uniqueness. -/
private theorem profiles_eq_of_coeff_ne {C₁ C₂ D₁ D₂ : ℝ → ℝ} {u₁ u₂ a b : ℝ}
    (hC₁ : Continuous C₁) (hC₂ : Continuous C₂)
    (hz₁ : ∀ t : ℝ, t < 0 → C₁ t = 0) (hz₂ : ∀ t : ℝ, t < 0 → C₂ t = 0)
    (hd₁ : ∀ t : ℝ, HasDerivWithinAt C₁ (D₁ t) (Ici t) t)
    (hd₂ : ∀ t : ℝ, HasDerivWithinAt C₂ (D₂ t) (Ici t) t)
    (hrel : ∀ t : ℝ, C₁ t + u₁ * D₁ t = C₂ t + u₂ * D₂ t)
    (hab : ∀ t : ℝ, a * D₁ t = b * D₂ t) (hb : b ≠ 0) : C₁ = C₂ := by
  set l := a / b with hl
  have hd : ∀ t : ℝ, D₂ t = l * D₁ t := fun t => by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hb, hab t, mul_comm]
  have hF0 : (fun t => C₂ t - l * C₁ t) = 0 :=
    eq_zero_of_zero_right_deriv (hC₂.sub (continuous_const.mul hC₁))
      (fun t ht => by simp [hz₁ t ht, hz₂ t ht])
      (fun t => ((hd₂ t).sub ((hd₁ t).const_mul l)).congr_deriv (by rw [hd t]; ring))
  have hC : ∀ t : ℝ, C₂ t = l * C₁ t := fun t => sub_eq_zero.mp (congrFun hF0 t)
  have hrel' : ∀ t : ℝ, (1 - l) * C₁ t = (l * u₂ - u₁) * D₁ t := fun t => by
    have h := hrel t
    rw [hC t, hd t] at h
    linear_combination h
  by_cases hμ : l * u₂ - u₁ = 0
  · have hz : ∀ t : ℝ, (1 - l) * C₁ t = 0 := fun t => by rw [hrel' t, hμ, zero_mul]
    funext t
    rw [hC t]
    rcases mul_eq_zero.mp (hz t) with h1 | h0
    · have hl1 : l = 1 := by linarith
      rw [hl1, one_mul]
    · rw [h0, mul_zero]
  · have hc : ∀ t : ℝ, D₁ t = ((1 - l) / (l * u₂ - u₁)) * C₁ t := fun t => by
      rw [div_mul_eq_mul_div, eq_div_iff hμ, hrel' t]
      ring
    have hC₁0 : C₁ = 0 := eq_zero_of_linear_right_deriv ((1 - l) / (l * u₂ - u₁))
      hC₁ hz₁ (fun t => (hd₁ t).congr_deriv (hc t))
    have hC₂0 : C₂ = 0 := by
      funext t
      rw [hC t, congrFun hC₁0 t, Pi.zero_apply, mul_zero]
    rw [hC₁0, hC₂0]

/- The zero plasma profile gives zero site profiles for every pair of rates: each site then
satisfies `C' = -k * C` with `C = 0` before `t = 0`. -/
private theorem zero_input_zero_output (k1 k2 : ℝ) (CP C1 C2 : ℝ → ℝ)
    (h : IsTwoSiteSolution k1 k2 CP C1 C2) (hCP : CP = 0) : C1 = 0 ∧ C2 = 0 := by
  obtain ⟨⟨hk₁, hz₁, h0₁, hc₁, hd₁⟩, ⟨hk₂, hz₂, h0₂, hc₂, hd₂⟩⟩ := h
  have hCPt : ∀ t : ℝ, CP t = 0 := fun t => by simp [hCP]
  refine ⟨?_, ?_⟩
  · exact eq_zero_of_linear_right_deriv (-k1) hc₁ (fun t ht => (hz₁ t ht).2)
      (fun t => (hd₁ t).congr_deriv (by rw [hCPt t]; ring))
  · exact eq_zero_of_linear_right_deriv (-k2) hc₂ (fun t ht => (hz₂ t ht).2)
      (fun t => (hd₂ t).congr_deriv (by rw [hCPt t]; ring))

/- For distinct rates, the site profiles differ exactly when the plasma profile is nonzero:
the zero plasma profile gives equal (zero) profiles, while equal profiles force
`CP = C₁` with zero right derivative, hence `CP = 0`. -/
private theorem profiles_differ_iff_plasma_ne (k1 k2 : ℝ) (CP C1 C2 : ℝ → ℝ)
    (h : IsTwoSiteSolution k1 k2 CP C1 C2) (hkk : k1 ≠ k2) :
    C1 ≠ C2 ↔ CP ≠ 0 := by
  constructor
  · intro hne h0
    obtain ⟨h1, h2⟩ := zero_input_zero_output k1 k2 CP C1 C2 h h0
    exact hne (h1.trans h2.symm)
  · intro hCP heq
    apply hCP
    obtain ⟨⟨hk₁, hz₁, h0₁, hc₁, hd₁⟩, ⟨hk₂, hz₂, h0₂, hc₂, hd₂⟩⟩ := h
    have huniq : ∀ t : ℝ, k1 * (CP t - C1 t) = k2 * (CP t - C1 t) := fun t => by
      have h2' : HasDerivWithinAt C1 (k2 * (CP t - C1 t)) (Ici t) t := by
        rw [heq]
        exact hd₂ t
      exact right_deriv_unique (hd₁ t) h2'
    have hCPC : ∀ t : ℝ, CP t = C1 t := fun t => by
      have hsub : (k1 - k2) * (CP t - C1 t) = 0 := by linear_combination huniq t
      rcases mul_eq_zero.mp hsub with hkk' | hCC
      · exact absurd (sub_eq_zero.mp hkk') hkk
      · exact sub_eq_zero.mp hCC
    have hC₁0 : C1 = 0 := eq_zero_of_zero_right_deriv hc₁ (fun t ht => (hz₁ t ht).2)
      (fun t => (hd₁ t).congr_deriv (by rw [hCPC t]; ring))
    have hCPCf : CP = C1 := funext hCPC
    rw [hCPCf, hC₁0]

/- With a single site, every nonzero site profile also arises, for the rate `k + 1`, from the
plasma profile `C + (k / (k + 1)) * (CP - C)`, which keeps the same right-derivative values and
differs from `CP` since `C ≠ CP` somewhere. -/
private theorem single_site_nonidentifiable (k : ℝ) (CP C : ℝ → ℝ)
    (h : IsSingleSiteSolution k CP C) (hne : C ≠ 0) :
    ∃ k' : ℝ, ∃ CP' : ℝ → ℝ, IsSingleSiteSolution k' CP' C ∧ CP' ≠ CP := by
  obtain ⟨hk, hz, h0, hcont, hderiv⟩ := h
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have hk'0 : k + 1 ≠ 0 := ne_of_gt hk1
  have hval : ∀ t : ℝ, (k + 1) * (C t + (k / (k + 1)) * (CP t - C t) - C t) =
      k * (CP t - C t) := fun t => by
    field_simp
    ring
  refine ⟨k + 1, fun t => C t + (k / (k + 1)) * (CP t - C t), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hk1
  · intro t ht
    obtain ⟨hCP0, hC0⟩ := hz t ht
    exact ⟨by simp [hCP0, hC0], hC0⟩
  · exact h0
  · exact hcont
  · intro t
    exact (hderiv t).congr_deriv (hval t).symm
  · intro hEq
    apply hne
    have hrr : k / (k + 1) ≠ 1 := by
      intro hr
      have h2 := congrArg (· * (k + 1)) hr
      rw [div_mul_cancel₀ _ hk'0, one_mul] at h2
      linarith
    have hCCP : ∀ t : ℝ, C t = CP t := fun t => by
      have ht := congrFun hEq t
      have ht' : C t + (k / (k + 1)) * (CP t - C t) = CP t := ht
      have h1r : (1 : ℝ) - k / (k + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hrr)
      have hzero : ((1 : ℝ) - k / (k + 1)) * (C t - CP t) = 0 := by
        linear_combination ht'
      rcases mul_eq_zero.mp hzero with h10 | hCC
      · exact absurd h10 h1r
      · exact sub_eq_zero.mp hCC
    exact eq_zero_of_zero_right_deriv hcont (fun t ht => (hz t ht).2)
      (fun t => (hderiv t).congr_deriv (by rw [hCCP t]; ring))

/- With both sites, `k1`, `k2` and `CP` are uniquely identifiable from the ordered pair
`(C1, C2)` among parameter values with distinct rates and `C1 ≠ C2`: the right-derivative
values give `(k₁⁻¹ - k₁'⁻¹) * D₁ = (k₂⁻¹ - k₂'⁻¹) * D₂`, so both coefficients vanish and the
rates, hence the plasma profiles, agree. -/
private theorem two_site_identifiable (k1 k2 k1' k2' : ℝ) (CP CP' C1 C2 : ℝ → ℝ)
    (h : IsTwoSiteSolution k1 k2 CP C1 C2)
    (h' : IsTwoSiteSolution k1' k2' CP' C1 C2)
    (_hkk : k1 ≠ k2) (_hkk' : k1' ≠ k2') (hne : C1 ≠ C2) :
    k1 = k1' ∧ k2 = k2' ∧ CP = CP' := by
  obtain ⟨⟨hk₁, hz₁, h0₁, hc₁, hd₁⟩, ⟨hk₂, hz₂, h0₂, hc₂, hd₂⟩⟩ := h
  obtain ⟨⟨hk₁', hz₁', h0₁', hc₁', hd₁'⟩, ⟨hk₂', hz₂', h0₂', hc₂', hd₂'⟩⟩ := h'
  have hk₁0 : k1 ≠ 0 := ne_of_gt hk₁
  have hk₂0 : k2 ≠ 0 := ne_of_gt hk₂
  have hk₁'0 : k1' ≠ 0 := ne_of_gt hk₁'
  have hk₂'0 : k2' ≠ 0 := ne_of_gt hk₂'
  have hD₁ : ∀ t : ℝ, k1 * (CP t - C1 t) = k1' * (CP' t - C1 t) := fun t =>
    right_deriv_unique (hd₁ t) (hd₁' t)
  have hD₂ : ∀ t : ℝ, k2 * (CP t - C2 t) = k2' * (CP' t - C2 t) := fun t =>
    right_deriv_unique (hd₂ t) (hd₂' t)
  have hrel : ∀ t : ℝ, C1 t + k1⁻¹ * (k1 * (CP t - C1 t)) =
      C2 t + k2⁻¹ * (k2 * (CP t - C2 t)) := fun t => by
    rw [inv_mul_cancel_left₀ hk₁0, inv_mul_cancel_left₀ hk₂0]
    ring
  have hrel' : ∀ t : ℝ, C1 t + k1'⁻¹ * (k1 * (CP t - C1 t)) =
      C2 t + k2'⁻¹ * (k2 * (CP t - C2 t)) := fun t => by
    rw [hD₁ t, hD₂ t, inv_mul_cancel_left₀ hk₁'0, inv_mul_cancel_left₀ hk₂'0]
    ring
  have hab : ∀ t : ℝ, (k1⁻¹ - k1'⁻¹) * (k1 * (CP t - C1 t)) =
      (k2⁻¹ - k2'⁻¹) * (k2 * (CP t - C2 t)) := fun t => by
    linear_combination hrel t - hrel' t
  have hb : k2⁻¹ - k2'⁻¹ = 0 := by
    by_contra hbne
    exact hne (profiles_eq_of_coeff_ne hc₁ hc₂ (fun t ht => (hz₁ t ht).2)
      (fun t ht => (hz₂ t ht).2) hd₁ hd₂ hrel hab hbne)
  have ha : k1⁻¹ - k1'⁻¹ = 0 := by
    by_contra hane
    exact hne (profiles_eq_of_coeff_ne hc₂ hc₁ (fun t ht => (hz₂ t ht).2)
      (fun t ht => (hz₁ t ht).2) hd₂ hd₁ (fun t => (hrel t).symm)
      (fun t => (hab t).symm) hane).symm
  obtain rfl : k1 = k1' := inv_injective (sub_eq_zero.mp ha)
  obtain rfl : k2 = k2' := inv_injective (sub_eq_zero.mp hb)
  refine ⟨rfl, rfl, ?_⟩
  funext t
  have h2 := mul_left_cancel₀ hk₁0 (hD₁ t)
  linarith

/-- **Plasma identifiability for right-derivative site solutions.**
Let `CP` be the plasma drug concentration and `C1`, `C2` the concentrations
at two interstitial-fluid sites, each exchanging passively with plasma via
`C1' = k1 * (CP - C1)` and `C2' = k2 * (CP - C2)` with `k1, k2 > 0`, and
`C1 = C2 = CP = 0` before `t = 0`. Parameters are uniquely identifiable from an
output if distinct parameter values give distinct outputs.

With a single site, every nonzero site profile also arises, for some rate, from a different
plasma profile.
With both sites, `k1`, `k2` and `CP` are uniquely identifiable from the ordered
pair `(C1, C2)` among parameter values with `k1 ≠ k2` and `C1 ≠ C2`: two such
parameter sets giving the same pair coincide. The zero input gives zero outputs for
every pair of rates, and under `k1 ≠ k2` the profiles differ exactly when `CP ≠ 0`. The
zero-input conclusion and the equivalence `C1 ≠ C2 ↔ CP ≠ 0` for distinct rates are additional
wanted conclusions, not statements of Theorem 2.

The plasma profile carries no regularity hypothesis, so it may jump at onset as in
the source's bolus and sum-of-exponentials profiles; the site profiles are
continuous with zero initial values and satisfy the exchange equation as a right
derivative at every time. Erdal et al. state Theorem 2 for the profiles of their Eq. (2);
here any plasma profile is allowed, the exchange equation is read as a right derivative, and
the single-site part is stated for every nonzero output. For plasma profiles continuous on
`[0, ∞)` the corresponding conclusions are proved as
`Domains.Biology.Biophysics.InterstitialFluid.plasma_identifiable_from_two_isf_sites`.

Source: M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, "Methods of
estimating plasma pharmacokinetics from minimally invasive, high temporal resolution
measurements of interstitial fluid drug concentrations", Clin. Transl. Sci. 18 (2025),
e70248, Definition 2, Theorem 2, Proposition S2 and Eq. (2),
https://doi.org/10.1111/cts.70248. -/
public theorem plasma_identifiability_two_site :
  (∀ k : ℝ, ∀ CP C : ℝ → ℝ,
    IsSingleSiteSolution k CP C → C ≠ 0 →
      ∃ k' : ℝ, ∃ CP' : ℝ → ℝ, IsSingleSiteSolution k' CP' C ∧ CP' ≠ CP) ∧
  (∀ k1 k2 k1' k2' : ℝ, ∀ CP CP' C1 C2 : ℝ → ℝ,
    IsTwoSiteSolution k1 k2 CP C1 C2 →
      IsTwoSiteSolution k1' k2' CP' C1 C2 →
        k1 ≠ k2 → k1' ≠ k2' → C1 ≠ C2 →
          k1 = k1' ∧ k2 = k2' ∧ CP = CP') ∧
  (∀ k1 k2 : ℝ, ∀ CP C1 C2 : ℝ → ℝ,
    IsTwoSiteSolution k1 k2 CP C1 C2 → CP = 0 → C1 = 0 ∧ C2 = 0) ∧
  ∀ k1 k2 : ℝ, ∀ CP C1 C2 : ℝ → ℝ,
    IsTwoSiteSolution k1 k2 CP C1 C2 → k1 ≠ k2 → (C1 ≠ C2 ↔ CP ≠ 0)
    := by
  exact ⟨single_site_nonidentifiable, two_site_identifiable, zero_input_zero_output,
    profiles_differ_iff_plasma_ne⟩

end WantedExt.Biology.PlasmaIdentifiabilityTwoSiteWanted
