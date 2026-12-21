/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.FastSlowProtocell
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Shadow of gene-level selection on modal protocell composition

`WantedExt.Biology.ModalProtocellCompositionWanted.fastSlowModalFormula` is the closed-form
modal composition of the fast–slow protocell model.

## Main results

`WantedExt.Biology.ModalProtocellCompositionWanted.fastSlow_protocell_modalComposition`
establishes unique density maximization under the finite-selection threshold, the algebraic
limits, and the strict gap from the collective fitness optimum.

Source: Daniel B. Cooney, Fernando W. Rossine, Dylan H. Morris and Simon A. Levin,
"A PDE Model for Protocell Evolution and the Origin of Chromosomes via Multilevel
Selection", Bulletin of Mathematical Biology 84 (2022), 109, Proposition 2.3,
https://doi.org/10.1007/s11538-022-01062-y;
preprint arXiv:2109.09357, https://doi.org/10.48550/arXiv.2109.09357.
-/

@[expose] public section

namespace WantedExt.Biology.ModalProtocellCompositionWanted

open Filter Set WantedExt.Biology.FastSlowProtocellWanted

/-- The closed-form modal-composition formula of the fast–slow model:
(λ - 2 * s - √((λ - 2 * s) ^ 2 - 4 * λ * η * (λ * (1 - η) - s * (θ + 1))))
/ (2 * λ * η) for η ≠ 0, the expression of Proposition 2.3, eq. (2.28), of Cooney, Rossine,
Morris and Levin, Bull. Math. Biol. 84 (2022) 109, and (λ - s * (θ + 1)) / (λ - 2 * s)
for η = 0, where the source prints 1 (the root of the linear case). That it is the unique maximizer
on [0, 1] of the steady density when λ * (1 - η) > s * (θ + 1) and θ ≥ 1 is the statement of
fastSlow_protocell_modalComposition. -/
noncomputable def fastSlowModalFormula (s η lam θ : ℝ) : ℝ :=
  if η = 0 then
    (lam - s * (θ + 1)) / (lam - 2 * s)
  else
    (lam - 2 * s - Real.sqrt ((lam - 2 * s) ^ 2 -
      4 * lam * η * (lam * (1 - η) - s * (θ + 1)))) / (2 * lam * η)

private lemma smaller_root_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h1 : a - b + c ≤ 0) :
    let m := (b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    0 < m ∧ m ≤ 1 ∧
      (∀ x ∈ Ioo (0 : ℝ) m, 0 < a * x ^ 2 - b * x + c) ∧
      (∀ x ∈ Ioo m (1 : ℝ), a * x ^ 2 - b * x + c < 0) := by
  let d := Real.sqrt (b ^ 2 - 4 * a * c)
  have hΔ : 0 ≤ b ^ 2 - 4 * a * c := by
    nlinarith [sq_nonneg (b - 2 * a), mul_nonneg ha.le (neg_nonneg.mpr h1)]
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hΔ
  have hdb : d < b := by nlinarith [mul_pos ha hc]
  have hdlo : b - 2 * a ≤ d := by
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr h1)]
  have hdhi : 2 * a - b ≤ d := by
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr h1)]
  let m := (b - d) / (2 * a)
  let r := (b + d) / (2 * a)
  have hm0 : 0 < m := div_pos (sub_pos.mpr hdb) (by positivity)
  have hm1 : m ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * a)).2 (by linarith)
  have hr1 : 1 ≤ r := (le_div_iff₀ (by positivity : 0 < 2 * a)).2 (by linarith)
  have hfactor (x : ℝ) : a * x ^ 2 - b * x + c = a * (x - m) * (x - r) := by
    dsimp [m, r]
    field_simp
    nlinarith [hd2]
  refine ⟨hm0, hm1, ?_, ?_⟩
  · intro x hx
    rw [hfactor]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (sub_neg.mpr hx.2))
      (sub_neg.mpr (lt_of_lt_of_le (lt_of_lt_of_le hx.2 hm1) hr1))
  · intro x hx
    rw [hfactor]
    exact mul_neg_of_pos_of_neg (mul_pos ha (sub_pos.mpr hx.1))
      (sub_neg.mpr (lt_of_lt_of_le hx.2 hr1))

private lemma selection_bounds {s η lam θ : ℝ} (hs : 0 < s)
    (hη : η ∈ Icc (0 : ℝ) 1) (hθ : 1 ≤ θ)
    (hl : s * (θ + 1) < lam * (1 - η)) :
    0 < lam ∧ 2 * s < lam ∧ 0 < (lam / s) * (1 - η) - θ - 1 := by
  have hl0 : 0 < lam := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sub_nonneg.mpr hη.2)
    nlinarith [mul_pos hs (by linarith : 0 < θ + 1)]
  refine ⟨hl0, ?_, ?_⟩
  · nlinarith [mul_nonneg hl0.le hη.1, mul_nonneg hs.le (sub_nonneg.mpr hθ)]
  · have h := div_pos (sub_pos.mpr hl) hs
    convert h using 1
    field_simp
    ring

private lemma modal_bounds {s η lam θ : ℝ} (hs : 0 < s)
    (hη : η ∈ Icc (0 : ℝ) 1) (hθ : 1 ≤ θ)
    (hl : s * (θ + 1) < lam * (1 - η)) :
    let m := fastSlowModalFormula s η lam θ
    0 < m ∧ m ≤ 1 ∧
      (∀ x ∈ Ioo (0 : ℝ) m,
        0 < lam * η * x ^ 2 - (lam - 2 * s) * x + lam * (1 - η) - s * (θ + 1)) ∧
      (∀ x ∈ Ioo m (1 : ℝ),
        lam * η * x ^ 2 - (lam - 2 * s) * x + lam * (1 - η) - s * (θ + 1) < 0) := by
  obtain ⟨hl0, hl2, _⟩ := selection_bounds hs hη hθ hl
  by_cases hη0 : η = 0
  · subst η
    simp only [fastSlowModalFormula, ↓reduceIte, mul_zero, sub_zero, mul_one] at hl ⊢
    have hb : 0 < lam - 2 * s := sub_pos.mpr hl2
    have hm0 : 0 < (lam - s * (θ + 1)) / (lam - 2 * s) :=
      div_pos (sub_pos.mpr hl) hb
    have hm1 : (lam - s * (θ + 1)) / (lam - 2 * s) ≤ 1 :=
      (div_le_iff₀ hb).2 (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hθ)])
    have he : (lam - 2 * s) * ((lam - s * (θ + 1)) / (lam - 2 * s)) =
        lam - s * (θ + 1) := mul_div_cancel₀ _ hb.ne'
    refine ⟨hm0, hm1, ?_, ?_⟩
    · intro x hx
      nlinarith [mul_lt_mul_of_pos_left hx.2 hb]
    · intro x hx
      nlinarith [mul_lt_mul_of_pos_left hx.1 hb]
  · have h := smaller_root_bounds (mul_pos hl0 (lt_of_le_of_ne hη.1 (Ne.symm hη0)))
      (sub_pos.mpr hl2) (sub_pos.mpr hl)
      (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hθ)] :
        lam * η - (lam - 2 * s) + (lam * (1 - η) - s * (θ + 1)) ≤ 0)
    simpa only [fastSlowModalFormula, ite_eq_right hη0, mul_assoc, add_sub_assoc] using h

private lemma density_deriv {s η lam θ x : ℝ} (hs : 0 < s)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (protocellSteadyDensity s η lam θ) x =
      protocellSteadyDensity s η lam θ x *
        (lam * η * x ^ 2 - (lam - 2 * s) * x + lam * (1 - η) - s * (θ + 1)) /
        (s * x * (1 - x)) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hd := ((Real.hasDerivAt_rpow_const (p := (lam / s) * (1 - η) - θ - 1)
    (Or.inl hx0)).mul (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
      (p := θ - 1) (Or.inl hx1))).mul
        (((((hasDerivAt_id x).const_mul (lam * η)).div_const s).neg).exp)
  change HasDerivAt (protocellSteadyDensity s η lam θ) _ x at hd
  rw [hd.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq, zero_sub, mul_one]
  change (((lam / s) * (1 - η) - θ - 1) * x ^ ((lam / s) * (1 - η) - θ - 1 - 1) *
      (1 - x) ^ (θ - 1) + x ^ ((lam / s) * (1 - η) - θ - 1) *
      (-1 * (θ - 1) * (1 - x) ^ (θ - 1 - 1))) * Real.exp (-(lam * η * x / s)) +
      x ^ ((lam / s) * (1 - η) - θ - 1) * (1 - x) ^ (θ - 1) *
      (Real.exp (-(lam * η * x / s)) * (-(lam * η / s))) =
    x ^ ((lam / s) * (1 - η) - θ - 1) * (1 - x) ^ (θ - 1) *
      Real.exp (-(lam * η * x / s)) *
      (lam * η * x ^ 2 - (lam - 2 * s) * x + lam * (1 - η) - s * (θ + 1)) /
      (s * x * (1 - x))
  rw [Real.rpow_sub hx.1 ((lam / s) * (1 - η) - θ - 1) 1,
    Real.rpow_sub (sub_pos.mpr hx.2) (θ - 1) 1]
  simp only [Real.rpow_one]
  field_simp
  ring

private lemma density_continuous {s η lam θ : ℝ} (hA : 0 ≤ (lam / s) * (1 - η) - θ - 1)
    (hθ : 1 ≤ θ) : Continuous (protocellSteadyDensity s η lam θ) := by
  exact ((Real.continuous_rpow_const hA).mul
    ((Real.continuous_rpow_const (sub_nonneg.mpr hθ)).comp
      (continuous_const.sub continuous_id))).mul
    (Real.continuous_exp.comp (((continuous_const.mul continuous_id).div_const s).neg))

private lemma finite_selection {s η lam θ : ℝ} (hs : 0 < s)
    (hη : η ∈ Icc (0 : ℝ) 1) (hθ : 1 ≤ θ)
    (hl : s * (θ + 1) < lam * (1 - η)) :
    fastSlowModalFormula s η lam θ ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (protocellSteadyDensity s η lam θ) (Icc (0 : ℝ) 1)
        (fastSlowModalFormula s η lam θ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        protocellSteadyDensity s η lam θ x =
          protocellSteadyDensity s η lam θ (fastSlowModalFormula s η lam θ) ↔
        x = fastSlowModalFormula s η lam θ) ∧
      (η = 0 → (fastSlowModalFormula s η lam θ = 1 ↔ θ = 1)) := by
  obtain ⟨_, hl2, hA⟩ := selection_bounds hs hη hθ hl
  obtain ⟨hm0, hm1, hleft, hright⟩ := modal_bounds hs hη hθ hl
  let m := fastSlowModalFormula s η lam θ
  let p := protocellSteadyDensity s η lam θ
  have hc : Continuous p := density_continuous hA.le hθ
  have hp (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < p x :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)) (Real.exp_pos _)
  have hmono : StrictMonoOn p (Icc (0 : ℝ) m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_lt_of_le hx.2 hm1⟩
    rw [density_deriv hs hx01]
    exact div_pos (mul_pos (hp x hx01) (hleft x hx))
      (mul_pos (mul_pos hs hx.1) (sub_pos.mpr hx01.2))
  have hanti : StrictAntiOn p (Icc m (1 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hm0 hx.1, hx.2⟩
    rw [density_deriv hs hx01]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hp x hx01) (hright x hx))
      (mul_pos (mul_pos hs hx01.1) (sub_pos.mpr hx.2))
  have hstrict (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hne : x ≠ m) : p x < p m := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hx.1, hlt.le⟩ ⟨hm0.le, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hm1⟩ ⟨hgt.le, hx.2⟩ hgt
  refine ⟨⟨hm0.le, hm1⟩, ?_, ?_, ?_⟩
  · intro x hx
    by_cases he : x = m
    · exact he ▸ le_rfl
    · exact (hstrict x hx he).le
  · intro x hx
    constructor
    · intro he
      by_contra hne
      exact (ne_of_lt (hstrict x hx hne)) he
    · rintro rfl
      rfl
  · intro hη0
    rw [fastSlowModalFormula, ite_eq_left hη0, div_eq_iff (sub_pos.mpr hl2).ne']
    constructor
    · intro he
      nlinarith
    · rintro rfl
      ring

private lemma modal_normalized {s η lam θ : ℝ} (hη0 : η ≠ 0) (hl : 0 < lam) :
    fastSlowModalFormula s η lam θ =
      (1 - 2 * s / lam - Real.sqrt ((1 - 2 * s / lam) ^ 2 -
        4 * η * ((1 - η) - s * (θ + 1) / lam))) / (2 * η) := by
  rw [fastSlowModalFormula, ite_eq_right hη0]
  have he : (lam - 2 * s) ^ 2 - 4 * lam * η * (lam * (1 - η) - s * (θ + 1)) =
      lam ^ 2 * ((1 - 2 * s / lam) ^ 2 - 4 * η * ((1 - η) - s * (θ + 1) / lam)) := by
    field_simp
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
  field_simp

private lemma modal_limit_nonzero {s η θ : ℝ} (hη0 : η ≠ 0) :
    Tendsto (fun lam : ℝ => fastSlowModalFormula s η lam θ) atTop
      (nhds ((1 - |1 - 2 * η|) / (2 * η))) := by
  have hb : Tendsto (fun lam : ℝ => 1 - 2 * s / lam) atTop (nhds 1) := by
    simpa only [sub_zero, id_eq] using tendsto_const_nhds.sub (tendsto_id.const_div_atTop (2 * s))
  have hc : Tendsto (fun lam : ℝ => (1 - η) - s * (θ + 1) / lam) atTop
      (nhds (1 - η)) := by
    simpa only [sub_zero, id_eq] using
      tendsto_const_nhds.sub (tendsto_id.const_div_atTop (s * (θ + 1)))
  have hd : Tendsto (fun lam : ℝ => (1 - 2 * s / lam) ^ 2 -
      4 * η * ((1 - η) - s * (θ + 1) / lam)) atTop (nhds ((1 - 2 * η) ^ 2)) := by
    convert (hb.pow 2).sub (hc.const_mul (4 * η)) using 1
    congr 1
    ring
  have hroot := hd.sqrt
  rw [Real.sqrt_sq_eq_abs] at hroot
  exact ((hb.sub hroot).div_const (2 * η)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hl => (modal_normalized hη0 hl).symm)

private lemma modal_limit_zero (s θ : ℝ) :
    Tendsto (fun lam : ℝ => fastSlowModalFormula s 0 lam θ) atTop (nhds 1) := by
  have hn : Tendsto (fun lam : ℝ => 1 - s * (θ + 1) / lam) atTop (nhds 1) := by
    simpa only [sub_zero, id_eq] using
      tendsto_const_nhds.sub (tendsto_id.const_div_atTop (s * (θ + 1)))
  have hd : Tendsto (fun lam : ℝ => 1 - 2 * s / lam) atTop (nhds 1) := by
    simpa only [sub_zero, id_eq] using tendsto_const_nhds.sub (tendsto_id.const_div_atTop (2 * s))
  have h := hn.div hd (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_self (by norm_num : (1 : ℝ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hl
  simp only [fastSlowModalFormula, ↓reduceIte]
  have hnum : lam - s * (θ + 1) = lam * (1 - s * (θ + 1) / lam) := by
    field_simp
  have hden : lam - 2 * s = lam * (1 - 2 * s / lam) := by
    field_simp
  rw [hnum, hden, mul_div_mul_left _ _ hl.ne']
  rfl

private lemma collective_optimum {η : ℝ} (hh : (1 : ℝ) / 2 < η) :
    1 / (2 * η) ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (fastSlowFitness η) (Icc (0 : ℝ) 1) (1 / (2 * η)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        fastSlowFitness η x = fastSlowFitness η (1 / (2 * η)) ↔ x = 1 / (2 * η)) ∧
      1 / η - 1 < 1 / (2 * η) := by
  have hηp : 0 < η := by linarith
  have hden : 0 < 2 * η := by positivity
  have hid (x : ℝ) : fastSlowFitness η (1 / (2 * η)) - fastSlowFitness η x =
      η * (x - 1 / (2 * η)) ^ 2 := by
    unfold fastSlowFitness
    field_simp
    ring
  refine ⟨⟨(one_div_pos.mpr hden).le, (div_le_iff₀ hden).2 (by linarith)⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact sub_nonneg.mp ((hid x).symm ▸ mul_nonneg hηp.le (sq_nonneg _))
  · intro x hx
    constructor
    · intro he
      have hz : η * (x - 1 / (2 * η)) ^ 2 = 0 := by rw [← hid x, he, sub_self]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hηp.ne'))
    · rintro rfl
      rfl
  · apply (lt_div_iff₀ hden).2
    field_simp
    nlinarith

/-- **Shadow of gene-level selection on modal protocell composition.** For `s > 0`,
`η ∈ [0, 1]`, and `θ ≥ 1`, whenever `λ * (1 - η) > s * (θ + 1)`, the closed-form
composition is the unique maximizer on `[0, 1]` of the explicit steady density.
At `η = 0` its value is `(λ - s * (θ + 1)) / (λ - 2 * s)`, equal to `1` exactly
when `θ = 1`; this corrects the printed zero-complementarity claim in Proposition 2.3.
The unnormalized density retains the boundary mode at `θ = 1`.

For fixed `s`, `η < 1`, and `θ`, the threshold holds eventually as `λ → ∞`, and the
mode tends to `1` if `η < 1/2`, and to `1/η - 1` otherwise. At `η = 1` no finite
selection strength satisfies the threshold; only the algebraic formula has the
stated limiting value `0`. For `η > 1/2`, the unique collective fitness optimum
is `1/(2η)`, strictly greater than the limiting modal composition `1/η - 1`.

Source: Daniel B. Cooney, Fernando W. Rossine, Dylan H. Morris and Simon A. Levin,
"A PDE Model for Protocell Evolution and the Origin of Chromosomes via Multilevel
Selection", Bulletin of Mathematical Biology 84 (2022), 109, Proposition 2.3,
https://doi.org/10.1007/s11538-022-01062-y;
preprint arXiv:2109.09357, https://doi.org/10.48550/arXiv.2109.09357. -/
public theorem fastSlow_protocell_modalComposition {s η θ : ℝ}
    (hs : 0 < s) (hη : η ∈ Icc (0 : ℝ) 1) (hθ : 1 ≤ θ) :
    (∀ lam : ℝ, s * (θ + 1) < lam * (1 - η) →
      fastSlowModalFormula s η lam θ ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (protocellSteadyDensity s η lam θ) (Icc (0 : ℝ) 1)
        (fastSlowModalFormula s η lam θ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        protocellSteadyDensity s η lam θ x =
          protocellSteadyDensity s η lam θ (fastSlowModalFormula s η lam θ) ↔
        x = fastSlowModalFormula s η lam θ) ∧
      (η = 0 → (fastSlowModalFormula s η lam θ = 1 ↔ θ = 1))) ∧
    (η < 1 →
      (∀ᶠ lam : ℝ in atTop, s * (θ + 1) < lam * (1 - η)) ∧
      Tendsto (fun lam : ℝ => fastSlowModalFormula s η lam θ) atTop
        (nhds (if η < (1 : ℝ) / 2 then 1 else 1 / η - 1))) ∧
    (η = 1 →
      (¬ ∃ lam : ℝ, s * (θ + 1) < lam * (1 - η)) ∧
      Tendsto (fun lam : ℝ => fastSlowModalFormula s η lam θ) atTop (nhds 0)) ∧
    ((1 : ℝ) / 2 < η →
      1 / (2 * η) ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (fastSlowFitness η) (Icc (0 : ℝ) 1) (1 / (2 * η)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        fastSlowFitness η x = fastSlowFitness η (1 / (2 * η)) ↔ x = 1 / (2 * η)) ∧
      1 / η - 1 < 1 / (2 * η)) := by
  refine ⟨fun lam hl => finite_selection hs hη hθ hl, ?_, ?_, collective_optimum⟩
  · intro hη1
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (s * (θ + 1) / (1 - η))] with lam hl
      exact (div_lt_iff₀ (sub_pos.mpr hη1)).mp hl
    · by_cases hη0 : η = 0
      · subst η
        simpa using modal_limit_zero s θ
      · have he : (1 - |1 - 2 * η|) / (2 * η) =
            if η < (1 : ℝ) / 2 then 1 else 1 / η - 1 := by
          by_cases hh : η < (1 : ℝ) / 2
          · rw [ite_eq_left hh, abs_of_pos (by linarith)]
            field_simp
            ring
          · rw [ite_eq_right hh, abs_of_nonpos (by linarith)]
            field_simp
            ring
        simpa only [he] using (modal_limit_nonzero (s := s) (θ := θ) hη0)
  · intro hη1
    subst η
    refine ⟨?_, ?_⟩
    · rintro ⟨lam, hl⟩
      simp only [sub_self, mul_zero] at hl
      nlinarith [mul_pos hs (by linarith : 0 < θ + 1)]
    · have h := modal_limit_nonzero (s := s) (η := 1) (θ := θ) (by norm_num)
      norm_num at h
      exact h

end WantedExt.Biology.ModalProtocellCompositionWanted
