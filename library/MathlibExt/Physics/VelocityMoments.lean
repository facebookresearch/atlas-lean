/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Velocity moments of plasma species

This module proves that number density, particle flux, species charge and current
densities, bulk velocity, the pressure tensor and scalar pressure of a plasma species
are well defined from a measurable nonnegative velocity density with finite zeroth
and norm-squared-weighted moments. At zero number density the distribution vanishes
almost everywhere and all species sources vanish; at positive number density the bulk
velocity is the flux over the density, the pressure tensor is mass times the centered
second moment, and scalar pressure is one third of its trace.

Source: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.4)–(4.8) and
(4.11)–(4.14). The source's bold lowercase pressure tensor is denoted by `P` here.
-/

namespace MathlibExt.Physics

open MeasureTheory
open scoped BigOperators

private theorem coord_measurable (i : Fin 3) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) => v i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

private theorem coord_abs_le (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  simpa [Real.norm_eq_abs] using h

private theorem norm_le_one_add_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ≤ (1 + ‖v‖ ^ 2) / 2 := by
  nlinarith [sq_nonneg (‖v‖ - 1)]

private theorem integrable_first (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Measurable f) (hpos : ∀ v, 0 ≤ f v) (h0 : Integrable f volume)
    (h2 : Integrable (fun v => ‖v‖ ^ 2 * f v) volume) (i : Fin 3) :
    Integrable (fun v => v i * f v) volume := by
  have hmeas : AEStronglyMeasurable (fun v => v i * f v) volume :=
    ((coord_measurable i).mul hf).aestronglyMeasurable
  have hdom : Integrable (fun v => (f v + ‖v‖ ^ 2 * f v) / 2) volume :=
    (h0.add h2).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
  have hvi : |v i| ≤ ‖v‖ := coord_abs_le v i
  have hn : ‖v‖ ≤ (1 + ‖v‖ ^ 2) / 2 := norm_le_one_add_sq v
  have hmul1 : |v i| * f v ≤ ‖v‖ * f v :=
    mul_le_mul_of_nonneg_right hvi (hpos v)
  have hmul2 : ‖v‖ * f v ≤ ((1 + ‖v‖ ^ 2) / 2) * f v :=
    mul_le_mul_of_nonneg_right hn (hpos v)
  have hnorm : ‖v i * f v‖ = |v i| * f v := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hpos v)]
  rw [hnorm]
  linarith

private theorem integrable_second (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Measurable f) (hpos : ∀ v, 0 ≤ f v)
    (h2 : Integrable (fun v => ‖v‖ ^ 2 * f v) volume) (i j : Fin 3) :
    Integrable (fun v => v i * v j * f v) volume := by
  have hmeas : AEStronglyMeasurable (fun v => v i * v j * f v) volume :=
    (((coord_measurable i).mul (coord_measurable j)).mul hf).aestronglyMeasurable
  refine h2.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
  have hvi : |v i| ≤ ‖v‖ := coord_abs_le v i
  have hvj : |v j| ≤ ‖v‖ := coord_abs_le v j
  have hmul : |v i| * |v j| ≤ ‖v‖ * ‖v‖ :=
    mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)
  have hnorm : ‖v i * v j * f v‖ = |v i| * |v j| * f v := by
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hpos v)]
  rw [hnorm, pow_two]
  exact mul_le_mul_of_nonneg_right hmul (hpos v)

private theorem integrable_centered (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Measurable f) (hpos : ∀ v, 0 ≤ f v) (h0 : Integrable f volume)
    (h2 : Integrable (fun v => ‖v‖ ^ 2 * f v) volume) (i j : Fin 3) (a b : ℝ) :
    Integrable (fun v => (v i - a) * (v j - b) * f v) volume := by
  have hvv := integrable_second f hf hpos h2 i j
  have hvi := integrable_first f hf hpos h0 h2 i
  have hvj := integrable_first f hf hpos h0 h2 j
  have hexp : Integrable
      (fun v => v i * v j * f v - a * (v j * f v) - b * (v i * f v) + a * b * f v)
      volume :=
    ((hvv.sub (hvj.const_mul a)).sub (hvi.const_mul b)).add (h0.const_mul (a * b))
  refine hexp.congr (Filter.Eventually.of_forall fun v => ?_)
  ring

/-- At a fixed position and time, each species has real mass parameter `m s` (physically positive),
real charge, and a measurable
nonnegative velocity density on Euclidean three-space. Integrability of the density and its
norm-squared-weighted density gives finite particle flux and centered second moments. Number
density is the zeroth moment, particle flux is the first moment, and species charge and current
densities are charge times these moments. Total sources are sums over a finite indexed family;
a singleton family gives the single-species statement. Coordinates `0, 1, 2` denote `x, y, z`.

Bulk velocity, the full pressure tensor, and scalar pressure are defined only with a proof of
positive number density. The tensor is mass times the centered second moment, and scalar
pressure is one third of its trace, with no isotropy assumption. At zero number density the
distribution vanishes almost everywhere, and particle flux and both species sources vanish.

Source: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.4)–(4.8) and
(4.11)–(4.14). The source's bold lowercase pressure tensor is denoted by `P` here.
The physical model takes positive species masses `m s > 0`; the identities for arbitrary real mass
parameters `m s` are derived here. -/
public theorem velocity_moments {S : Type*} [Fintype S]
    (m q : S → ℝ) (f : S → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ s, Measurable (f s))
    (hf_nonneg : ∀ s v, 0 ≤ f s v) (hf_integrable : ∀ s, Integrable (f s) volume)
    (hf_second : ∀ s, Integrable (fun v => ‖v‖ ^ 2 * f s v) volume) :
    let n : S → ℝ := fun s => ∫ v, f s v
    let Γ : S → Fin 3 → ℝ := fun s i => ∫ v, v i * f s v
    let ρ : S → ℝ := fun s => q s * n s
    let J : S → Fin 3 → ℝ := fun s i => q s * Γ s i
    let ρTotal : ℝ := ∑ s, ρ s
    let JTotal : Fin 3 → ℝ := fun i => ∑ s, J s i
    ρTotal = ∑ s, q s * n s ∧
    (∀ i, JTotal i = ∑ s, q s * Γ s i) ∧
    ∀ s,
      0 ≤ n s ∧
      (∀ i, Integrable (fun v => v i * f s v) volume) ∧
      (n s = 0 → f s =ᵐ[volume] 0 ∧ Γ s = 0 ∧ ρ s = 0 ∧ J s = 0) ∧
      ∃ (u : 0 < n s → EuclideanSpace ℝ (Fin 3))
        (P : 0 < n s → Fin 3 → Fin 3 → ℝ) (p : 0 < n s → ℝ),
        (∀ hn i, u hn i = Γ s i / n s) ∧
        (∀ hn i j,
          Integrable (fun v => (v i - u hn i) * (v j - u hn j) * f s v) volume ∧
          P hn i j = m s * ∫ v, (v i - u hn i) * (v j - u hn j) * f s v) ∧
        (∀ hn, p hn = (1 / 3 : ℝ) * ∑ i, P hn i i) := by
  refine ⟨rfl, fun i => rfl, fun s => ?_⟩
  change 0 ≤ (∫ v, f s v) ∧
    (∀ i, Integrable (fun v => v i * f s v) volume) ∧
    ((∫ v, f s v) = 0 → f s =ᵐ[volume] 0 ∧ (fun i => ∫ v, v i * f s v) = 0 ∧
      q s * (∫ v, f s v) = 0 ∧ (fun i => q s * (∫ v, v i * f s v)) = 0) ∧
    ∃ (u : 0 < (∫ v, f s v) → EuclideanSpace ℝ (Fin 3))
      (P : 0 < (∫ v, f s v) → Fin 3 → Fin 3 → ℝ) (p : 0 < (∫ v, f s v) → ℝ),
      (∀ hn i, u hn i = (∫ v, v i * f s v) / (∫ v, f s v)) ∧
      (∀ hn i j,
        Integrable (fun v => (v i - u hn i) * (v j - u hn j) * f s v) volume ∧
        P hn i j = m s * ∫ v, (v i - u hn i) * (v j - u hn j) * f s v) ∧
      (∀ hn, p hn = (1 / 3 : ℝ) * ∑ i, P hn i i)
  have hnn : 0 ≤ (∫ v, f s v) := integral_nonneg fun v => hf_nonneg s v
  have hfirst : ∀ i, Integrable (fun v => v i * f s v) volume :=
    fun i => integrable_first (f s) (hf s) (hf_nonneg s) (hf_integrable s)
      (hf_second s) i
  have hzero : (∫ v, f s v) = 0 → f s =ᵐ[volume] 0 ∧
      (fun i => ∫ v, v i * f s v) = 0 ∧ q s * (∫ v, f s v) = 0 ∧
      (fun i => q s * (∫ v, v i * f s v)) = 0 := by
    intro hn0
    have hmem : f s =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun v => hf_nonneg s v)
        (hf_integrable s)).mp hn0
    have hΓ : ∀ i, (∫ v, v i * f s v) = 0 := fun i => by
      have h : (fun v => v i * f s v) =ᵐ[volume] 0 := by
        filter_upwards [hmem] with v hv
        simp [hv]
      simpa using integral_congr_ae h
    refine ⟨hmem, ?_, ?_, ?_⟩
    · exact funext hΓ
    · rw [hn0, mul_zero]
    · funext i
      simpa using congrArg (fun x : ℝ => q s * x) (hΓ i)
  have hex : ∃ (u : 0 < (∫ v, f s v) → EuclideanSpace ℝ (Fin 3))
      (P : 0 < (∫ v, f s v) → Fin 3 → Fin 3 → ℝ) (p : 0 < (∫ v, f s v) → ℝ),
      (∀ hn i, u hn i = (∫ v, v i * f s v) / (∫ v, f s v)) ∧
      (∀ hn i j,
        Integrable (fun v => (v i - u hn i) * (v j - u hn j) * f s v) volume ∧
        P hn i j = m s * ∫ v, (v i - u hn i) * (v j - u hn j) * f s v) ∧
      (∀ hn, p hn = (1 / 3 : ℝ) * ∑ i, P hn i i) := by
    refine ⟨fun _ => WithLp.toLp 2 (fun i => (∫ v, v i * f s v) / (∫ v, f s v)),
      fun _ i j => m s * ∫ v, (v i - (∫ w, w i * f s w) / (∫ w, f s w)) *
        (v j - (∫ w, w j * f s w) / (∫ w, f s w)) * f s v,
      fun _ => (1 / 3 : ℝ) * ∑ i, m s * ∫ v,
        (v i - (∫ w, w i * f s w) / (∫ w, f s w)) *
        (v i - (∫ w, w i * f s w) / (∫ w, f s w)) * f s v,
      fun hn i => rfl, ?_, fun hn => rfl⟩
    intro hn i j
    refine ⟨?_, rfl⟩
    exact integrable_centered (f s) (hf s) (hf_nonneg s) (hf_integrable s)
      (hf_second s) i j _ _
  exact ⟨hnn, hfirst, hzero, hex⟩

end MathlibExt.Physics
