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

private theorem integrable_first (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Measurable f) (hpos : ∀ v, 0 ≤ f v) (h0 : Integrable f volume)
    (h2 : Integrable (fun v => ‖v‖ ^ 2 * f v) volume) (i : Fin 3) :
    Integrable (fun v => v i * f v) volume := by
  refine (h0.add h2).mono' (by fun_prop) (.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hpos v), Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (hpos v),
    mul_nonneg (sq_nonneg (‖v‖ - 1)) (hpos v), mul_nonneg (sq_nonneg ‖v‖) (hpos v), hpos v]

private theorem integrable_second (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Measurable f) (hpos : ∀ v, 0 ≤ f v)
    (h2 : Integrable (fun v => ‖v‖ ^ 2 * f v) volume) (i j : Fin 3) :
    Integrable (fun v => v i * v j * f v) volume := by
  refine h2.mono' (by fun_prop) (.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hpos v), pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j)
    (norm_nonneg _) (norm_nonneg _)) (hpos v)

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
  -- The pressure tensor and scalar pressure are read off from their defining equations.
  refine ⟨rfl, fun _ => rfl, fun s => ⟨integral_nonneg (hf_nonneg s),
    integrable_first (f s) (hf s) (hf_nonneg s) (hf_integrable s) (hf_second s), fun hn => ?_,
    fun _ => WithLp.toLp 2 fun i => (∫ v, v i * f s v) / ∫ v, f s v, fun _ _ _ => _, fun _ => _,
    fun _ _ => rfl, fun _ i j => ⟨integrable_centered (f s) (hf s) (hf_nonneg s)
      (hf_integrable s) (hf_second s) i j _ _, rfl⟩, fun _ => rfl⟩⟩
  have hae : f s =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (hf_nonneg s) (hf_integrable s)).mp hn
  have hΓ i : ∫ v, v i * f s v = 0 :=
    integral_eq_zero_of_ae (hae.mono fun v hv => by simp [hv])
  exact ⟨hae, funext hΓ, mul_eq_zero_of_right _ hn, funext fun i => mul_eq_zero_of_right _ (hΓ i)⟩

end MathlibExt.Physics
