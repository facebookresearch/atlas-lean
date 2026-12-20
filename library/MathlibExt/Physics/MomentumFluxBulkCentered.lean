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
import Mathlib.Tactic.Ring
import MathlibExt.Physics.VelocityMoments

/-!
# Bulk and centered parts of momentum flux

This module obtains first and centered second moments from the velocity-moment theorem,
then integrates the expansion of the centered product for positive number density.

## Main results

- `WantedExt.Physics.momentum_flux_bulk_centered`, declared in this module under its full
  name, proves integrability of all raw second moments and decomposes every momentum-flux
  entry into bulk and centered parts.

Sources: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.9), (4.11)–(4.12)
and (4.17). His uppercase stress tensor is `T` here, and his centered pressure tensor is `P`.
-/

public section

open MeasureTheory

namespace WantedExt.Physics

/-- Bulk and centered parts of the momentum-flux tensor: for a single species with mass `m > 0`
and measurable nonnegative velocity density `f` on three-dimensional Euclidean space, with finite
number density `n = ∫ f`, positive `n`, and finite second moment
(`Integrable (‖v‖ ^ 2 * f)`), the raw momentum-flux tensor `T i j = m * ∫ v i * v j * f`
splits into the bulk-flow part plus the centered pressure tensor,
`T i j = m * n * u i * u j + P i j`, for every pair `i, j` of Cartesian indices
(`0, 1, 2` denote `x, y, z`). Here `u i = Γ i / n` is the bulk velocity and
`P i j = m * ∫ (v i - u i) * (v j - u j) * f` is the pressure tensor, with the same
formulas as `MathlibExt.Physics.velocity_moments`; the stated integrability of each
uncentered second moment is the well-definedness of `T` following from the finite
second moment. This is an identity for all nine entries, not just the trace, and needs
no equilibrium distribution, isotropy or fluid closure. The physical positivity hypothesis
`_hm : 0 < m` is retained in the signature, though the proof no longer needs it now that
`velocity_moments` holds for arbitrary real mass `m`.

Sources: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.9), (4.11)–(4.12)
and (4.17). His uppercase stress tensor is `T` here, and his centered pressure tensor is `P`. -/
public theorem momentum_flux_bulk_centered
    (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (_hm : 0 < m)
    (hf : Measurable f)
    (hf_nonneg : ∀ v, 0 ≤ f v)
    (hf_integrable : Integrable f volume)
    (hf_second : Integrable (fun v => ‖v‖ ^ 2 * f v) volume)
    (hn_pos : 0 < ∫ v, f v) :
    let n : ℝ := ∫ v, f v
    let Γ : Fin 3 → ℝ := fun i => ∫ v, v i * f v
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => Γ i / n)
    let P : Fin 3 → Fin 3 → ℝ :=
      fun i j => m * ∫ v, (v i - u i) * (v j - u j) * f v
    let T : Fin 3 → Fin 3 → ℝ :=
      fun i j => m * ∫ v, v i * v j * f v
    (∀ i j, Integrable (fun v => v i * v j * f v) volume) ∧
    ∀ i j, T i j = m * n * u i * u j + P i j
    := by
  intro n Γ u P T
  have hs := (MathlibExt.Physics.velocity_moments (S := Unit)
    (fun _ => m) (fun _ => 0) (fun _ => f) (fun _ => hf)
    (fun _ => hf_nonneg) (fun _ => hf_integrable) (fun _ => hf_second)).2.2 ()
  obtain ⟨_, hfirst, _, U, Q, p, hU, hcenter, _⟩ := hs
  have hcentered (i j : Fin 3) :
      Integrable (fun v => (v i - u i) * (v j - u j) * f v) volume := by
    simpa only [hU hn_pos i, hU hn_pos j] using (hcenter hn_pos i j).1
  have hraw (i j : Fin 3) : Integrable (fun v => v i * v j * f v) volume := by
    have h := (((hcentered i j).add ((hfirst j).const_mul (u i))).add
      ((hfirst i).const_mul (u j))).sub (hf_integrable.const_mul (u i * u j))
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    change (v i - u i) * (v j - u j) * f v + u i * (v j * f v) +
      u j * (v i * f v) - u i * u j * f v = v i * v j * f v
    ring
  refine ⟨hraw, fun i j => ?_⟩
  have hexpand : (fun v => (v i - u i) * (v j - u j) * f v) =
      (fun v => v i * v j * f v - u i * (v j * f v) -
        u j * (v i * f v) + (u i * u j) * f v) := by
    funext v
    ring
  have hint : (∫ v, (v i - u i) * (v j - u j) * f v) =
      (∫ v, v i * v j * f v) - u i * Γ j - u j * Γ i + u i * u j * n := by
    rw [hexpand]
    have hsub : Integrable
        (fun v => v i * v j * f v - u i * (v j * f v)) volume :=
      (hraw i j).sub ((hfirst j).const_mul (u i))
    have hsub' : Integrable
        (fun v => v i * v j * f v - u i * (v j * f v) - u j * (v i * f v))
        volume := hsub.sub ((hfirst i).const_mul (u j))
    have hadd := integral_add hsub' (hf_integrable.const_mul (u i * u j))
    rw [integral_sub hsub ((hfirst i).const_mul (u j)),
      integral_sub (hraw i j) ((hfirst j).const_mul (u i))] at hadd
    simpa only [integral_const_mul] using hadd
  have hmean (k : Fin 3) : n * u k = Γ k := by
    change n * (Γ k / n) = Γ k
    exact mul_div_cancel₀ _ (ne_of_gt hn_pos)
  change m * (∫ v, v i * v j * f v) =
    m * n * u i * u j + m * (∫ v, (v i - u i) * (v j - u j) * f v)
  rw [hint, ← hmean i, ← hmean j]
  ring

end WantedExt.Physics
