/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Compton scattering energy relation

A photon of energy `E` scattered through the angle `θ` by a free electron of mass `m` at rest
leaves with energy `E' = E / (1 + (E / (m c²)) (1 - cos θ))`. The momentum balance, multiplied
by `c` and squared, gives `c² ‖pₑ‖² = E² + E'² - 2 E E' cos θ` for the electron's momentum `pₑ`.
With the energy balance and the electron's energy–momentum relation this gives
`m c² (E - E') = E E' (1 - cos θ)`, from which the energy, wavelength-shift and recoil-energy
relations follow.
-/

open Set

namespace WantedExt.Physics

open Real InnerProductGeometry

-- The momentum balance, multiplied by `c` and squared.
private lemma sq_mul_norm_sq_of_momentum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {c E E' : ℝ} (hc : c ≠ 0) {e e' pₑ : V} (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    c ^ 2 * ‖pₑ‖ ^ 2 = E ^ 2 + E' ^ 2 - 2 * E * E' * cos (angle e e') := by
  have hp : pₑ = (E / c) • e - (E' / c) • e' := by
    rw [hMomentum]
    abel
  rw [hp, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    inner_eq_cos_angle_of_norm_eq_one he he', he, he', Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]
  field_simp
  ring

-- Conservation of energy and momentum give `m c² (E - E') = E E' (1 - cos θ)`.
private lemma compton_balance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m c E E' : ℝ} (hc : c ≠ 0) {e e' pₑ : V} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    m * c ^ 2 * (E - E') = E * E' * (1 - cos (angle e e')) := by
  have hp := sq_mul_norm_sq_of_momentum hc he he' hMomentum
  have hsq : (m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2 = (E + m * c ^ 2 - E') ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2)]
    congr 1
    linarith
  linear_combination (-1 / 2 : ℝ) * hsq + (1 / 2 : ℝ) * hp

/-- **The Compton scattering energy relation, general form.** Let $m$, $c$ and $E$ be positive
real numbers, let $h$, $E'$ and $\theta$ be real numbers, and let $e$, $e'$ and $p_e$ be vectors
of $\mathbb{R}^3$, where $e$ and $e'$ are unit vectors and $\theta$ is the angle between them.
Suppose that $E + mc^2 = E' + \sqrt{(mc^2)^2 + c^2 \lVert p_e \rVert^2}$ and
$(E/c)\,e = (E'/c)\,e' + p_e$. Then

* $E' = E/\bigl(1 + (E/(mc^2))(1 - \cos\theta)\bigr)$ and
  $1/E' - 1/E = (1 - \cos\theta)/(mc^2)$;
* $hc/E' - hc/E = (h/(mc))(1 - \cos\theta)$;
* $\sqrt{(mc^2)^2 + c^2 \lVert p_e \rVert^2} - mc^2 = E - E'$, and the function
  $\varphi \mapsto E - E/\bigl(1 + (E/(mc^2))(1 - \cos\varphi)\bigr)$ takes the value $0$ at
  $\varphi = 0$ and is strictly increasing on $[0, \pi]$.

No sign is assumed for $h$ or $E'$, and no range for $\theta$ beyond its being the angle between
$e$ and $e'$.

Source: derived here. -/
public theorem compton_scattering_energy_of_conservation {m c h E E' θ : ℝ} (hm : 0 < m)
    (hc : 0 < c) (hE : 0 < E) (e e' pₑ : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (hangle : angle e e' = θ)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    (E' = E / (1 + (E / (m * c ^ 2)) * (1 - cos θ)) ∧
      1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2)) ∧
    (h * c / E' - h * c / E = h / (m * c) * (1 - cos θ)) ∧
    (√((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) - m * c ^ 2 = E - E' ∧
      E - E / (1 + (E / (m * c ^ 2)) * (1 - cos 0)) = 0 ∧
      StrictMonoOn (fun φ : ℝ => E - E / (1 + (E / (m * c ^ 2)) * (1 - cos φ))) (Icc 0 π)) := by
  have hbal := compton_balance hc.ne' he he' hEnergy hMomentum
  rw [hangle] at hbal
  have hmc : 0 < m * c ^ 2 := by positivity
  have hk : 0 < E / (m * c ^ 2) := by positivity
  -- The denominator `1 + (E / (m c²)) (1 - cos φ)` is at least `1`.
  have hden : ∀ φ : ℝ, 1 ≤ 1 + E / (m * c ^ 2) * (1 - cos φ) := fun φ => by
    have := mul_nonneg hk.le (sub_nonneg.2 (cos_le_one φ))
    linarith
  have hE'0 : E' ≠ 0 := by
    rintro rfl
    have : m * c ^ 2 * E = 0 := by linear_combination hbal
    exact (mul_pos hmc hE).ne' this
  have hinv : 1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2) := by
    field_simp
    linear_combination hbal
  refine ⟨⟨?_, hinv⟩, ?_, by linarith, by simp, ?_⟩
  · rw [eq_div_iff ((hden θ).trans_lt' one_pos).ne']
    field_simp
    linear_combination -hbal
  · rw [show h * c / E' - h * c / E = h * c * (1 / E' - 1 / E) by ring, hinv]
    field_simp
  · intro φ₁ hφ₁ φ₂ hφ₂ hlt
    have hcos : cos φ₂ < cos φ₁ := strictAntiOn_cos hφ₁ hφ₂ hlt
    have hd : 1 + E / (m * c ^ 2) * (1 - cos φ₁) < 1 + E / (m * c ^ 2) * (1 - cos φ₂) := by
      nlinarith
    have := div_lt_div_of_pos_left hE ((hden φ₁).trans_lt' one_pos) hd
    simp only
    linarith

-- `hh`, `hE'` and `hθ` are not needed: see `compton_scattering_energy_of_conservation`.
set_option linter.unusedVariables false in
/-- Let `m > 0` be the electron mass, `c > 0` the speed of light and `h > 0` Planck's constant. A
photon with energy `E > 0` and momentum `(E / c) • e`, for a unit vector `e` of `ℝ³`, collides
elastically with a free electron at rest. After the collision the photon has energy `E' > 0` and
momentum `(E' / c) • e'`, for a unit vector `e'` whose angle to `e` is `θ ∈ [0, π]`, and the
electron has momentum `pₑ` and energy `Eₑ = √((m c²)² + c² ‖pₑ‖²)`. Total energy
`E + m c² = E' + Eₑ` and total momentum `(E / c) • e = (E' / c) • e' + pₑ` are conserved. Then

* `E' = E / (1 + (E / (m c²)) (1 - cos θ))` and `1 / E' - 1 / E = (1 - cos θ) / (m c²)`;
* with `λ = h c / E` and `λ' = h c / E'`, the Compton shift is `λ' - λ = (h / (m c)) (1 - cos θ)`;
* the electron's kinetic energy is `Eₑ - m c² = E - E'`, and, as a function of the scattering angle
  by the first item, `θ ↦ E - E / (1 + (E / (m c²)) (1 - cos θ))` is `0` at `θ = 0` and strictly
  increasing on `[0, π]`.

The electron's binding energy is neglected: the target is free and at rest.

Source: MIT Department of Physics, *Compton Scattering* (Junior Lab guide, 8.13–8.14), Eq. (1) and
Eq. (C4); A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*,
Physical Review 21 (1923), 483–502. -/
@[nolint unusedArguments]
public theorem compton_scattering_energy {m c h E E' θ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hh : 0 < h) (hE : 0 < E) (hE' : 0 < E') (e e' pₑ : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hθ : θ ∈ Icc 0 π) (hangle : angle e e' = θ)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    (E' = E / (1 + (E / (m * c ^ 2)) * (1 - cos θ)) ∧
      1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2)) ∧
    (h * c / E' - h * c / E = h / (m * c) * (1 - cos θ)) ∧
    (√((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) - m * c ^ 2 = E - E' ∧
      E - E / (1 + (E / (m * c ^ 2)) * (1 - cos 0)) = 0 ∧
      StrictMonoOn (fun φ : ℝ => E - E / (1 + (E / (m * c ^ 2)) * (1 - cos φ))) (Icc 0 π)) :=
  compton_scattering_energy_of_conservation hm hc hE e e' pₑ he he' hangle hEnergy hMomentum

end WantedExt.Physics
