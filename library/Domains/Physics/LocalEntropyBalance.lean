/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local entropy balance for a multicomponent fluid

Continuity gives `ρ D(1/ρ) = div velocity`. Substitution in the Gibbs relation cancels the pressure
work; differentiating the entropy flux then separates the heat, diffusion, and viscous
contributions to production.

## References

* [S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics*
  (1962, Ch. III, §§2–3, Eqs. (15)–(23))][deGrootMazur1962] (not read; unverified)
* [S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics*
  (1984 reprint, Ch. III, §§2–3, Eqs. (15)–(23))][deGrootMazur1984] (not read; unverified)
* [I. Prigogine, *Introduction to Thermodynamics of Irreversible Processes*
  (3rd ed., Ch. III)][prigogine1967irreversible] (not read; unverified)
* [H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*
  (2nd ed., Ch. 14)][callen1985thermodynamics] (not read; unverified)
-/

namespace WantedExt.Physics

open scoped BigOperators

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => ℝ × Space

@[expose] public section

/-- Material derivative `∂ₜf + v·∇ₓf` of a specific scalar quantity `f` in the
barycentric frame with velocity `v`: the time derivative at fixed position plus the
convective term, the inner product of `v` with the spatial gradient `∇ₓf`. -/
public noncomputable def entropyMaterialDeriv (velocity : Event → Space) (f : Event → ℝ)
    (z : Event) : ℝ :=
  deriv (fun t => f (t, z.2)) z.1 +
    inner ℝ (velocity z) (gradient (fun x => f (z.1, x)) z.2)

/-- Spatial divergence `Σᵢ ∂ᵢFᵢ` of a vector field `F` in an orthonormal Cartesian
frame, at fixed time: the sum over `i : Fin 3` of the `i`-th component of the Fréchet
derivative in the `i`-th basis direction. -/
public noncomputable def entropyDivergence (F : Event → Space) (z : Event) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fun x => F (z.1, x)) z.2 (EuclideanSpace.single i 1)) i

/-- Viscous power per unit volume `Σᵢⱼ Πᵢⱼ ∂ⱼvᵢ` at fixed time: the contraction of
the viscous stress tensor `Π` with the velocity gradient, summing `stress i j` times
the velocity-gradient entry `∂ⱼ velocityᵢ` over `i j : Fin 3`. -/
public noncomputable def entropyViscousPower (velocity : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ) (z : Event) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    stress z i j * (fderiv ℝ (fun x => velocity (z.1, x)) z.2 (EuclideanSpace.single j 1)) i

end

variable {z : Event} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma spaceSlice {f : Event → E} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun x => f (z.1, x)) z.2 :=
  hf.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt

private lemma timeSlice {f : Event → E} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun t => f (t, z.2)) z.1 :=
  hf.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2).differentiableAt

-- The two terms are the derivative of the field and the derivative of its scalar weight.
private lemma divergence_smul {a : Event → ℝ} {F : Event → Space}
    (ha : DifferentiableAt ℝ a z) (hF : DifferentiableAt ℝ F z) :
    entropyDivergence (fun w => a w • F w) z = a z * entropyDivergence F z +
      inner ℝ (F z) (gradient (fun x => a (z.1, x)) z.2) := by
  unfold entropyDivergence
  rw [fderiv_fun_smul (spaceSlice ha) (spaceSlice hF)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum, PiLp.inner_apply, Real.inner_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp [mul_comm]

private lemma divergence_add {F G : Event → Space} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    entropyDivergence (fun w => F w + G w) z = entropyDivergence F z + entropyDivergence G z := by
  simp only [entropyDivergence, fderiv_fun_add (spaceSlice hF) (spaceSlice hG), add_apply,
    PiLp.add_apply, Finset.sum_add_distrib]

private lemma divergence_sub {F G : Event → Space} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    entropyDivergence (fun w => F w - G w) z = entropyDivergence F z - entropyDivergence G z := by
  simp only [entropyDivergence, fderiv_fun_sub (spaceSlice hF) (spaceSlice hG), sub_apply,
    PiLp.sub_apply, Finset.sum_sub_distrib]

private lemma divergence_sum {K : ℕ} {F : Fin K → Event → Space}
    (hF : ∀ α, DifferentiableAt ℝ (F α) z) :
    entropyDivergence (fun w => ∑ α, F α w) z = ∑ α, entropyDivergence (F α) z := by
  simp only [entropyDivergence, fderiv_fun_sum (fun α _ => spaceSlice (hF α)),
    sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_comm

private lemma materialDeriv_comp {f : Event → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (velocity : Event → Space) (hf : DifferentiableAt ℝ f z) (hg : HasDerivAt g g' (f z)) :
    entropyMaterialDeriv velocity (fun w => g (f w)) z =
      g' * entropyMaterialDeriv velocity f z := by
  have ht := (hg.comp z.1 (timeSlice hf).hasDerivAt).deriv
  have hx := (hg.comp_hasFDerivAt z.2 (spaceSlice hf).hasFDerivAt).fderiv
  simp only [Function.comp_def] at ht hx
  simp [entropyMaterialDeriv, inner_gradient_right, ht, hx, mul_add]

-- Continuity converts the material derivative of specific volume to the velocity divergence.
private lemma volume_balance {ρ : Event → ℝ} {velocity : Event → Space}
    (hρ : ρ z ≠ 0) (hd : DifferentiableAt ℝ ρ z) (hv : DifferentiableAt ℝ velocity z)
    (hm : deriv (fun t => ρ (t, z.2)) z.1 + entropyDivergence (fun w => ρ w • velocity w) z = 0) :
    ρ z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z = entropyDivergence velocity z := by
  have hD : entropyMaterialDeriv velocity ρ z = -(ρ z * entropyDivergence velocity z) := by
    rw [divergence_smul hd hv] at hm
    unfold entropyMaterialDeriv
    linear_combination hm
  simp only [one_div, materialDeriv_comp velocity hd (hasDerivAt_inv hρ), hD]
  field_simp [hρ]

-- For an advected specific quantity, the extra product-rule terms are the mass balance.
private lemma conservative_transport {ρ s : Event → ℝ} {velocity : Event → Space}
    (hρ : DifferentiableAt ℝ ρ z) (hs : DifferentiableAt ℝ s z) (hv : DifferentiableAt ℝ velocity z)
    (hm : deriv (fun t => ρ (t, z.2)) z.1 + entropyDivergence (fun w => ρ w • velocity w) z = 0) :
    deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
      entropyDivergence (fun w => (ρ w * s w) • velocity w) z =
      ρ z * entropyMaterialDeriv velocity s z := by
  have hflux : (fun w => (ρ w * s w) • velocity w) = fun w => s w • (ρ w • velocity w) := by
    funext w
    rw [smul_smul, mul_comm]
  rw [hflux, divergence_smul (F := fun w => ρ w • velocity w) hs (hρ.smul hv), real_inner_smul_left,
    deriv_fun_mul (timeSlice hρ) (timeSlice hs)]
  unfold entropyMaterialDeriv
  linear_combination s z * hm

-- Distribute the reciprocal temperature over the flux before differentiating, so that the
-- gradient terms are precisely the heat and diffusion forces.
private lemma diffusive_flux_divergence {K : ℕ} {T : Event → ℝ} {μ : Fin K → Event → ℝ}
    {q : Event → Space} {J : Fin K → Event → Space} (hT : DifferentiableAt ℝ T z) (hz : T z ≠ 0)
    (hμ : ∀ α, DifferentiableAt ℝ (μ α) z) (hq : DifferentiableAt ℝ q z)
    (hJ : ∀ α, DifferentiableAt ℝ (J α) z) :
    entropyDivergence (fun w => (1 / T w) • (q w - ∑ α, μ α w • J α w)) z =
      (1 / T z) * (entropyDivergence q z - ∑ α, μ α z * entropyDivergence (J α) z) +
        inner ℝ (q z) (gradient (fun x => 1 / T (z.1, x)) z.2) -
        ∑ α, inner ℝ (J α z) (gradient (fun x => μ α (z.1, x) / T (z.1, x)) z.2) := by
  have ha : DifferentiableAt ℝ (fun w => 1 / T w) z := by
    simpa only [one_div] using hT.fun_inv hz
  have hb (α) : DifferentiableAt ℝ (fun w => μ α w / T w) z := by
    simpa only [div_eq_mul_inv] using (hμ α).fun_mul (hT.fun_inv hz)
  have hq' : DifferentiableAt ℝ (fun w => (1 / T w) • q w) z := ha.smul hq
  have hJ' (α) : DifferentiableAt ℝ (fun w => (μ α w / T w) • J α w) z := (hb α).smul (hJ α)
  have hflux : (fun w => (1 / T w) • (q w - ∑ α, μ α w • J α w)) =
      fun w => (1 / T w) • q w - ∑ α, (μ α w / T w) • J α w := by
    funext w
    simp [smul_sub, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm]
  rw [hflux, divergence_sub hq' (.fun_sum fun α _ => hJ' α), divergence_sum hJ',
    divergence_smul ha hq]
  have hweight (α) : μ α z / T z * entropyDivergence (J α) z =
      (1 / T z) * (μ α z * entropyDivergence (J α) z) := by ring
  simp only [divergence_smul (hb _) (hJ _), hweight, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

-- The pointwise calculation only needs nonzero density and temperature and the
-- differentiability hypotheses used in the product and chain rules.
private theorem local_entropy_balance_core
    {K : ℕ} {z : Event}
    {ρ e s T P : Event → ℝ} {velocity : Event → Space}
    {c μ : Fin K → Event → ℝ} {J : Fin K → Event → Space} {Jq : Event → Space}
    {stress : Event → Fin 3 → Fin 3 → ℝ}
    (hρ : ρ z ≠ 0) (hT : T z ≠ 0)
    (hρ_diff : DifferentiableAt ℝ ρ z)
    (hs_diff : DifferentiableAt ℝ s z)
    (hT_diff : DifferentiableAt ℝ T z)
    (hvelocity_diff : DifferentiableAt ℝ velocity z)
    (hμ_diff : ∀ α, DifferentiableAt ℝ (μ α) z)
    (hJ_diff : ∀ α, DifferentiableAt ℝ (J α) z)
    (hJq_diff : DifferentiableAt ℝ Jq z)
    (hmass : deriv (fun t => ρ (t, z.2)) z.1 +
      entropyDivergence (fun w => ρ w • velocity w) z = 0)
    (hspecies : ∀ α, ρ z * entropyMaterialDeriv velocity (c α) z =
      -entropyDivergence (J α) z)
    (henergy : ρ z * entropyMaterialDeriv velocity e z =
      -entropyDivergence Jq z - P z * entropyDivergence velocity z +
        entropyViscousPower velocity stress z)
    (hgibbs : T z * entropyMaterialDeriv velocity s z =
      entropyMaterialDeriv velocity e z +
        P z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z -
        ∑ α : Fin K, μ α z * entropyMaterialDeriv velocity (c α) z) :
    let v : Event → ℝ := fun w => 1 / ρ w
    let Js : Event → Space := fun w =>
      (1 / T w) • (Jq w - ∑ α : Fin K, μ α w • J α w)
    let Xq : Event → Space := fun w => gradient (fun x => 1 / T (w.1, x)) w.2
    let Xdiff : Fin K → Event → Space := fun α w =>
      -gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2
    let σs : Event → ℝ := fun w =>
      inner ℝ (Jq w) (gradient (fun x => 1 / T (w.1, x)) w.2) -
        (∑ α : Fin K,
          inner ℝ (J α w) (gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2)) +
        (1 / T w) * entropyViscousPower velocity stress w
    ρ z * entropyMaterialDeriv velocity v z = entropyDivergence velocity z ∧
    deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
      entropyDivergence (fun w => (ρ w * s w) • velocity w + Js w) z = σs z ∧
    σs z = inner ℝ (Jq z) (Xq z) +
      (∑ α : Fin K, inner ℝ (J α z) (Xdiff α z)) +
      (1 / T z) * entropyViscousPower velocity stress z := by
  dsimp only
  have hvol := volume_balance hρ hρ_diff hvelocity_diff hmass
  refine ⟨hvol, ?_, ?_⟩
  · -- Weight the species balances by their chemical potentials in the Gibbs relation.
    have hchem : ρ z * (∑ α, μ α z * entropyMaterialDeriv velocity (c α) z) =
        -(∑ α, μ α z * entropyDivergence (J α) z) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro α _
      linear_combination μ α z * hspecies α
    have hS : ρ z * entropyMaterialDeriv velocity s z =
        (-entropyDivergence Jq z + entropyViscousPower velocity stress z +
          ∑ α, μ α z * entropyDivergence (J α) z) / T z := by
      apply (eq_div_iff hT).2
      linear_combination ρ z * hgibbs + henergy + P z * hvol - hchem
    have hadv : DifferentiableAt ℝ (fun w => (ρ w * s w) • velocity w) z :=
      (hρ_diff.mul hs_diff).smul hvelocity_diff
    have hJs : DifferentiableAt ℝ (fun w => (1 / T w) • (Jq w - ∑ α, μ α w • J α w)) z := by
      simp only [one_div]
      exact (hT_diff.fun_inv hT).smul
        (hJq_diff.sub (.fun_sum fun α _ => (hμ_diff α).fun_smul (hJ_diff α)))
    rw [divergence_add hadv hJs, ← add_assoc,
      conservative_transport hρ_diff hs_diff hvelocity_diff hmass, hS,
      diffusive_flux_divergence hT_diff hT hμ_diff hJq_diff hJ_diff]
    ring
  · simp [inner_neg_right, Finset.sum_neg_distrib, sub_eq_add_neg]

-- The public model also specifies normalization and regularity of the undifferentiated
-- fields. Keep those named arguments in its interface, not in the calculation above.
set_option linter.unusedVariables.funArgs false in
/-- Local entropy balance and bilinear entropy production for a nonreacting finite-component
fluid in three-dimensional Euclidean space, from continuity, the species and internal-energy
balances, and the Gibbs relation along trajectories at the event. `velocity` is barycentric
velocity; `e`, `s`, `1 / ρ`, and `μ α` are specific internal energy, entropy, volume, and
chemical potentials. The species and internal-energy balances have no reaction or external
source terms. The specific Gibbs relation is assumed along fluid trajectories.

The conclusion gives the volume identity implied by mass conservation, the conservative entropy
balance with diffusive entropy flux `Js`, and production `σs` as heat and diffusion flux-force
products plus the viscous stress contraction. In this decomposition, the heat and diffusion
forces are `Xq` and `Xdiff`; this defines the forces used here but does not establish their
status in the literature.
All derivatives are spatial at fixed time except the time derivative in the material derivative
and in the conservative balances. Differentiability at the arbitrary event `z` is sufficient;
a smooth fluid satisfies these local hypotheses. `K > 0` makes the component family nonempty.
No momentum equation, no constitutive flux law (no Fick law), and no nonnegativity of entropy
production are asserted; Fick's laws are related reading, not hypotheses.

Sources: S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962;
Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23); I. Prigogine, *Introduction to
Thermodynamics of Irreversible Processes*, 3rd ed. (Interscience, 1967), Chapter III;
H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed.
(Wiley, 1985), Chapter 14. -/
@[nolint unusedArguments]
public theorem local_entropy_balance
    (K : ℕ) (hK : 0 < K) (z : Event)
    (ρ e s T P : Event → ℝ) (velocity : Event → Space)
    (c μ : Fin K → Event → ℝ) (J : Fin K → Event → Space) (Jq : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ)
    (hρ : 0 < ρ z) (hT : 0 < T z)
    (hρ_diff : DifferentiableAt ℝ ρ z)
    (he_diff : DifferentiableAt ℝ e z)
    (hs_diff : DifferentiableAt ℝ s z)
    (hT_diff : DifferentiableAt ℝ T z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hvelocity_diff : DifferentiableAt ℝ velocity z)
    (hc_diff : ∀ α, DifferentiableAt ℝ (c α) z)
    (hμ_diff : ∀ α, DifferentiableAt ℝ (μ α) z)
    (hJ_diff : ∀ α, DifferentiableAt ℝ (J α) z)
    (hJq_diff : DifferentiableAt ℝ Jq z)
    (hstress_diff : DifferentiableAt ℝ stress z)
    (hc_sum : ∑ α : Fin K, c α z = 1)
    (hJ_sum : ∑ α : Fin K, J α z = 0)
    (hmass : deriv (fun t => ρ (t, z.2)) z.1 +
      entropyDivergence (fun w => ρ w • velocity w) z = 0)
    (hspecies : ∀ α, ρ z * entropyMaterialDeriv velocity (c α) z =
      -entropyDivergence (J α) z)
    (henergy : ρ z * entropyMaterialDeriv velocity e z =
      -entropyDivergence Jq z - P z * entropyDivergence velocity z +
        entropyViscousPower velocity stress z)
    (hgibbs : T z * entropyMaterialDeriv velocity s z =
      entropyMaterialDeriv velocity e z +
        P z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z -
        ∑ α : Fin K, μ α z * entropyMaterialDeriv velocity (c α) z) :
    let v : Event → ℝ := fun w => 1 / ρ w
    let Js : Event → Space := fun w =>
      (1 / T w) • (Jq w - ∑ α : Fin K, μ α w • J α w)
    let Xq : Event → Space := fun w => gradient (fun x => 1 / T (w.1, x)) w.2
    let Xdiff : Fin K → Event → Space := fun α w =>
      -gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2
    let σs : Event → ℝ := fun w =>
      inner ℝ (Jq w) (gradient (fun x => 1 / T (w.1, x)) w.2) -
        (∑ α : Fin K,
          inner ℝ (J α w) (gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2)) +
        (1 / T w) * entropyViscousPower velocity stress w
    ρ z * entropyMaterialDeriv velocity v z = entropyDivergence velocity z ∧
    deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
      entropyDivergence (fun w => (ρ w * s w) • velocity w + Js w) z = σs z ∧
    σs z = inner ℝ (Jq z) (Xq z) +
      (∑ α : Fin K, inner ℝ (J α z) (Xdiff α z)) +
      (1 / T z) * entropyViscousPower velocity stress z :=
  local_entropy_balance_core hρ.ne' hT.ne' hρ_diff hs_diff hT_diff hvelocity_diff hμ_diff hJ_diff
    hJq_diff hmass hspecies henergy hgibbs

end WantedExt.Physics
