/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.ElasticSeismicWaves

/-!
# Gassmann fluid substitution

In the isotropic undrained Biot–Willis model, saturation raises the bulk modulus at most
up to the mineral modulus and preserves the shear modulus. `gassmann_moduli_and_wave_speeds`
gives both moduli and the low-frequency wave speeds without a sign condition on dry shear.
`gassmann_poroelastic_fluid_substitution` gives the scalar stress law and positive speeds for
positive dry shear.
-/

namespace WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted

noncomputable section

/-- The Biot–Willis coefficient $\alpha = 1 - K_{\mathrm{dry}}/K_0$ for real frame and mineral
bulk moduli. Division by zero gives zero.

Source: `biotWillis` from
`WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted`. -/
public def biotWillis (Kdry K0 : ℝ) : ℝ := 1 - Kdry / K0

/-- The Biot modulus for real dry, mineral and fluid bulk moduli and porosity $\phi$ is
$M = 1/(\phi/K_{\mathrm{fl}} + (\alpha - \phi)/K_0)$, where $\alpha = 1 - K_{\mathrm{dry}}/K_0$.
Division by zero gives zero.

Source: `biotModulus` from
`WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted`. -/
public def biotModulus (Kdry K0 Kfl φ : ℝ) : ℝ :=
  1 / (φ / Kfl + (biotWillis Kdry K0 - φ) / K0)

/-- The Gassmann bulk modulus $K_{\mathrm{dry}} + \alpha^2 M$ for real dry, mineral and fluid
bulk moduli and porosity $\phi$, with $\alpha = 1 - K_{\mathrm{dry}}/K_0$ and
$M = 1/(\phi/K_{\mathrm{fl}} + (\alpha - \phi)/K_0)$. Division by zero gives zero.

Source: `gassmannKsat` from
`WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted`. -/
public def gassmannKsat (Kdry K0 Kfl φ : ℝ) : ℝ :=
  Kdry + biotWillis Kdry K0 ^ 2 * biotModulus Kdry K0 Kfl φ

/-- Principal stress at volume strain $\varepsilon$ and principal strain $e$ for the
isotropic undrained model. For dry moduli $K_{\mathrm{dry}},\mu_{\mathrm{dry}}$, mineral and
fluid bulk moduli $K_0,K_{\mathrm{fl}}$ and porosity $\phi$, put
$\alpha = 1 - K_{\mathrm{dry}}/K_0$ and $M = 1/(\phi/K_{\mathrm{fl}} + (\alpha-\phi)/K_0)$.
The stress is $K_{\mathrm{dry}}\varepsilon - \alpha p + 2\mu_{\mathrm{dry}}(e - \varepsilon/3)$
with pore pressure $p = -\alpha\varepsilon M$. All inputs are real; division by zero gives zero. -/
public def undrainedPrincipalStress (Kdry K0 Kfl φ μdry ε e : ℝ) : ℝ :=
  let α := biotWillis Kdry K0
  let p := -(α * ε) * biotModulus Kdry K0 Kfl φ
  Kdry * ε - α * p + 2 * μdry * (e - ε / 3)

/-- **Gassmann's saturated moduli and wave speeds.** In the linear poroelastic model, the
rock and its single mineral are homogeneous and isotropic. The connected pores contain an
inviscid fluid of zero shear modulus. Loading is quasistatic and undrained: the fluid pressure
equilibrates throughout the sample, with no fluid exchange at the boundary. Take bulk moduli
$0 < K_{\mathrm{dry}} < K_0$ and $0 < K_{\mathrm{fl}} \le K_0$ for the dry frame, mineral
and fluid, porosity $0 < \phi < 1$, arbitrary real dry shear modulus $\mu_{\mathrm{dry}}$ and
positive grain and fluid densities $\rho_0, \rho_{\mathrm{fl}}$. Then
$\alpha = 1 - K_{\mathrm{dry}}/K_0$, $1/M = \phi/K_{\mathrm{fl}} + (\alpha - \phi)/K_0$,
and both $M$ and $\rho = (1 - \phi)\rho_0 + \phi\rho_{\mathrm{fl}}$ are positive.

At volume strain $\varepsilon$, zero fluid increment $\alpha\varepsilon + p/M = 0$ is
equivalent to $p = -\alpha\varepsilon M$. At this pressure, write $\sigma(\varepsilon,e)$ for
$K_{\mathrm{dry}}\varepsilon - \alpha p + 2\mu_{\mathrm{dry}}(e - \varepsilon/3)$, the principal
stress at principal strain $e$. The saturated shear modulus measured by half the axial–lateral
stress difference at unit uniaxial strain, $\mu = (\sigma(1,1)-\sigma(1,0))/2$, equals
$\mu_{\mathrm{dry}}$. For every $\varepsilon,e$ the stress is
$K\varepsilon + 2\mu(e - \varepsilon/3)$, with saturated bulk modulus
$K = K_{\mathrm{dry}} + \alpha^2 M = K_{\mathrm{dry}} + (1-K_{\mathrm{dry}}/K_0)^2/\Delta$,
$\Delta = \phi/K_{\mathrm{fl}} + (1-\phi)/K_0 - K_{\mathrm{dry}}/K_0^2$.
Then $K_{\mathrm{dry}} \le K \le K_0$ and, if $K_{\mathrm{fl}} \ne K_0$,
$K/(K_0-K) = K_{\mathrm{dry}}/(K_0-K_{\mathrm{dry}}) + K_{\mathrm{fl}}/(\phi(K_0-K_{\mathrm{fl}}))$.

The low-frequency speeds $V_P = \sqrt{\sigma(1,1)/\rho}$ and $V_S = \sqrt{\mu/\rho}$ are
$\sqrt{(K+4\mu_{\mathrm{dry}}/3)/\rho}$ and $\sqrt{\mu_{\mathrm{dry}}/\rho}$, respectively.
The real square root is zero on negative inputs. For $\mu_{\mathrm{dry}} \ge 0$, both squared
speeds equal the respective radicands.

Source: ATLAS, *Gassmann's poroelastic fluid-substitution theorem* (moduli, bounds and speeds).
The stress and speed identities are derived here in the constitutive model. -/
public theorem gassmann_moduli_and_wave_speeds
    (Kdry K0 Kfl φ μdry ρ0 ρfl : ℝ) (hKdry : 0 < Kdry) (hK0 : Kdry < K0)
    (hKfl : 0 < Kfl) (hKflK0 : Kfl ≤ K0) (hφ : 0 < φ) (hφ1 : φ < 1)
    (hρ0 : 0 < ρ0) (hρfl : 0 < ρfl) :
    let α := biotWillis Kdry K0
    let M := biotModulus Kdry K0 Kfl φ
    let Ksat := gassmannKsat Kdry K0 Kfl φ
    let σ := undrainedPrincipalStress Kdry K0 Kfl φ μdry
    let μsat := (σ 1 1 - σ 1 0) / 2
    let ρsat := (1 - φ) * ρ0 + φ * ρfl
    let VP := Real.sqrt (σ 1 1 / ρsat)
    let VS := Real.sqrt (μsat / ρsat)
    α = 1 - Kdry / K0 ∧ 1 / M = φ / Kfl + (α - φ) / K0 ∧ 0 < M ∧ 0 < ρsat ∧
    (∀ ε p : ℝ, α * ε + p / M = 0 ↔ p = -(α * ε) * M) ∧
    μsat = μdry ∧ (∀ ε e, σ ε e = Ksat * ε + 2 * μsat * (e - ε / 3)) ∧
    Ksat = Kdry + α ^ 2 * M ∧
    Ksat = Kdry + (1 - Kdry / K0) ^ 2 / (φ / Kfl + (1 - φ) / K0 - Kdry / K0 ^ 2) ∧
    (Kfl ≠ K0 → Ksat / (K0 - Ksat) = Kdry / (K0 - Kdry) + Kfl / (φ * (K0 - Kfl))) ∧
    Kdry ≤ Ksat ∧ Ksat ≤ K0 ∧
    VP = Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ∧ VS = Real.sqrt (μdry / ρsat) ∧
    (0 ≤ μdry → VP ^ 2 = (Ksat + 4 / 3 * μdry) / ρsat ∧ VS ^ 2 = μdry / ρsat) := by
  intro α M Ksat σ μsat ρsat VP VS
  have h0 := hKdry.trans hK0
  have hα : 0 < α := sub_pos.mpr ((div_lt_one h0).mpr hK0)
  have hρ : 0 < ρsat := add_pos (mul_pos (sub_pos.mpr hφ1) hρ0) (mul_pos hφ hρfl)
  let δ := φ * (K0 - Kfl) / Kfl
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hφ.le (sub_nonneg.mpr hKflK0)) hKfl.le
  have hsum := add_pos_of_pos_of_nonneg hα hδ
  have hMform : M = K0 / (α + δ) := by
    have h : φ / Kfl + (α - φ) / K0 = (α + δ) / K0 := by
      unfold δ
      field_simp
      ring
    change 1 / (φ / Kfl + (α - φ) / K0) = _
    rw [h, one_div_div]
  have hM : 0 < M := hMform ▸ div_pos h0 hsum
  have hK : Ksat = Kdry + α ^ 2 * M := rfl
  have hlower : Kdry ≤ Ksat := hK.symm ▸ le_add_of_nonneg_right (by positivity)
  have hdry : K0 - Kdry = α * K0 := by
    change K0 - Kdry = (1 - Kdry / K0) * K0
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
  have hgap : K0 - Ksat = (K0 - Kdry) * δ / (α + δ) := by
    rw [hK, ← sub_sub, hdry, hMform]
    field_simp
    ring
  have hμ : μsat = μdry := by
    unfold μsat σ undrainedPrincipalStress
    ring
  have hσ (ε e : ℝ) : σ ε e = Ksat * ε + 2 * μsat * (e - ε / 3) := by
    rw [hK, hμ]
    change Kdry * ε - α * (-(α * ε) * M) + 2 * μdry * (e - ε / 3) = _
    ring
  have hP : VP = Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) := by
    have hax : σ 1 1 = Ksat + 4 / 3 * μdry := by rw [hσ, hμ]; ring
    unfold VP
    rw [hax]
  have hS : VS = Real.sqrt (μdry / ρsat) := by unfold VS; rw [hμ]
  refine ⟨rfl, one_div_one_div _, hM, hρ, ?_, hμ, hσ, hK, ?_, ?_, hlower, ?_, hP, hS, ?_⟩
  · intro ε p
    rw [add_comm, eq_neg_iff_add_eq_zero.symm, div_eq_iff hM.ne']
  · have hden : φ / Kfl + (α - φ) / K0 = φ / Kfl + (1 - φ) / K0 - Kdry / K0 ^ 2 := by
      unfold α biotWillis
      ring
    rw [hK, ← hden, div_eq_mul_one_div]
    rfl
  · intro hne
    have hδ' : 0 < δ := div_pos (mul_pos hφ (sub_pos.mpr (lt_of_le_of_ne hKflK0 hne))) hKfl
    have hgap' : 0 < K0 - Ksat := by
      rw [hgap]
      exact div_pos (mul_pos (sub_pos.mpr hK0) hδ') hsum
    have ratio (x : ℝ) (hx : 0 < K0 - x) : x / (K0 - x) = K0 / (K0 - x) - 1 := by
      rw [div_eq_iff hx.ne', sub_mul, div_mul_cancel₀ _ hx.ne', one_mul, sub_sub_cancel]
    have hfluid : Kfl / (φ * (K0 - Kfl)) = 1 / δ := (one_div_div _ _).symm
    rw [ratio Ksat hgap', ratio Kdry (sub_pos.mpr hK0), hgap, hdry, hfluid]
    field_simp
    ring
  · apply sub_nonneg.mp
    rw [hgap]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hK0.le) hδ) hsum.le
  · intro hμdry
    rw [hP, hS, div_mul_eq_mul_div₀]
    exact ⟨EarthScience.elastic_p_wave_speed_sq (hKdry.le.trans hlower) hμdry hρ,
      EarthScience.elastic_s_wave_speed_sq hρ hμdry⟩

/-- **Gassmann's poroelastic fluid-substitution theorem.**
For $0 < K_{\mathrm{dry}} < K_0$, $0 < K_{\mathrm{fl}} \le K_0$, $\phi \in (0, 1)$,
$\mu_{\mathrm{dry}} > 0$ and densities $\rho_0, \rho_{\mathrm{fl}} > 0$, let $\alpha = 1 -
K_{\mathrm{dry}}/K_0$, $1/M = \phi/K_{\mathrm{fl}} + (\alpha - \phi)/K_0$ and $\rho_{\mathrm{sat}} =
(1 - \phi)\rho_0 + \phi\rho_{\mathrm{fl}}$: in the linear poroelastic (Biot–Willis) constitutive law
$\sigma = K_{\mathrm{dry}} \varepsilon - \alpha p$, $\zeta = \alpha \varepsilon + p/M$, undrained
loading ($\zeta = 0$) gives the bulk modulus $K_{\mathrm{sat}} = K_{\mathrm{dry}} + \alpha^2 M =
K_{\mathrm{dry}} + (1 - K_{\mathrm{dry}}/K_0)^2/\Delta$ with $\Delta = \phi/K_{\mathrm{fl}} + (1 -
\phi)/K_0 - K_{\mathrm{dry}}/K_0^2$; the equivalent form $K_{\mathrm{sat}}/(K_0 - K_{\mathrm{sat}})
= K_{\mathrm{dry}}/(K_0 - K_{\mathrm{dry}}) + K_{\mathrm{fl}}/(\phi(K_0 - K_{\mathrm{fl}}))$ holds
when $K_{\mathrm{fl}} \ne K_0$; $K_{\mathrm{dry}} \le K_{\mathrm{sat}} \le K_0$ and $M > 0$; and the
low-frequency speeds $V_P = \sqrt{(K_{\mathrm{sat}} + 4\mu_{\mathrm{dry}}/3)/\rho_{\mathrm{sat}}}$
and $V_S = \sqrt{\mu_{\mathrm{dry}}/\rho_{\mathrm{sat}}}$ are positive, with $\rho_{\mathrm{sat}}
V_P^2 = K_{\mathrm{sat}} + 4\mu_{\mathrm{dry}}/3$.

Sources:
- F. Gassmann, Über die Elastizität poröser Medien, *Vierteljahrsschrift der Naturforschenden
  Gesellschaft in Zürich* 96 (1951), pp. 1–23, credited for the formula for $K_{\mathrm{sat}}$, as
  presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge
  University Press (2009),
  [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.3, pp. 273–282
  (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University
  Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753),
  §6.3, pp. 273–282, for the formula for $K_{\mathrm{sat}}$, the bounds on
  $K_{\mathrm{sat}}$ and the wave speeds (not read; unverified). -/
public theorem gassmann_poroelastic_fluid_substitution
    (Kdry K0 Kfl φ μdry ρ0 ρfl : ℝ) (hKdry : 0 < Kdry) (hK0 : Kdry < K0)
    (hKfl : 0 < Kfl) (hKflK0 : Kfl ≤ K0) (hφ : 0 < φ) (hφ1 : φ < 1) (hμ : 0 < μdry)
    (hρ0 : 0 < ρ0) (hρfl : 0 < ρfl) :
    let α := biotWillis Kdry K0
    let M := biotModulus Kdry K0 Kfl φ
    let Ksat := gassmannKsat Kdry K0 Kfl φ
    let ρsat := (1 - φ) * ρ0 + φ * ρfl
    (∀ ε p σ : ℝ, α * ε + p / M = 0 → σ = Kdry * ε - α * p → σ = Ksat * ε) ∧
    Ksat = Kdry + (1 - Kdry / K0) ^ 2 / (φ / Kfl + (1 - φ) / K0 - Kdry / K0 ^ 2) ∧
    (Kfl ≠ K0 → Ksat / (K0 - Ksat) = Kdry / (K0 - Kdry) + Kfl / (φ * (K0 - Kfl))) ∧
    Kdry ≤ Ksat ∧ Ksat ≤ K0 ∧ 0 < M ∧
    0 < Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ∧ 0 < Real.sqrt (μdry / ρsat) ∧
    Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ^ 2 * ρsat = Ksat + 4 / 3 * μdry := by
  dsimp only
  obtain ⟨_, _, hM, hρ, hp, _, _, hK, hform, hratio, hlo, hhi, hP, _, hsq⟩ :=
    gassmann_moduli_and_wave_speeds Kdry K0 Kfl φ μdry ρ0 ρfl hKdry hK0 hKfl hKflK0 hφ hφ1 hρ0 hρfl
  have hpos := hKdry.trans_le hlo
  refine ⟨?_, hform, hratio, hlo, hhi, hM,
    Real.sqrt_pos.mpr (div_pos (add_pos hpos (by positivity)) hρ),
    Real.sqrt_pos.mpr (div_pos hμ hρ), ?_⟩
  · intro ε p σ hz hσ
    rw [hσ, (hp ε p).mp hz, hK]
    ring
  · rw [← hP, (hsq hμ.le).1, div_mul_cancel₀ _ hρ.ne']

end

end WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted
