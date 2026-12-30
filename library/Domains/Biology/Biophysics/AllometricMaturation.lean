/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Topology.Algebra.Order.Field
import Domains.Biology.Biophysics.Pharmacodynamics

/-!
# Allometric size scaling with sigmoid maturation

For a size descriptor $x > 0$, a constant $b$ and an exponent $a$, the allometric law
$y = b\,x^{a}$ equals $y_{\mathrm{ref}}\,(x/x_{\mathrm{ref}})^{a}$ for a standard patient of size
$x_{\mathrm{ref}} > 0$ with $y_{\mathrm{ref}} = b\,x_{\mathrm{ref}}^{a}$
(`allometric_eq_ref_mul_rpow`). For $E_{50} > 0$ and $\lambda > 0$, the sigmoid maturation
function $f(x) = x^{\lambda}/(x^{\lambda} + E_{50}^{\lambda})$, which is the Hill fraction
`MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill`, vanishes at $0$, equals $1/2$ at $E_{50}$, is
strictly increasing on $[0, \infty)$ and tends to $1$
(`hill_maturation_properties`). The combined clearance
$\theta\,(x/x_{\mathrm{ref}})^{0.75}\,f(\mathrm{PMA})/f(\mathrm{PMA}_{\mathrm{ref}})\cdot g$
(`clearance`, unfolded by `clearance_eq`) equals $\theta\,g$ at the reference size and
postmenstrual age, and equals $\theta$ when moreover $g$ is the age-decline factor
$e^{\kappa(\mathrm{AGE} - \mathrm{AGE}_{\mathrm{ref}})}$ at
$\mathrm{AGE} = \mathrm{AGE}_{\mathrm{ref}}$ (`clearance_of_ref`).
-/

public section

open Real Filter Topology
open MathlibExt.Biology.Dynamics.GoldbeterKoshland (hill)

namespace Domains.Biology.Biophysics.AllometricMaturation

/-- **Allometric clearance with sigmoid maturation.** Let $\theta$ be a real number, let $x > 0$
be a size descriptor (total body weight, fat-free mass or a volume) and $x_{\mathrm{ref}} > 0$ its
value for a standard patient, let $\mathrm{PMA} \ge 0$ be a postmenstrual age (or a postnatal age
plus 40 weeks) and $\mathrm{PMA}_{\mathrm{ref}} > 0$ its value for the standard patient, let
$E_{50} > 0$ and $\lambda > 0$, and let $g$ be a real number collecting the effects of other
covariates, such as age-decline factors $e^{\kappa(\mathrm{AGE} - \mathrm{AGE}_{\mathrm{ref}})}$
and comedication effects. With the sigmoid maturation function
$f(u) = u^{\lambda}/(u^{\lambda} + E_{50}^{\lambda})$ for $u \ge 0$, the clearance is

$$\mathrm{CL} = \theta\Big(\frac{x}{x_{\mathrm{ref}}}\Big)^{0.75}\,
\frac{f(\mathrm{PMA})}{f(\mathrm{PMA}_{\mathrm{ref}})}\,g.$$

The repository page gives no DOI or URL for the paper of D. J. Eleveld, P. Colin, A. R. Absalom and
M. M. R. F. Struys.

Source: as defined on the repository page
[Allometric size scaling with sigmoid maturation](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pharmacokinetics/allometric-scaling-of-pharmacokinetic-parameters/allometric-size-scaling-with-sigmoid-maturation.md),
which credits [M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics
and pharmacodynamics of propofol* (section "Compartmental Modelling" and Table 2 (Eleveld model
equations))][sahinovic2018clinical] (not read; unverified), and D. J. Eleveld, P. Colin,
A. R. Absalom and M. M. R. F. Struys, *Pharmacokinetic–pharmacodynamic model for propofol for broad
application in anaesthesia and sedation*, British Journal of Anaesthesia 120 (2018)
(not read; unverified) -/
noncomputable def clearance (θ : ℝ) (x xRef : Set.Ioi (0 : ℝ)) (pma : Set.Ici (0 : ℝ))
    (pmaRef E₅₀ lam : Set.Ioi (0 : ℝ)) (g : ℝ) : ℝ :=
  θ * ((x : ℝ) / xRef) ^ (0.75 : ℝ) * (hill lam E₅₀ pma / hill lam E₅₀ pmaRef) * g

-- The combined clearance unfolded to the formula of the repository page.
theorem clearance_eq (θ : ℝ) (x xRef : Set.Ioi (0 : ℝ)) (pma : Set.Ici (0 : ℝ))
    (pmaRef E₅₀ lam : Set.Ioi (0 : ℝ)) (g : ℝ) :
    clearance θ x xRef pma pmaRef E₅₀ lam g =
      θ * ((x : ℝ) / xRef) ^ (0.75 : ℝ) *
        (((pma : ℝ) ^ (lam : ℝ) / ((pma : ℝ) ^ (lam : ℝ) + (E₅₀ : ℝ) ^ (lam : ℝ))) /
          ((pmaRef : ℝ) ^ (lam : ℝ) / ((pmaRef : ℝ) ^ (lam : ℝ) + (E₅₀ : ℝ) ^ (lam : ℝ)))) * g := by
  rw [clearance, hill, hill, add_comm ((E₅₀ : ℝ) ^ (lam : ℝ)),
    add_comm ((E₅₀ : ℝ) ^ (lam : ℝ))]

/-- **Allometric law referenced to a standard patient.** Let $b$ and $a$ be real numbers, let
$x > 0$ be a size descriptor, and let a standard patient have size $x_{\mathrm{ref}} > 0$ and
parameter $y_{\mathrm{ref}} = b\,x_{\mathrm{ref}}^{a}$. Then the allometric law $y = b\,x^{a}$
reads $y = y_{\mathrm{ref}}\,(x/x_{\mathrm{ref}})^{a}$.

The proof rewrites $(x/x_{\mathrm{ref}})^{a}$ with `Real.div_rpow`.

Source: as stated on the repository page
[Allometric size scaling with sigmoid maturation](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pharmacokinetics/allometric-scaling-of-pharmacokinetic-parameters/allometric-size-scaling-with-sigmoid-maturation.md),
which credits [M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics
and pharmacodynamics of propofol* (section "Compartmental Modelling" and Table 2 (Eleveld model
equations))][sahinovic2018clinical] (not read; unverified) -/
theorem allometric_eq_ref_mul_rpow {b a x xRef yRef : ℝ} (hx : 0 < x) (hxRef : 0 < xRef)
    (hyRef : yRef = b * xRef ^ a) : b * x ^ a = yRef * (x / xRef) ^ a := by
  have h : xRef ^ a ≠ 0 := (Real.rpow_pos_of_pos hxRef a).ne'
  rw [hyRef, Real.div_rpow hx.le hxRef.le]
  field_simp

/-- **Sigmoid maturation function.** Let $E_{50} > 0$ and $\lambda > 0$, and let
$f(u) = u^{\lambda}/(u^{\lambda} + E_{50}^{\lambda})$ for $u \ge 0$. Then $f(0) = 0$,
$f(E_{50}) = 1/2$, $f$ is strictly increasing on $[0, \infty)$, and $f(u) \to 1$ as $u \to \infty$.

Here $f$ is the Hill fraction `MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill`, and the four
claims are `MathlibExt.Biology.Biophysics.Pharmacodynamics.response_at_zero`, `response_at_half`,
`response_strictMonoOn` and `response_tendsto` for the baseline $E_0 = 0$ and the maximal increment
$E_{\max} = 1$.

Source: as stated on the repository page
[Allometric size scaling with sigmoid maturation](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pharmacokinetics/allometric-scaling-of-pharmacokinetic-parameters/allometric-size-scaling-with-sigmoid-maturation.md),
which credits [M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics
and pharmacodynamics of propofol* (section "Compartmental Modelling" and Table 2 (Eleveld model
equations))][sahinovic2018clinical] (not read; unverified) -/
theorem hill_maturation_properties {E₅₀ lam : ℝ} (hE : 0 < E₅₀) (hlam : 0 < lam) :
    hill lam E₅₀ 0 = 0 ∧ hill lam E₅₀ E₅₀ = 1 / 2 ∧ StrictMonoOn (hill lam E₅₀) (Set.Ici 0) ∧
      Tendsto (hill lam E₅₀) atTop (𝓝 1) := by
  open MathlibExt.Biology.Biophysics.Pharmacodynamics in
  have h : hill lam E₅₀ = response 0 1 E₅₀ lam := by
    funext u
    rw [response_eq, hill, zero_add, one_mul]
  open MathlibExt.Biology.Biophysics.Pharmacodynamics in
  refine ⟨by rw [h]; exact response_at_zero hE hlam zero_le_one, ?_, ?_, ?_⟩
  · rw [h, response_at_half hE hlam zero_le_one, zero_add]
  · rw [h]
    exact response_strictMonoOn hE hlam one_pos
  · rw [h]
    simpa using response_tendsto (E0 := 0) hE hlam zero_le_one

/-- **Clearance of the standard patient.** Let $\theta$ and $g$ be real numbers, let $x > 0$,
$x_{\mathrm{ref}} > 0$, $\mathrm{PMA} \ge 0$, $\mathrm{PMA}_{\mathrm{ref}} > 0$, $E_{50} > 0$ and
$\lambda > 0$, let $f(u) = u^{\lambda}/(u^{\lambda} + E_{50}^{\lambda})$ for $u \ge 0$, and let

$$\mathrm{CL} = \theta\Big(\frac{x}{x_{\mathrm{ref}}}\Big)^{0.75}\,
\frac{f(\mathrm{PMA})}{f(\mathrm{PMA}_{\mathrm{ref}})}\,g$$

be the allometric clearance with sigmoid maturation. Suppose that $x = x_{\mathrm{ref}}$ and
$\mathrm{PMA} = \mathrm{PMA}_{\mathrm{ref}}$. Then $\mathrm{CL} = \theta\,g$. If moreover
$g = e^{\kappa(\mathrm{AGE} - \mathrm{AGE}_{\mathrm{ref}})}$ is an age-decline factor with $\kappa$
real and $\mathrm{AGE} = \mathrm{AGE}_{\mathrm{ref}}$, then $\mathrm{CL} = \theta$.

Source: Derived here from the repository page
[Allometric size scaling with sigmoid maturation](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pharmacokinetics/allometric-scaling-of-pharmacokinetic-parameters/allometric-size-scaling-with-sigmoid-maturation.md),
which credits [M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics
and pharmacodynamics of propofol* (section "Compartmental Modelling" and Table 2 (Eleveld model
equations))][sahinovic2018clinical] (not read; unverified) -/
theorem clearance_of_ref (θ : ℝ) (x xRef : Set.Ioi (0 : ℝ)) (pma : Set.Ici (0 : ℝ))
    (pmaRef E₅₀ lam : Set.Ioi (0 : ℝ)) (g : ℝ) (hx : (x : ℝ) = xRef)
    (hpma : (pma : ℝ) = pmaRef) :
    clearance θ x xRef pma pmaRef E₅₀ lam g = θ * g ∧
      ∀ κ age ageRef : ℝ, age = ageRef →
        clearance θ x xRef pma pmaRef E₅₀ lam (Real.exp (κ * (age - ageRef))) = θ := by
  have hpos : 0 < hill (lam : ℝ) E₅₀ pmaRef := by
    have h1 : 0 < (pmaRef : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos pmaRef.2 _
    have h2 : 0 < (E₅₀ : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos E₅₀.2 _
    rw [hill]
    positivity
  have key (g' : ℝ) : clearance θ x xRef pma pmaRef E₅₀ lam g' = θ * g' := by
    rw [clearance, hx, hpma, div_self xRef.2.ne', Real.one_rpow, div_self hpos.ne', mul_one,
      mul_one]
  refine ⟨key g, fun κ age ageRef hage ↦ ?_⟩
  rw [key, hage, sub_self, mul_zero, Real.exp_zero, mul_one]

end Domains.Biology.Biophysics.AllometricMaturation
