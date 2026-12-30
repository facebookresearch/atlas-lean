/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.LinearAlgebra.Matrix.Charpoly.PositiveEigenvalue
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ant–fungus mutualism model

The worker-ant biomass $A$ and the fungus-garden biomass $F$ of a young leaf-cutter ant colony
follow

$$\frac{dA}{dt} = (r_a F - d_a A)\,A, \qquad
\frac{dF}{dt} = \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F.$$

* `Params`: the positive parameters; `Params.field`: the vector field on the plane of states
  $(A, F)$; `Params.criticalLabour`: the critical division of labour
  $a_c = 4b\big((r_c r_a + d_f d_a)/(r_a r_f)\big)^2$; `Params.lowerAnts`, `Params.upperAnts`: the
  ant biomasses $\bar A \mp \sqrt{\bar A^2 - b/a}$ of the interior equilibria.
* `Params.equilibria_and_local_stability`: for all positive parameters, the equilibria are $(0,0)$
  and, when $a \ge a_c$, the interior states with ant biomass $\bar A \mp \sqrt{\bar A^2 - b/a}$,
  which are distinct and positive when $a > a_c$ and coincide when $a = a_c$; when $a > a_c$ the
  lower interior equilibrium is a saddle and unstable, and the upper one is locally exponentially
  stable.
-/

public section

noncomputable section

open Matrix Filter Topology Metric Set

namespace Domains.Biology.Ecology.AntFungusMutualism

/-- **Parameters of the ant–fungus mutualism model.** The model of a young leaf-cutter ant colony
has positive parameters: the ants' conversion $r_a$ of fungus into ant biomass, the
self-limitation rates $d_a$ of the ants and $d_f$ of the fungus, the fungus consumption rate
$r_c$, the maximal fungal growth $r_f$ driven by ant labour, the half-saturation constant $b$ and
the division of labour $a$.

Allowing any positive value of $a$ is introduced here; on the repository page $a = p^2 q(1-q)$ lies
in $[0, \tfrac14]$.

Source: as defined on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden*
(Section 3)][kang2011obligate] (not read; unverified). -/
structure Params where
  /-- The ants' conversion of fungus into ant biomass. -/
  ra : ℝ
  /-- The ants' self-limitation rate. -/
  da : ℝ
  /-- The fungus's self-limitation rate. -/
  df : ℝ
  /-- The fungus consumption rate. -/
  rc : ℝ
  /-- The maximal fungal growth driven by ant labour. -/
  rf : ℝ
  /-- The half-saturation constant. -/
  b : ℝ
  /-- The division of labour. -/
  a : ℝ
  /-- The conversion rate is positive. -/
  ra_pos : 0 < ra
  /-- The ants' self-limitation rate is positive. -/
  da_pos : 0 < da
  /-- The fungus's self-limitation rate is positive. -/
  df_pos : 0 < df
  /-- The consumption rate is positive. -/
  rc_pos : 0 < rc
  /-- The maximal fungal growth is positive. -/
  rf_pos : 0 < rf
  /-- The half-saturation constant is positive. -/
  b_pos : 0 < b
  /-- The division of labour is positive. -/
  a_pos : 0 < a

namespace Params

variable (p : Params)

/-- The fungal growth term `rf a A² / (b + a A²)`. -/
private def growth (A : ℝ) : ℝ := p.rf * p.a * A ^ 2 / (p.b + p.a * A ^ 2)

/-- The derivative `2 rf a b A / (b + a A²)²` of the fungal growth term. -/
private def growthDeriv (A : ℝ) : ℝ := 2 * p.rf * p.a * p.b * A / (p.b + p.a * A ^ 2) ^ 2

/-- **Vector field of the ant–fungus mutualism model.** For positive parameters $r_a$, $d_a$,
$d_f$, $r_c$, $r_f$, $b$, $a$ and a state $x = (A, F)$, with $A$ the worker-ant biomass and $F$
the fungus-garden biomass, the vector field is

$$\Big((r_a F - d_a A)\,A,\ \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F\Big).$$

States are pairs $(A, F)$, the ant biomass first; the field is defined on the whole plane, which
is introduced here.

Source: as defined on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden*
(Section 3)][kang2011obligate] (not read; unverified). -/
def field (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p.ra * x 1 - p.da * x 0) * x 0, (p.growth (x 0) - p.df * x 1 - p.rc * x 0) * x 1]

/-- **Critical division of labour.** For positive parameters $r_a$, $d_a$, $d_f$, $r_c$, $r_f$,
$b$ of the ant–fungus mutualism model, the critical division of labour is

$$a_c = 4b\Big(\frac{r_c r_a + d_f d_a}{r_a r_f}\Big)^2.$$

Source: as defined on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden*
(Section 3)][kang2011obligate] (not read; unverified). -/
def criticalLabour : ℝ := 4 * p.b * ((p.rc * p.ra + p.df * p.da) / (p.ra * p.rf)) ^ 2

/-- The midpoint `Ā = rf ra / (2 (rc ra + df da))` of the interior equilibria's ant biomasses. -/
private def meanAnts : ℝ := p.rf * p.ra / (2 * (p.rc * p.ra + p.df * p.da))

/-- **Ant biomass of the lower interior equilibrium.** For positive parameters of the ant–fungus
mutualism model, with $\bar A = r_f r_a / \big(2(r_c r_a + d_f d_a)\big)$, the lower interior
equilibrium has ant biomass $A^{i1} = \bar A - \sqrt{\bar A^2 - b/a}$, the square root being $0$
when $\bar A^2 < b/a$.

Source: as defined on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden*
(Section 3)][kang2011obligate] (not read; unverified). -/
def lowerAnts : ℝ := p.meanAnts - Real.sqrt (p.meanAnts ^ 2 - p.b / p.a)

/-- **Ant biomass of the upper interior equilibrium.** For positive parameters of the ant–fungus
mutualism model, with $\bar A = r_f r_a / \big(2(r_c r_a + d_f d_a)\big)$, the upper interior
equilibrium has ant biomass $A^{i2} = \bar A + \sqrt{\bar A^2 - b/a}$, the square root being $0$
when $\bar A^2 < b/a$.

Source: as defined on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden*
(Section 3)][kang2011obligate] (not read; unverified). -/
def upperAnts : ℝ := p.meanAnts + Real.sqrt (p.meanAnts ^ 2 - p.b / p.a)

/-- The Jacobian matrix of the field at a state. -/
private def jacobian (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.ra * x 1 - 2 * p.da * x 0, p.ra * x 0;
    (p.growthDeriv (x 0) - p.rc) * x 1, p.growth (x 0) - 2 * p.df * x 1 - p.rc * x 0]

private lemma denom_pos (A : ℝ) : 0 < p.b + p.a * A ^ 2 := by
  have := p.b_pos; have := p.a_pos; positivity

private lemma hasDerivAt_growth (A : ℝ) : HasDerivAt p.growth (p.growthDeriv A) A := by
  have hd := p.denom_pos A
  have h1 : HasDerivAt (fun A : ℝ => p.rf * p.a * A ^ 2) (p.rf * p.a * (2 * A)) A := by
    simpa using ((hasDerivAt_pow 2 A).const_mul (p.rf * p.a))
  have h2 : HasDerivAt (fun A : ℝ => p.b + p.a * A ^ 2) (p.a * (2 * A)) A := by
    simpa using ((hasDerivAt_pow 2 A).const_mul p.a).const_add p.b
  have h := h1.div h2 hd.ne'
  convert h using 1
  · funext A
    rfl
  · unfold growthDeriv
    field_simp
    ring

private lemma contDiff_growth : ContDiff ℝ 1 p.growth := by
  unfold growth
  exact (contDiff_const.mul (contDiff_id.pow 2)).div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun A => (p.denom_pos A).ne'

private lemma contDiff_field : ContDiff ℝ 1 p.field := by
  have h0 : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => y 0) := contDiff_pi.mp contDiff_id 0
  have h1 : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => y 1) := contDiff_pi.mp contDiff_id 1
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simpa [field] using ((contDiff_const.mul h1).sub (contDiff_const.mul h0)).mul h0
  · simpa [field] using
      (((p.contDiff_growth.comp h0).sub (contDiff_const.mul h1)).sub (contDiff_const.mul h0)).mul h1

private lemma hasFDerivAt_field (x : Fin 2 → ℝ) :
    HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' (p.jacobian x))) x := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) (ContinuousLinearMap.proj (R := ℝ) 1) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have hg := (p.hasDerivAt_growth (x 0)).comp_hasFDerivAt x h0
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := ((h1.const_mul p.ra).sub (h0.const_mul p.da)).mul h0
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
    · simp [field]
  · have h := ((hg.sub (h1.const_mul p.df)).sub (h0.const_mul p.rc)).mul h1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
    · simp [field]

/-- `k = (rc ra + df da) / ra`, the slope of the fungus nullcline condition on the ant
nullcline. -/
private def slope : ℝ := (p.rc * p.ra + p.df * p.da) / p.ra

private lemma slope_pos : 0 < p.slope := by
  have := p.ra_pos; have := p.rc_pos; have := p.df_pos; have := p.da_pos
  unfold slope; positivity

private lemma meanAnts_pos : 0 < p.meanAnts := by
  have := p.ra_pos; have := p.rc_pos; have := p.df_pos; have := p.da_pos; have := p.rf_pos
  unfold meanAnts; positivity

private lemma two_slope_mul_meanAnts : 2 * p.slope * p.meanAnts = p.rf := by
  have := p.ra_pos.ne'
  have h : p.rc * p.ra + p.df * p.da ≠ 0 := by
    have := p.ra_pos; have := p.rc_pos; have := p.df_pos; have := p.da_pos; positivity
  unfold slope meanAnts
  field_simp

private lemma criticalLabour_le_iff : p.criticalLabour ≤ p.a ↔ p.b / p.a ≤ p.meanAnts ^ 2 := by
  have hk := p.slope_pos
  have ha := p.a_pos
  have hrf := p.rf_pos
  have hmk : p.meanAnts = p.rf / (2 * p.slope) := by
    rw [← p.two_slope_mul_meanAnts]; field_simp
  have hc : p.criticalLabour = 4 * p.b * (p.slope / p.rf) ^ 2 := by
    have := p.ra_pos.ne'
    unfold criticalLabour slope; field_simp
  have e1 : 4 * p.b * (p.slope / p.rf) ^ 2 ≤ p.a ↔ 4 * p.b * p.slope ^ 2 ≤ p.a * p.rf ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have e2 : p.b / p.a ≤ (p.rf / (2 * p.slope)) ^ 2 ↔
      4 * p.b * p.slope ^ 2 ≤ p.a * p.rf ^ 2 := by
    rw [div_pow, div_le_div_iff₀ ha (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [hc, hmk, e1, e2]

private lemma growth_eq_slope_mul_iff (A : ℝ) :
    p.growth A = p.slope * A ↔ A = 0 ∨ (A - p.meanAnts) ^ 2 = p.meanAnts ^ 2 - p.b / p.a := by
  have hd := p.denom_pos A
  have hk := p.slope_pos
  have ha := p.a_pos
  have h2 := p.two_slope_mul_meanAnts
  unfold growth
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    by_cases hA : A = 0
    · exact Or.inl hA
    · right
      have h1 : p.rf * p.a * A = p.slope * (p.b + p.a * A ^ 2) := by
        apply mul_left_cancel₀ hA; linarith [h]
      rw [← h2] at h1
      field_simp
      nlinarith [h1]
  · rintro (rfl | h)
    · simp
    · have h1 : p.a * (A - p.meanAnts) ^ 2 = p.a * p.meanAnts ^ 2 - p.b := by
        rw [h]; field_simp
      rw [← h2]
      linear_combination (-(p.slope * A)) * h1

private lemma criticalLabour_lt_iff : p.criticalLabour < p.a ↔ p.b / p.a < p.meanAnts ^ 2 := by
  have hk := p.slope_pos
  have ha := p.a_pos
  have hrf := p.rf_pos
  have hmk : p.meanAnts = p.rf / (2 * p.slope) := by
    rw [← p.two_slope_mul_meanAnts]; field_simp
  have hc : p.criticalLabour = 4 * p.b * (p.slope / p.rf) ^ 2 := by
    have := p.ra_pos.ne'
    unfold criticalLabour slope; field_simp
  have e1 : 4 * p.b * (p.slope / p.rf) ^ 2 < p.a ↔ 4 * p.b * p.slope ^ 2 < p.a * p.rf ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have e2 : p.b / p.a < (p.rf / (2 * p.slope)) ^ 2 ↔
      4 * p.b * p.slope ^ 2 < p.a * p.rf ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ ha (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [hc, hmk, e1, e2]

private lemma sqrt_disc_lt (h : p.criticalLabour < p.a) :
    0 < Real.sqrt (p.meanAnts ^ 2 - p.b / p.a) ∧
      Real.sqrt (p.meanAnts ^ 2 - p.b / p.a) < p.meanAnts := by
  have hD : 0 < p.meanAnts ^ 2 - p.b / p.a := by linarith [p.criticalLabour_lt_iff.1 h]
  have hba : 0 < p.b / p.a := div_pos p.b_pos p.a_pos
  refine ⟨Real.sqrt_pos.2 hD, (Real.sqrt_lt' p.meanAnts_pos).2 (by linarith)⟩

private lemma lowerAnts_pos (h : p.criticalLabour < p.a) : 0 < p.lowerAnts := by
  have := p.sqrt_disc_lt h
  unfold lowerAnts; linarith

private lemma lowerAnts_lt_upperAnts (h : p.criticalLabour < p.a) :
    p.lowerAnts < p.upperAnts := by
  have := p.sqrt_disc_lt h
  unfold lowerAnts upperAnts; linarith

private lemma lowerAnts_mul_upperAnts (h : p.criticalLabour ≤ p.a) :
    p.lowerAnts * p.upperAnts = p.b / p.a := by
  have hD : 0 ≤ p.meanAnts ^ 2 - p.b / p.a := by linarith [p.criticalLabour_le_iff.1 h]
  unfold lowerAnts upperAnts
  nlinarith [Real.sq_sqrt hD]

private lemma growth_lowerAnts (h : p.criticalLabour ≤ p.a) :
    p.growth p.lowerAnts = p.slope * p.lowerAnts := by
  have hD : 0 ≤ p.meanAnts ^ 2 - p.b / p.a := by linarith [p.criticalLabour_le_iff.1 h]
  refine (p.growth_eq_slope_mul_iff _).2 (Or.inr ?_)
  unfold lowerAnts
  rw [show p.meanAnts - Real.sqrt (p.meanAnts ^ 2 - p.b / p.a) - p.meanAnts =
    -Real.sqrt (p.meanAnts ^ 2 - p.b / p.a) by ring, neg_sq, Real.sq_sqrt hD]

private lemma growth_upperAnts (h : p.criticalLabour ≤ p.a) :
    p.growth p.upperAnts = p.slope * p.upperAnts := by
  have hD : 0 ≤ p.meanAnts ^ 2 - p.b / p.a := by linarith [p.criticalLabour_le_iff.1 h]
  refine (p.growth_eq_slope_mul_iff _).2 (Or.inr ?_)
  unfold upperAnts
  rw [show p.meanAnts + Real.sqrt (p.meanAnts ^ 2 - p.b / p.a) - p.meanAnts =
    Real.sqrt (p.meanAnts ^ 2 - p.b / p.a) by ring, Real.sq_sqrt hD]

private lemma field_interior {A : ℝ} (hg : p.growth A = p.slope * A) :
    p.field ![A, p.da / p.ra * A] = 0 := by
  have hra := p.ra_pos.ne'
  have hslope : p.slope = p.df * (p.da / p.ra) + p.rc := by
    unfold slope; field_simp; ring
  funext i
  fin_cases i
  · simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Pi.zero_apply]
    field_simp
    ring
  · simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, Pi.zero_apply, hg,
      hslope]
    field_simp
    ring

private lemma trace_det_jacobian_interior {A : ℝ} (hA : 0 < A) (hg : p.growth A = p.slope * A) :
    (p.jacobian ![A, p.da / p.ra * A]).trace = -(p.da * A) - p.df * (p.da / p.ra * A) ∧
      (p.jacobian ![A, p.da / p.ra * A]).det =
        p.da * A ^ 2 * p.slope * (p.a * A ^ 2 - p.b) / (p.b + p.a * A ^ 2) := by
  have hra := p.ra_pos.ne'
  have hd := p.denom_pos A
  have hd' := hd.ne'
  have hslope : p.slope = p.df * (p.da / p.ra) + p.rc := by
    unfold slope; field_simp; ring
  have hrf : p.rf * p.a * A = p.slope * (p.b + p.a * A ^ 2) := by
    have h' := hg
    unfold growth at h'
    rw [div_eq_iff hd.ne'] at h'
    apply mul_left_cancel₀ hA.ne'
    linear_combination h'
  have hgd : p.growthDeriv A = 2 * p.b * p.slope / (p.b + p.a * A ^ 2) := by
    unfold growthDeriv
    rw [show 2 * p.rf * p.a * p.b * A = 2 * p.b * (p.rf * p.a * A) by ring, hrf]
    field_simp
  constructor
  · simp only [jacobian, Matrix.trace_fin_two_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      hg, hslope]
    field_simp
    ring
  · have hgd' : p.growthDeriv A * (p.b + p.a * A ^ 2) = 2 * p.b * p.slope := by
      rw [hgd]; field_simp
    have hdet : (p.jacobian ![A, p.da / p.ra * A]).det =
        p.da * A ^ 2 * (p.slope - p.growthDeriv A) := by
      simp only [jacobian, Matrix.det_fin_two_of, Matrix.cons_val_zero, Matrix.cons_val_one, hg]
      rw [hslope]
      field_simp
      ring
    rw [hdet, eq_div_iff hd']
    linear_combination (-(p.da * A ^ 2)) * hgd'

private lemma field_eq_zero_iff (x : Fin 2 → ℝ) :
    p.field x = 0 ↔ x = 0 ∨ (p.criticalLabour ≤ p.a ∧
      (x = ![p.lowerAnts, p.da / p.ra * p.lowerAnts] ∨
        x = ![p.upperAnts, p.da / p.ra * p.upperAnts])) := by
  have hra := p.ra_pos
  have hda := p.da_pos
  have hdf := p.df_pos
  have hcomp_iff : ∀ y : Fin 2 → ℝ, p.field y = 0 ↔ (p.ra * y 1 - p.da * y 0) * y 0 = 0 ∧
      (p.growth (y 0) - p.df * y 1 - p.rc * y 0) * y 1 = 0 := by
    intro y
    constructor
    · intro h
      exact ⟨by simpa [field] using congr_fun h 0, by simpa [field] using congr_fun h 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i <;> simp [field, h0, h1]
  have hslope : p.slope = p.df * (p.da / p.ra) + p.rc := by
    unfold slope; field_simp; ring
  set D := p.meanAnts ^ 2 - p.b / p.a with hD
  rw [hcomp_iff]
  constructor
  · rintro ⟨e0, e1⟩
    by_cases hx0 : x 0 = 0
    · left
      have hg0 : p.growth 0 = 0 := by simp [growth]
      rw [hx0, hg0] at e1
      have hx1 : x 1 = 0 := by
        have : -(p.df * x 1 * x 1) = 0 := by linarith [e1]
        have : x 1 * x 1 = 0 := by
          have h' : p.df * (x 1 * x 1) = 0 := by linarith
          exact (mul_eq_zero.1 h').resolve_left hdf.ne'
        exact mul_self_eq_zero.1 this
      funext i
      fin_cases i
      · simpa using hx0
      · simpa using hx1
    · right
      have hx1 : x 1 = p.da / p.ra * x 0 := by
        have h' := (mul_eq_zero.1 e0).resolve_right hx0
        field_simp
        linarith
      have hx1ne : x 1 ≠ 0 := by rw [hx1]; positivity
      have hg : p.growth (x 0) = p.slope * x 0 := by
        have h' := (mul_eq_zero.1 e1).resolve_right hx1ne
        rw [hslope, hx1] at *
        linarith
      rcases (p.growth_eq_slope_mul_iff (x 0)).1 hg with h | h
      · exact absurd h hx0
      · have hDnn : 0 ≤ D := by rw [hD, ← h]; positivity
        refine ⟨p.criticalLabour_le_iff.2 (by linarith), ?_⟩
        have hs : (x 0 - p.meanAnts) ^ 2 = (Real.sqrt D) ^ 2 := by
          rw [Real.sq_sqrt hDnn]; exact h
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h' | h'
        · right
          have hA : x 0 = p.upperAnts := by unfold upperAnts; rw [← hD]; linarith
          funext i
          fin_cases i
          · simpa using hA
          · simp [hx1, hA]
        · left
          have hA : x 0 = p.lowerAnts := by unfold lowerAnts; rw [← hD]; linarith
          funext i
          fin_cases i
          · simpa using hA
          · simp [hx1, hA]
  · rintro (rfl | ⟨hc, rfl | rfl⟩)
    · simp [growth]
    · exact (hcomp_iff _).1 (p.field_interior (p.growth_lowerAnts hc))
    · exact (hcomp_iff _).1 (p.field_interior (p.growth_upperAnts hc))


-- Unfolds the unexposed definition, for computations in the tests.
theorem criticalLabour_eq :
    p.criticalLabour = 4 * p.b * ((p.rc * p.ra + p.df * p.da) / (p.ra * p.rf)) ^ 2 := by
  rw [criticalLabour]

-- Unfolds the unexposed definition, for computations in the tests.
theorem field_apply (x : Fin 2 → ℝ) :
    p.field x = ![(p.ra * x 1 - p.da * x 0) * x 0,
      (p.rf * p.a * x 0 ^ 2 / (p.b + p.a * x 0 ^ 2) - p.df * x 1 - p.rc * x 0) * x 1] := by
  rw [field, growth]

/-- **Equilibria and local stability of the ant–fungus mutualism model.** Let $r_a$, $d_a$, $d_f$,
$r_c$, $r_f$, $b$, $a$ be positive, and consider the vector field

$$\Big((r_a F - d_a A)\,A,\ \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F\Big)$$

of the ant–fungus mutualism model on the plane of states $(A, F)$, with $A$ the worker-ant
biomass and $F$ the fungus-garden biomass. Let
$a_c = 4b\big((r_c r_a + d_f d_a)/(r_a r_f)\big)^2$ be the critical division of labour, let
$\bar A = r_f r_a / \big(2(r_c r_a + d_f d_a)\big)$, and let
$A^{i1} = \bar A - \sqrt{\bar A^2 - b/a}$ and $A^{i2} = \bar A + \sqrt{\bar A^2 - b/a}$, the square
root being $0$ when $\bar A^2 < b/a$. Write $E_1 = (A^{i1}, \tfrac{d_a}{r_a}A^{i1})$ and
$E_2 = (A^{i2}, \tfrac{d_a}{r_a}A^{i2})$. Then:

1. the field vanishes exactly at $(0,0)$ and, when $a \ge a_c$, at $E_1$ and $E_2$;
2. if $a > a_c$, then $0 < A^{i1} < A^{i2}$;
3. if $a = a_c$, then $A^{i1} = A^{i2} = \bar A$;
4. if $a > a_c$, the Jacobian matrix of the field at $E_1$ has negative determinant, so $E_1$ is a
   saddle, and $E_1$ is unstable: there is $\varepsilon > 0$ such that every neighbourhood of $E_1$
   contains a starting point of a solution on some interval $[0, T]$ that ends at distance at least
   $\varepsilon$ from $E_1$;
5. if $a > a_c$, every eigenvalue of the Jacobian matrix of the field at $E_2$ has negative real
   part, and $E_2$ is locally exponentially stable: there are $r, C, \alpha > 0$ such that every
   solution on $[0, \infty)$ with $|x(0) - E_2| < r$ satisfies
   $|x(t) - E_2| \le C e^{-\alpha t}|x(0) - E_2|$ for all $t \ge 0$.

Distances are in the maximum norm. Reading instability through solutions on finite intervals and
local exponential stability through solutions on $[0, \infty)$ is introduced here.

Source: as stated on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden* (Section 3 (Lemma 3.1,
Propositions 3.1–3.2, Theorems 3.1–3.3, Corollary 3.1))][kang2011obligate]
(not read; unverified). -/
theorem equilibria_and_local_stability :
    (∀ x : Fin 2 → ℝ, p.field x = 0 ↔ x = 0 ∨ (p.criticalLabour ≤ p.a ∧
      (x = ![p.lowerAnts, p.da / p.ra * p.lowerAnts] ∨
        x = ![p.upperAnts, p.da / p.ra * p.upperAnts]))) ∧
    (p.criticalLabour < p.a → 0 < p.lowerAnts ∧ p.lowerAnts < p.upperAnts) ∧
    (p.a = p.criticalLabour →
      p.lowerAnts = p.rf * p.ra / (2 * (p.rc * p.ra + p.df * p.da)) ∧
        p.upperAnts = p.rf * p.ra / (2 * (p.rc * p.ra + p.df * p.da))) ∧
    (p.criticalLabour < p.a →
      (∃ J : Matrix (Fin 2) (Fin 2) ℝ, HasFDerivAt p.field
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
          ![p.lowerAnts, p.da / p.ra * p.lowerAnts] ∧ J.det < 0) ∧
      (∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 2 → ℝ,
        ‖x₀ - ![p.lowerAnts, p.da / p.ra * p.lowerAnts]‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
          ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, HasDerivAt x (p.field (x t)) t) ∧
            ε ≤ ‖x T - ![p.lowerAnts, p.da / p.ra * p.lowerAnts]‖) ∧
      (∃ J : Matrix (Fin 2) (Fin 2) ℝ, HasFDerivAt p.field
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
          ![p.upperAnts, p.da / p.ra * p.upperAnts] ∧ J.IsHurwitz) ∧
      MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable p.field
        ![p.upperAnts, p.da / p.ra * p.upperAnts]) := by
  refine ⟨p.field_eq_zero_iff, fun h => ⟨p.lowerAnts_pos h, p.lowerAnts_lt_upperAnts h⟩,
    fun h => ?_, fun h => ?_⟩
  · have hle : p.b / p.a ≤ p.meanAnts ^ 2 := p.criticalLabour_le_iff.1 h.ge
    have hnlt : ¬ p.b / p.a < p.meanAnts ^ 2 := by
      intro h'
      have h'' := p.criticalLabour_lt_iff.2 h'
      rw [h] at h''
      exact lt_irrefl _ h''
    have hD : p.meanAnts ^ 2 - p.b / p.a = 0 := by
      have := le_antisymm hle (not_lt.1 hnlt); linarith
    unfold lowerAnts upperAnts
    rw [hD, Real.sqrt_zero, sub_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · have hl := p.lowerAnts_pos h
    have hlu := p.lowerAnts_lt_upperAnts h
    have hu : 0 < p.upperAnts := hl.trans hlu
    have hprod := p.lowerAnts_mul_upperAnts h.le
    have ha := p.a_pos
    have hda := p.da_pos
    have hk := p.slope_pos
    have hlow : p.a * p.lowerAnts ^ 2 - p.b < 0 := by
      have : p.lowerAnts ^ 2 < p.b / p.a := by nlinarith
      rw [lt_div_iff₀ ha] at this; linarith
    have hupp : 0 < p.a * p.upperAnts ^ 2 - p.b := by
      have : p.b / p.a < p.upperAnts ^ 2 := by nlinarith
      rw [div_lt_iff₀ ha] at this; linarith
    obtain ⟨-, hdet1⟩ := p.trace_det_jacobian_interior hl (p.growth_lowerAnts h.le)
    obtain ⟨htr2, hdet2⟩ := p.trace_det_jacobian_interior hu (p.growth_upperAnts h.le)
    have hd1 : (p.jacobian ![p.lowerAnts, p.da / p.ra * p.lowerAnts]).det < 0 := by
      rw [hdet1]
      have := p.denom_pos p.lowerAnts
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hlow) this
    have hd2 : 0 < (p.jacobian ![p.upperAnts, p.da / p.ra * p.upperAnts]).det := by
      rw [hdet2]
      have := p.denom_pos p.upperAnts
      positivity
    have htr2' : (p.jacobian ![p.upperAnts, p.da / p.ra * p.upperAnts]).trace < 0 := by
      rw [htr2]
      have := p.ra_pos; have := p.df_pos
      have : 0 < p.df * (p.da / p.ra * p.upperAnts) := by positivity
      nlinarith
    have hH := (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos
      _).2 ⟨htr2', hd2⟩
    refine ⟨⟨_, p.hasFDerivAt_field _, hd1⟩, ?_, ⟨_, p.hasFDerivAt_field _, hH⟩, ?_⟩
    · exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt
        (p.field_interior (p.growth_lowerAnts h.le)) p.contDiff_field (p.hasFDerivAt_field _)
        (Matrix.exists_re_pos_mem_spectrum_map_of_det_neg (by decide) hd1)
    · exact MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
        (p.field_interior (p.growth_upperAnts h.le)) (p.hasFDerivAt_field _) hH

end Params

end Domains.Biology.Ecology.AntFungusMutualism
