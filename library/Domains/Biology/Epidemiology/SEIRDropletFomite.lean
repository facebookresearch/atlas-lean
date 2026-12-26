/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper


/-!
# SEIR with droplet and fomite inoculum pools

Defines the seven-compartment model and proves its linearization, masked and unmasked
reproduction numbers, introduced-case integral identities, lockdown scaling, and uptake
reconstruction.

Source: R. O. J. H. Stutt, R. Retkute, M. Bradley, C. A. Gilligan and J. Colvin,
"A modelling framework to assess the likely effectiveness of facemasks in combination
with 'lock-down' in managing the COVID-19 pandemic", Proceedings of the Royal Society A
(2020), Section 2(b) and Table 1, https://doi.org/10.1098/rspa.2020.0376.
-/

@[expose] public section

namespace WantedExt.Biology.SEIRDropletFomiteWanted

open MeasureTheory Matrix Filter
open scoped Topology

/-- Stage durations, inoculum lifetimes, shedding and uptake rates, and population size. -/
structure Parameters where
  τE : ℝ
  τA : ℝ
  τS : ℝ
  τD : ℝ
  τF : ℝ
  βA : ℝ
  βS : ℝ
  βD : ℝ
  βF : ℝ
  N : ℝ

/-- Positive durations and population size, with nonnegative transmission rates. -/
structure Admissible (p : Parameters) : Prop where
  τE_pos : 0 < p.τE
  τA_pos : 0 < p.τA
  τS_pos : 0 < p.τS
  τD_pos : 0 < p.τD
  τF_pos : 0 < p.τF
  βA_nonneg : 0 ≤ p.βA
  βS_nonneg : 0 ≤ p.βS
  βD_nonneg : 0 ≤ p.βD
  βF_nonneg : 0 ≤ p.βF
  N_pos : 0 < p.N

/-- The seven right-hand sides in order `(S, E, I_A, I_S, R, D, F)`, with `λ = βF mF F + βD mD D`:
`S' = -λ S`, `E' = λ S - E/τE`, `I_A' = E/τE - I_A/τA`, `I_S' = I_A/τA - I_S/τS`, `R' = I_S/τS`,
`D' = βA mA I_A + βS mS I_S - D/τD`, `F' = D/τD - F/τF`. Mask factors multiply the corresponding
rates; droplet loss feeds the fomite pool. -/
noncomputable def vectorField (p : Parameters) (mA mS mD mF : ℝ)
    (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let pressure := p.βF * mF * x 6 + p.βD * mD * x 5
  ![-pressure * x 0,
    pressure * x 0 - x 1 / p.τE,
    x 1 / p.τE - x 2 / p.τA,
    x 2 / p.τA - x 3 / p.τS,
    x 3 / p.τS,
    p.βA * mA * x 2 + p.βS * mS * x 3 - x 5 / p.τD,
    x 5 / p.τD - x 6 / p.τF]

/-- The infected coordinates `(E, I_A, I_S, D, F)` of `vectorField`, with `S = N` and
`R = 0`. At infected state zero, the full state is `(N, 0, 0, 0, 0, 0, 0)`. -/
noncomputable def infectedField (p : Parameters) (mA mS mD mF : ℝ)
    (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let y := vectorField p mA mS mD mF ![p.N, x 0, x 1, x 2, 0, x 3, x 4]
  ![y 1, y 2, y 3, y 5, y 6]

/-- New host exposures at the fully susceptible state `S = N`, in infected-coordinate order
`(E, I_A, I_S, D, F)`: the only nonzero row is `E`, with `βD mD N` in column `D` and `βF mF N` in
column `F`. -/
noncomputable def newInfectionMatrix (p : Parameters) (mD mF : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, p.βD * mD * p.N, p.βF * mF * p.N;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0]

/-- Transfers in order `(E, I_A, I_S, D, F)`: diagonal `1/τE, 1/τA, 1/τS, 1/τD, 1/τF`; off-diagonal
entries `-1/τE` at `(I_A, E)`, `-1/τA` at `(I_S, I_A)`, `-βA mA` at `(D, I_A)`, `-βS mS` at
`(D, I_S)` and `-1/τD` at `(F, D)`, all others zero. Only host exposures are new infections;
shedding belongs to this transfer matrix. -/
noncomputable def transitionMatrix (p : Parameters) (mA mS : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![1 / p.τE, 0, 0, 0, 0;
    -(1 / p.τE), 1 / p.τA, 0, 0, 0;
    0, -(1 / p.τA), 1 / p.τS, 0, 0;
    0, -(p.βA * mA), -(p.βS * mS), 1 / p.τD, 0;
    0, 0, 0, -(1 / p.τD), 1 / p.τF]

/-- The next-generation spectral radius, including the four mask factors. -/
noncomputable def reproductionNumber (p : Parameters) (mA mS mD mF : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (newInfectionMatrix p mD mF) (transitionMatrix p mA mS)

/-- `βA τA + βS τS`, the unmasked inoculum shed by an individual passing through both infectious
stages. -/
noncomputable def sheddingPerCase (p : Parameters) : ℝ := p.βA * p.τA + p.βS * p.τS

/-- `μ = βD τD / (βD τD + βF τF)`, the droplet fraction of unmasked transmission. -/
noncomputable def dropletFraction (p : Parameters) : ℝ :=
  p.βD * p.τD / (p.βD * p.τD + p.βF * p.τF)

/-- The transfer-only history of one introduced exposed host, with no initial infectious
hosts or inoculum and no secondary exposures: setting both uptake factors to zero in
`vectorField` disables secondary infection. Coordinates are `(E, I_A, I_S, D, F)`. -/
def IsIntroducedCase (p : Parameters) (x : ℝ → Fin 5 → ℝ) : Prop :=
  x 0 = ![1, 0, 0, 0, 0] ∧
    ∀ t, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => x s i) (infectedField p 1 1 0 0 (x t) i) t

private theorem infectedField_linear (p : Parameters) (mA mS mD mF : ℝ) :
    infectedField p mA mS mD mF = fun x =>
      (newInfectionMatrix p mD mF - transitionMatrix p mA mS) *ᵥ x := by
  funext x i
  fin_cases i <;>
    simp [infectedField, vectorField, newInfectionMatrix, transitionMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, div_eq_mul_inv] <;> ring

private theorem masked_formula (p : Parameters) (hp : Admissible p)
    (mA mS mD mF : ℝ) (hA : 0 ≤ mA) (hS : 0 ≤ mS) (hD : 0 ≤ mD) (hF : 0 ≤ mF) :
    reproductionNumber p mA mS mD mF =
      (p.βD * mD * p.τD + p.βF * mF * p.τF) *
        (p.βA * mA * p.τA + p.βS * mS * p.τS) * p.N := by
  let a := p.βA * mA * p.τA + p.βS * mS * p.τS
  let b := p.βD * mD * p.τD + p.βF * mF * p.τF
  let r := b * a * p.N
  let W : Matrix (Fin 5) (Fin 5) ℝ :=
    !![p.τE, 0, 0, 0, 0;
      p.τA, p.τA, 0, 0, 0;
      p.τS, p.τS, p.τS, 0, 0;
      p.τD * a, p.τD * a, p.τD * (p.βS * mS * p.τS), p.τD, 0;
      p.τF * a, p.τF * a, p.τF * (p.βS * mS * p.τS), p.τF, p.τF]
  have hW : (transitionMatrix p mA mS)⁻¹ = W := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transitionMatrix, W, a, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [ne_of_gt hp.τE_pos, ne_of_gt hp.τA_pos, ne_of_gt hp.τS_pos,
        ne_of_gt hp.τD_pos, ne_of_gt hp.τF_pos] <;> ring
  let K : Matrix (Fin 5) (Fin 5) ℝ :=
    !![r, r, b * (p.βS * mS * p.τS) * p.N, b * p.N, p.βF * mF * p.τF * p.N;
      0, 0, 0, 0, 0;
      0, 0, 0, 0, 0;
      0, 0, 0, 0, 0;
      0, 0, 0, 0, 0]
  have hK : newInfectionMatrix p mD mF * (transitionMatrix p mA mS)⁻¹ = K := by
    rw [hW]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [newInfectionMatrix, W, K, r, b, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  have htri : (K.map (algebraMap ℝ ℂ)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [K]
  have hchar : (K.map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (r : ℂ)) * Polynomial.X ^ 4 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ htri]
    simp [K, Fin.prod_univ_succ, pow_succ, mul_assoc]
  have hspec : spectrum ℂ (K.map (algebraMap ℝ ℂ)) = {0, (r : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero, or_comm]
  have hr : 0 ≤ r := by
    dsimp [r, a, b]
    exact mul_nonneg
      (mul_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hp.βD_nonneg hD) hp.τD_pos.le)
          (mul_nonneg (mul_nonneg hp.βF_nonneg hF) hp.τF_pos.le))
        (add_nonneg (mul_nonneg (mul_nonneg hp.βA_nonneg hA) hp.τA_pos.le)
          (mul_nonneg (mul_nonneg hp.βS_nonneg hS) hp.τS_pos.le))) hp.N_pos.le
  change (spectralRadius ℂ
    ((newInfectionMatrix p mD mF * (transitionMatrix p mA mS)⁻¹).map
      (algebraMap ℝ ℂ))).toReal = r
  rw [hK, spectralRadius_eq_of_unital, hspec]
  simp [iSup_or, iSup_sup_eq, eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hr]

private theorem transfer_hurwitz (p : Parameters) (hp : Admissible p) :
    (-transitionMatrix p 1 1).IsHurwitz := by
  rw [← Matrix.isHurwitz_transpose_iff]
  let A := (-transitionMatrix p 1 1)ᵀ
  have htri : (A.map (algebraMap ℝ ℂ)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A, transitionMatrix]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_of_isUpperTriangular _ htri] at hμ
  simp only [Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  have heq := sub_eq_zero.mp hi
  rw [heq]
  fin_cases i
  · simpa [A, transitionMatrix] using neg_neg_of_pos (one_div_pos.mpr hp.τE_pos)
  · simpa [A, transitionMatrix] using neg_neg_of_pos (one_div_pos.mpr hp.τA_pos)
  · simpa [A, transitionMatrix] using neg_neg_of_pos (one_div_pos.mpr hp.τS_pos)
  · simpa [A, transitionMatrix] using neg_neg_of_pos (one_div_pos.mpr hp.τD_pos)
  · simpa [A, transitionMatrix] using neg_neg_of_pos (one_div_pos.mpr hp.τF_pos)

private theorem introduced_decay (p : Parameters) (hp : Admissible p)
    (x : ℝ → Fin 5 → ℝ) (hx : IsIntroducedCase p x) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ t, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-(α * t)) := by
  let A := -transitionMatrix p 1 1
  have hzero : newInfectionMatrix p 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix]
  have hdx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [infectedField_linear, hzero, zero_sub] using hx.2 t ht i
  have hf : HasFDerivAt (fun v => A *ᵥ v)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) (0 : Fin 5 → ℝ) := by
    convert (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).hasFDerivAt
      (x := (0 : Fin 5 → ℝ)) using 1
    funext v
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  obtain ⟨δ, C, α, hδ, hC, hα, hbound⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
      (by simp) hf (transfer_hurwitz p hp)
  let c := δ / (2 * (‖x 0‖ + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  let y := fun t => c • x t
  have hdy : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t) t := by
    intro t ht
    convert (hdx t ht).const_smul c using 1
    simp only [y, Matrix.mulVec_smul]
  have hsmall : ‖y 0 - 0‖ < δ := by
    simp only [y, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (‖x 0‖ + 1))).mpr
    nlinarith [norm_nonneg (x 0)]
  have hnorm : ∀ t, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-(α * t)) * ‖x 0‖ := by
    intro t ht
    have h := hbound y hdy hsmall t ht
    simp only [y, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
    nlinarith [h]
  refine ⟨C * (‖x 0‖ + 1), α, by positivity, hα, ?_⟩
  intro t ht
  exact (hnorm t ht).trans (by nlinarith [Real.exp_pos (-(α * t))])

private theorem introduced_regular (p : Parameters) (hp : Admissible p)
    (x : ℝ → Fin 5 → ℝ) (hx : IsIntroducedCase p x) :
    ∀ i, IntegrableOn (fun t => x t i) (Set.Ici (0 : ℝ)) ∧
      Tendsto (fun t => x t i) atTop (𝓝 0) := by
  obtain ⟨C, α, hC, hα, hbound⟩ := introduced_decay p hp x hx
  have hexp : IntegrableOn (fun t : ℝ => C * Real.exp (-(α * t))) (Set.Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    simpa only [neg_mul, IntegrableOn] using
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0).const_mul C
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(α * t))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hα))
  intro i
  have hnorm : ∀ t, 0 ≤ t → ‖x t i‖ ≤ C * Real.exp (-(α * t)) :=
    fun t ht => (norm_le_pi_norm (x t) i).trans (hbound t ht)
  constructor
  · apply hexp.mono'
    · exact (show ContinuousOn (fun t => x t i) (Set.Ici 0) from
        fun t ht => (hx.2 t ht i).continuousAt.continuousWithinAt).aestronglyMeasurable
          measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hnorm t ht
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (x t i))
      (eventually_atTop.2 ⟨0, hnorm⟩) hlim

/-- **SEIR with droplet and fomite inoculum.** The infected restriction of the seven
model equations in `vectorField` has derivative `newInfectionMatrix - transitionMatrix`
at the disease-free state `(N, 0, 0, 0, 0, 0, 0)`. Only host exposures are new infections;
progression, shedding, deposition and clearance are transfers. For this model,
the fully susceptible, unmasked reproduction number is
`(βD τD + βF τF) (βA τA + βS τS) N`. An introduced exposed host sheds
`βA τA + βS τS` units, all of which pass through the fomite pool; the integrated droplet
and fomite amounts are respectively `τD` and `τF` times this total.

Replacing every rate by its mask-scaled rate gives the masked spectral radius below. This masked
form, like the equal-shedding form `m (μ mD + (1 - μ) mF) R₀`, is obtained by substituting the
mask-scaled rates into the source's `R₀` and is not stated in the source.
Scaling all four transmission rates by a nonnegative lockdown factor `q` gives `q² R₀`.
For `μ = βD τD / (βD τD + βF τF)` in `(0, 1)`, the uptake rates and their ratio are
recovered from `R₀`; equal shedding factors `mA = mS = m` give
`m (μ mD + (1 - μ) mF) R₀`.

Durations and `N` are positive and finite real quantities; rates and mask factors are
nonnegative. Uptake reconstruction additionally requires positive total shedding and
`0 < μ < 1`, so its denominators are nonzero. No upper bound is imposed on `mF`.
The source assumes “N (large, ≫ R0)”: `N` is large and much greater than `R₀`.
Holding `S = N` in `infectedField` and the new-infection matrix implements this fully
susceptible approximation; no arbitrary numerical cutoff is imposed.

Source: R. O. J. H. Stutt, R. Retkute, M. Bradley, C. A. Gilligan and J. Colvin,
"A modelling framework to assess the likely effectiveness of facemasks in combination
with 'lock-down' in managing the COVID-19 pandemic", Proceedings of the Royal Society A
(2020), Section 2(b) and Table 1, https://doi.org/10.1098/rspa.2020.0376. -/
public theorem reproductionNumber_eq (p : Parameters) (hp : Admissible p) :
    (∀ mA mS mD mF : ℝ, 0 ≤ mA → 0 ≤ mS → 0 ≤ mD → 0 ≤ mF →
      HasFDerivAt (infectedField p mA mS mD mF)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (newInfectionMatrix p mD mF - transitionMatrix p mA mS))) 0) ∧
    reproductionNumber p 1 1 1 1 =
      (p.βD * p.τD + p.βF * p.τF) * sheddingPerCase p * p.N ∧
    (∀ x : ℝ → Fin 5 → ℝ, IsIntroducedCase p x →
      (∀ i, IntegrableOn (fun t => x t i) (Set.Ici (0 : ℝ))) ∧
      (∫ t in Set.Ici (0 : ℝ), p.βA * x t 1 + p.βS * x t 2) = sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 3 / p.τD) = sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 4 / p.τF) = sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 3) = p.τD * sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 4) = p.τF * sheddingPerCase p) ∧
    (∀ mA mS mD mF : ℝ, 0 ≤ mA → 0 ≤ mS → 0 ≤ mD → 0 ≤ mF →
      reproductionNumber p mA mS mD mF =
        (p.βD * mD * p.τD + p.βF * mF * p.τF) *
          (p.βA * mA * p.τA + p.βS * mS * p.τS) * p.N) ∧
    (∀ q : ℝ, 0 ≤ q →
      reproductionNumber p q q q q = q ^ 2 * reproductionNumber p 1 1 1 1) ∧
    (∀ μ : ℝ, μ = dropletFraction p → 0 < μ → μ < 1 → 0 < sheddingPerCase p →
      p.βD = μ * reproductionNumber p 1 1 1 1 / (sheddingPerCase p * p.N * p.τD) ∧
      p.βF = (1 - μ) * reproductionNumber p 1 1 1 1 / (sheddingPerCase p * p.N * p.τF) ∧
      p.βD / p.βF = μ / (1 - μ) * (p.τF / p.τD) ∧
      ∀ m mD mF : ℝ, 0 ≤ m → 0 ≤ mD → 0 ≤ mF →
        reproductionNumber p m m mD mF =
          m * (μ * mD + (1 - μ) * mF) * reproductionNumber p 1 1 1 1)
    := by
  have hmasked := masked_formula p hp
  have hbase : reproductionNumber p 1 1 1 1 =
      (p.βD * p.τD + p.βF * p.τF) * sheddingPerCase p * p.N := by
    simpa [sheddingPerCase] using hmasked 1 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨?_, hbase, ?_, hmasked, ?_, ?_⟩
  · intro mA mS mD mF _ _ _ _
    rw [infectedField_linear]
    convert
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (newInfectionMatrix p mD mF - transitionMatrix p mA mS))).hasFDerivAt
        (x := (0 : Fin 5 → ℝ)) using 1
    funext x
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  · intro x hx
    have hreg := introduced_regular p hp x hx
    have hi : ∀ i, IntegrableOn (fun t => x t i) (Set.Ici (0 : ℝ)) := fun i => (hreg i).1
    have hzero : newInfectionMatrix p 0 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix]
    have hfi : ∀ i, IntegrableOn (fun t => infectedField p 1 1 0 0 (x t) i)
        (Set.Ici (0 : ℝ)) := by
      intro i
      simp_rw [infectedField_linear, hzero, zero_sub, Matrix.mulVec, dotProduct]
      exact integrable_finsetSum _ fun j _ => (hi j).const_mul _
    have hd : ∀ i, (∫ t in Set.Ici (0 : ℝ), infectedField p 1 1 0 0 (x t) i) = -x 0 i := by
      intro i
      rw [integral_Ici_eq_integral_Ioi]
      simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t ht => hx.2 t ht i)
        ((hfi i).mono_set Set.Ioi_subset_Ici_self) (hreg i).2
    have hE := hd 0
    have hA := hd 1
    have hS := hd 2
    have hD := hd 3
    have hF := hd 4
    simp only [infectedField, vectorField, mul_zero, Fin.isValue, Matrix.cons_val, zero_mul,
      add_zero, neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, mul_one, hx.1,
      Nat.succ_eq_add_one, Nat.reduceAdd] at hE hA hS hD hF
    rw [integral_sub ((hi 0).div_const p.τE) ((hi 1).div_const p.τA)] at hA
    rw [integral_sub ((hi 1).div_const p.τA) ((hi 2).div_const p.τS)] at hS
    have hshedding : IntegrableOn (fun t => p.βA * x t 1 + p.βS * x t 2)
        (Set.Ici (0 : ℝ)) := by
      change Integrable (fun t => p.βA * x t 1 + p.βS * x t 2)
        (volume.restrict (Set.Ici (0 : ℝ)))
      exact ((hi 1).const_mul p.βA).add ((hi 2).const_mul p.βS)
    rw [integral_sub hshedding ((hi 3).div_const p.τD),
      integral_add ((hi 1).const_mul p.βA) ((hi 2).const_mul p.βS)] at hD
    rw [integral_sub ((hi 3).div_const p.τD) ((hi 4).div_const p.τF)] at hF
    simp only [integral_div, integral_const_mul] at hE hA hS hD hF
    rw [integral_neg, integral_div] at hE
    have jA : (∫ t in Set.Ici (0 : ℝ), x t 1) = p.τA := by
      have h : (∫ t in Set.Ici (0 : ℝ), x t 1) / p.τA = 1 := by linarith [hE, hA]
      simpa using (div_eq_iff (ne_of_gt hp.τA_pos)).mp h
    have jS : (∫ t in Set.Ici (0 : ℝ), x t 2) = p.τS := by
      have ja : (∫ t in Set.Ici (0 : ℝ), x t 1) / p.τA = 1 := by linarith [hE, hA]
      have h : (∫ t in Set.Ici (0 : ℝ), x t 2) / p.τS = 1 := by linarith [ja, hS]
      simpa using (div_eq_iff (ne_of_gt hp.τS_pos)).mp h
    have jD : (∫ t in Set.Ici (0 : ℝ), x t 3) / p.τD = sheddingPerCase p := by
      rw [jA, jS] at hD
      unfold sheddingPerCase
      linarith [hD]
    have jF : (∫ t in Set.Ici (0 : ℝ), x t 4) / p.τF = sheddingPerCase p := by
      linarith [jD, hF]
    refine ⟨hi, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integral_add ((hi 1).const_mul p.βA) ((hi 2).const_mul p.βS),
        integral_const_mul, integral_const_mul, jA, jS]
      rfl
    · rw [integral_div]
      exact jD
    · rw [integral_div]
      exact jF
    · simpa only [mul_comm] using (div_eq_iff (ne_of_gt hp.τD_pos)).mp jD
    · simpa only [mul_comm] using (div_eq_iff (ne_of_gt hp.τF_pos)).mp jF
  · intro q hq
    rw [hmasked q q q q hq hq hq hq, hbase]
    unfold sheddingPerCase
    ring
  · intro μ hμ hμpos hμlt hshed
    let b := p.βD * p.τD + p.βF * p.τF
    have hbnonneg : 0 ≤ b :=
      add_nonneg (mul_nonneg hp.βD_nonneg hp.τD_pos.le)
        (mul_nonneg hp.βF_nonneg hp.τF_pos.le)
    have hb : 0 < b := by
      by_contra h
      have hz : b = 0 := le_antisymm (le_of_not_gt h) hbnonneg
      have hfrac : dropletFraction p = 0 := by
        change p.βD * p.τD / b = 0
        rw [hz, div_zero]
      rw [hμ, hfrac] at hμpos
      exact (lt_irrefl 0) hμpos
    have hμb : μ * b = p.βD * p.τD := by
      rw [hμ]
      exact div_mul_cancel₀ _ (ne_of_gt hb)
    have hfb : (1 - μ) * b = p.βF * p.τF := by
      dsimp [b] at hμb ⊢
      nlinarith [hμb]
    have hβF : 0 < p.βF := by
      have hprod := mul_pos (sub_pos.mpr hμlt) hb
      rw [hfb] at hprod
      exact (mul_pos_iff_of_pos_right hp.τF_pos).mp hprod
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbase]
      apply (eq_div_iff (ne_of_gt (mul_pos (mul_pos hshed hp.N_pos) hp.τD_pos))).2
      change p.βD * (sheddingPerCase p * p.N * p.τD) =
        μ * (b * sheddingPerCase p * p.N)
      linear_combination -(sheddingPerCase p * p.N) * hμb
    · rw [hbase]
      apply (eq_div_iff (ne_of_gt (mul_pos (mul_pos hshed hp.N_pos) hp.τF_pos))).2
      change p.βF * (sheddingPerCase p * p.N * p.τF) =
        (1 - μ) * (b * sheddingPerCase p * p.N)
      linear_combination -(sheddingPerCase p * p.N) * hfb
    · apply (div_eq_iff (ne_of_gt hβF)).2
      field_simp [ne_of_gt (sub_pos.mpr hμlt), ne_of_gt hp.τD_pos]
      nlinarith [hμb, hfb]
    · intro m mD mF hm hD hF
      rw [hmasked m m mD mF hm hm hD hF, hbase]
      unfold sheddingPerCase
      linear_combination -(m * mD * (p.βA * p.τA + p.βS * p.τS) * p.N) * hμb -
        (m * mF * (p.βA * p.τA + p.βS * p.τS) * p.N) * hfb

end WantedExt.Biology.SEIRDropletFomiteWanted
