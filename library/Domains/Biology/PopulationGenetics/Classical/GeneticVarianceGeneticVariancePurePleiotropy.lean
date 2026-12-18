/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Classical.GeneticVariance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Domains.Biology.PopulationGenetics.Classical.StationaryCumulants
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Genetic variance under pure pleiotropy

The definitions are in `Domains.Biology.PopulationGenetics.Classical.GeneticVariance`.

## Main results

`WantedExt.Biology.GeneticVarianceWanted.genetic_variance_pure_pleiotropy`: for the isogenic
selection-mutation recurrence with `ν > 0`, `X > 0` almost surely and mutation law invariant
under trait reflection `Z ↦ -Z`, the **diploid** generation variances increase to
`2 * ν * E_m[Z²/S]`, where `S = 1 - exp(-X)`. The haplotype variances converge to half that
value. The theorem gives domination bounds and, under independence of `S` and `Z`, the
harmonic-mean formula. The diploid variance identity holds for every weak probability limit
of the haplotype laws. The second-cumulant identity requires its trait MGF to be finite in a
neighborhood of zero.

The proof tracks the weighted moments `∫ exp(-t x)` and `∫ z² exp(-t x)` of each generation:
selection shifts `t` by one, and the independent Poisson mutations, whose law is symmetric in the
trait, add `ν * ∫ z² exp(-t x) dm` to their ratio. Summing the resulting geometric series in `t`
gives the persistence weight `1 / (1 - exp(-x))`. A weak limit is a fixed point of the recurrence,
which bounds its trait second moment below, and lower semicontinuity bounds it above.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on quantitative
traits", Philosophical Transactions of the Royal Society B 360 (2005), 1411–1425,
Appendix A(a)(i), equations A15–A18, https://doi.org/10.1098/rstb.2005.1667.
-/

@[expose] public section

namespace WantedExt.Biology.GeneticVarianceWanted

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.StationaryCumulantsWanted
open scoped BigOperators NNReal ENNReal Topology BoundedContinuousFunction

/-- Reflection of the trait coordinate. -/
private def flipZ (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private lemma measurable_flipZ : Measurable flipZ :=
  measurable_fst.prodMk measurable_snd.neg

/-- The law of the sum of two independent effects. -/
private noncomputable def conv (F G : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (F.prod G).map (fun p => p.1 + p.2)

/-- The selection weight `exp (-t x)` after `t` generations. -/
private noncomputable def wt (t : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t * p.1)))

private lemma measurable_wt (t : ℕ) : Measurable (wt t) := by
  unfold wt
  fun_prop

private lemma wt_add (t : ℕ) (p q : ℝ × ℝ) : wt t (p + q) = wt t p * wt t q := by
  simp only [wt, Prod.fst_add]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

private lemma wt_zero (p : ℝ × ℝ) : wt 0 p = 1 := by
  simp [wt]

/-- The weighted mass `∫ exp (-t x)`. -/
private noncomputable def massF (F : Measure (ℝ × ℝ)) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ p, wt t p ∂F

/-- The weighted trait second moment `∫ z² exp (-t x)`. -/
private noncomputable def quadF (F : Measure (ℝ × ℝ)) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * wt t p ∂F

private lemma measurable_quad_integrand (t : ℕ) :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2) * wt t p) := by
  have := measurable_wt t
  fun_prop

private lemma massF_zero (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] : massF F 0 = 1 := by
  simp [massF, wt_zero]

private lemma quadF_zero (F : Measure (ℝ × ℝ)) :
    quadF F 0 = secondMoment F (fun p => p.2) := by
  simp [quadF, wt_zero, secondMoment]

private lemma massF_dirac (t : ℕ) : massF (Measure.dirac 0) t = 1 := by
  simp [massF, wt]

private lemma quadF_dirac (t : ℕ) : quadF (Measure.dirac 0) t = 0 := by
  simp [quadF]

private lemma lintegral_comp_flipZ {F : Measure (ℝ × ℝ)} (hF : F.map flipZ = F)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ p, g (flipZ p) ∂F = ∫⁻ p, g p ∂F := by
  conv_rhs => rw [← hF]
  rw [lintegral_map hg measurable_flipZ]

/-- The parallelogram identity for the trait of a sum, with one symmetric factor. -/
private lemma lintegral_prod_sq_add {F G : Measure (ℝ × ℝ)} [SFinite F] [SFinite G]
    (hF : F.map flipZ = F) (t : ℕ) :
    ∫⁻ p, ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) ∂(F.prod G) =
      quadF F t * massF G t + massF F t * quadF G t := by
  have hw := measurable_wt t
  have hmeas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2)) := by
    fun_prop
  have hmap : (F.prod G).map (Prod.map flipZ id) = F.prod G := by
    rw [← Measure.map_prod_map F G measurable_flipZ measurable_id, hF, Measure.map_id]
  have hflip : ∫⁻ p, ENNReal.ofReal ((-p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) ∂(F.prod G) =
      ∫⁻ p, ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) ∂(F.prod G) := by
    conv_rhs => rw [← hmap]
    rw [lintegral_map hmeas (measurable_flipZ.prodMap measurable_id)]
    rfl
  have hsum : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) +
        ENNReal.ofReal ((-p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) =
      2 * ((ENNReal.ofReal (p.1.2 ^ 2) * wt t p.1) * wt t p.2) +
        2 * (wt t p.1 * (ENNReal.ofReal (p.2.2 ^ 2) * wt t p.2)) := by
    intro p
    have hreal : (p.1.2 + p.2.2) ^ 2 + (-p.1.2 + p.2.2) ^ 2 = 2 * p.1.2 ^ 2 + 2 * p.2.2 ^ 2 := by
      ring
    have h : ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) + ENNReal.ofReal ((-p.1.2 + p.2.2) ^ 2) =
        2 * ENNReal.ofReal (p.1.2 ^ 2) + 2 * ENNReal.ofReal (p.2.2 ^ 2) := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hreal,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc _ = (ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) + ENNReal.ofReal ((-p.1.2 + p.2.2) ^ 2)) *
          (wt t p.1 * wt t p.2) := by ring
      _ = _ := by rw [h]; ring
  have e1 : ∫⁻ p, (ENNReal.ofReal (p.1.2 ^ 2) * wt t p.1) * wt t p.2 ∂(F.prod G) =
      quadF F t * massF G t :=
    lintegral_prod_mul (f := fun x => ENNReal.ofReal (x.2 ^ 2) * wt t x) (g := wt t)
      (measurable_quad_integrand t).aemeasurable hw.aemeasurable
  have e2 : ∫⁻ p, wt t p.1 * (ENNReal.ofReal (p.2.2 ^ 2) * wt t p.2) ∂(F.prod G) =
      massF F t * quadF G t :=
    lintegral_prod_mul (f := wt t) (g := fun x => ENNReal.ofReal (x.2 ^ 2) * wt t x)
      hw.aemeasurable (measurable_quad_integrand t).aemeasurable
  have h2 : ∫⁻ p, ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) ∂(F.prod G) +
      ∫⁻ p, ENNReal.ofReal ((p.1.2 + p.2.2) ^ 2) * (wt t p.1 * wt t p.2) ∂(F.prod G) =
      2 * (quadF F t * massF G t + massF F t * quadF G t) := by
    nth_rewrite 2 [← hflip]
    rw [← lintegral_add_left hmeas]
    simp_rw [hsum]
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop), e1, e2, mul_add]
  rw [← two_mul] at h2
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h2

private lemma measurable_add_pair :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) :=
  measurable_fst.add measurable_snd

private lemma massF_conv (F G : Measure (ℝ × ℝ)) [SFinite F] [SFinite G] (t : ℕ) :
    massF (conv F G) t = massF F t * massF G t := by
  rw [massF, conv, lintegral_map (measurable_wt t) measurable_add_pair]
  simp_rw [wt_add]
  exact lintegral_prod_mul (measurable_wt t).aemeasurable (measurable_wt t).aemeasurable

private lemma quadF_conv {F G : Measure (ℝ × ℝ)} [SFinite F] [SFinite G]
    (hF : F.map flipZ = F) (t : ℕ) :
    quadF (conv F G) t = quadF F t * massF G t + massF F t * quadF G t := by
  rw [quadF, conv, lintegral_map (measurable_quad_integrand t) measurable_add_pair]
  simp_rw [wt_add, Prod.snd_add]
  exact lintegral_prod_sq_add hF t

private lemma conv_symm {F G : Measure (ℝ × ℝ)} [SFinite F] [SFinite G]
    (hF : F.map flipZ = F) (hG : G.map flipZ = G) :
    (conv F G).map flipZ = conv F G := by
  rw [conv, Measure.map_map measurable_flipZ measurable_add_pair]
  have : flipZ ∘ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) =
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ∘ Prod.map flipZ flipZ := by
    funext p
    simp only [Function.comp_apply, flipZ, Prod.fst_add, Prod.snd_add, neg_add]
    rfl
  rw [this, ← Measure.map_map measurable_add_pair (measurable_flipZ.prodMap measurable_flipZ),
    ← Measure.map_prod_map F G measurable_flipZ measurable_flipZ, hF, hG]

/-- The normalizing factor of selection. -/
private noncomputable def tiltC (F : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ p, Real.exp (-p.1) ∂F)⁻¹

private lemma lintegral_tilt (F : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ≥0∞) (t : ℕ) :
    ∫⁻ p, g p * wt t p ∂(F.tilted (fun p => -p.1)) =
      tiltC F * ∫⁻ p, g p * wt (t + 1) p ∂F := by
  rw [lintegral_tilted, tiltC, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have : ENNReal.ofReal (Real.exp (-p.1)) * wt t p = wt (t + 1) p := by
    rw [wt, wt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    push_cast
    ring_nf
  calc _ = ENNReal.ofReal (∫ p, Real.exp (-p.1) ∂F)⁻¹ *
        (g p * (ENNReal.ofReal (Real.exp (-p.1)) * wt t p)) := by ring
    _ = _ := by rw [this]

private lemma massF_tilt (F : Measure (ℝ × ℝ)) (t : ℕ) :
    massF (F.tilted (fun p => -p.1)) t = tiltC F * massF F (t + 1) := by
  have := lintegral_tilt F (fun _ => 1) t
  simp only [one_mul] at this
  exact this

private lemma quadF_tilt (F : Measure (ℝ × ℝ)) (t : ℕ) :
    quadF (F.tilted (fun p => -p.1)) t = tiltC F * quadF F (t + 1) :=
  lintegral_tilt F (fun p => ENNReal.ofReal (p.2 ^ 2)) t

private lemma tilt_symm {F : Measure (ℝ × ℝ)} (hF : F.map flipZ = F) :
    (F.tilted (fun p => -p.1)).map flipZ = F.tilted (fun p => -p.1) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg measurable_flipZ, lintegral_tilted, lintegral_tilted]
  exact lintegral_comp_flipZ hF (g := fun p =>
    ENNReal.ofReal (Real.exp (-p.1) / ∫ x, Real.exp (-x.1) ∂F) * g p) (by fun_prop)

/-- The law of the sum of `j` independent mutation effects. -/
private noncomputable def piSum (m : Measure (ℝ × ℝ)) (j : ℕ) : Measure (ℝ × ℝ) :=
  (Measure.pi (fun _ : Fin j => m)).map (fun q => ∑ i, q i)

private lemma measurable_finSum (n : ℕ) :
    Measurable (fun q : Fin n → ℝ × ℝ => ∑ i, q i) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private lemma piSum_zero (m : Measure (ℝ × ℝ)) : piSum m 0 = Measure.dirac 0 := by
  rw [piSum, Measure.pi_of_empty, Measure.map_dirac' (measurable_finSum 0)]
  simp

private lemma piSum_succ (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (j : ℕ) :
    piSum m (j + 1) = conv m (piSum m j) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => m) 0
  have hfun : (fun q : Fin (j + 1) → ℝ × ℝ => ∑ i, q i) =
      ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ∘
        Prod.map id (fun q : Fin j → ℝ × ℝ => ∑ i, q i)) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) 0 := by
    funext q
    simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rw [piSum, hfun, ← Measure.map_map
    (measurable_add_pair.comp (measurable_id.prodMap (measurable_finSum j))) he.measurable,
    he.map_eq, ← Measure.map_map measurable_add_pair (measurable_id.prodMap (measurable_finSum j)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_finSum j), Measure.map_id]
  rfl

private instance piSum_prob (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (j : ℕ) :
    IsProbabilityMeasure (piSum m j) := by
  unfold piSum
  infer_instance

private lemma piSum_symm (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (hm : m.map flipZ = m) :
    ∀ j, (piSum m j).map flipZ = piSum m j
  | 0 => by
    rw [piSum_zero, Measure.map_dirac' measurable_flipZ]
    simp only [flipZ, Prod.fst_zero, Prod.snd_zero, neg_zero]
    rfl
  | j + 1 => by
    rw [piSum_succ]
    exact conv_symm hm (piSum_symm m hm j)

private lemma massF_piSum (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (t : ℕ) :
    ∀ j, massF (piSum m j) t = massF m t ^ j
  | 0 => by rw [piSum_zero, massF_dirac, pow_zero]
  | j + 1 => by rw [piSum_succ, massF_conv, massF_piSum m t j, pow_succ']

private lemma quadF_piSum (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hm : m.map flipZ = m) (t : ℕ) :
    ∀ j, quadF (piSum m (j + 1)) t = ((j + 1 : ℕ) : ℝ≥0∞) * quadF m t * massF m t ^ j
  | 0 => by
    rw [piSum_succ, quadF_conv hm, piSum_zero, massF_dirac, quadF_dirac]
    simp
  | j + 1 => by
    rw [piSum_succ, quadF_conv hm, quadF_piSum m hm t j, massF_piSum]
    push_cast
    ring

private lemma lintegral_compound (m : Measure (ℝ × ℝ)) (ν : ℝ≥0) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, g p ∂compoundMutation m ν =
      ∑' j, poissonMeasure ν {j} * ∫⁻ p, g p ∂piSum m j := by
  rw [compoundMutation, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  rfl

private lemma poisson_succ (ν : ℝ≥0) (j : ℕ) :
    poissonMeasure ν {j + 1} * ((j + 1 : ℕ) : ℝ≥0∞) = (ν : ℝ≥0∞) * poissonMeasure ν {j} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private instance compound_prob (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (ν : ℝ≥0) :
    IsProbabilityMeasure (compoundMutation m ν) := by
  constructor
  have h := lintegral_compound m ν (fun _ => 1)
  simp only [lintegral_one, measure_univ, mul_one] at h
  rw [h]
  have hP : (Measure.sum fun n => poissonMeasure ν {n} • Measure.dirac n) Set.univ = 1 := by
    rw [Measure.sum_smul_dirac]
    exact measure_univ
  rw [Measure.sum_apply _ MeasurableSet.univ] at hP
  simpa using hP

private lemma compound_symm (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hm : m.map flipZ = m) (ν : ℝ≥0) :
    (compoundMutation m ν).map flipZ = compoundMutation m ν := by
  rw [compoundMutation, Measure.map_sum measurable_flipZ.aemeasurable]
  congr 1
  funext j
  rw [Measure.map_smul _ measurable_flipZ.aemeasurable]
  exact congrArg (poissonMeasure ν {j} • ·) (piSum_symm m hm j)

private lemma quadF_compound (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hm : m.map flipZ = m) (ν : ℝ≥0) (t : ℕ) :
    quadF (compoundMutation m ν) t = ν * quadF m t * massF (compoundMutation m ν) t := by
  rw [quadF, massF, lintegral_compound, lintegral_compound,
    tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * wt t p ∂piSum m 0 = 0 := by
    rw [piSum_zero]
    exact quadF_dirac t
  rw [h0, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  change poissonMeasure ν {j + 1} * quadF (piSum m (j + 1)) t =
    ν * quadF m t * (poissonMeasure ν {j} * massF (piSum m j) t)
  rw [quadF_piSum m hm, massF_piSum]
  calc _ = (poissonMeasure ν {j + 1} * ((j + 1 : ℕ) : ℝ≥0∞)) * quadF m t * massF m t ^ j := by
        ring
    _ = _ := by rw [poisson_succ]; ring

/-- One generation of selection followed by mutation. -/
private noncomputable def evolve (m : Measure (ℝ × ℝ)) (ν : ℝ≥0) (F : Measure (ℝ × ℝ)) :
    Measure (ℝ × ℝ) :=
  conv (F.tilted (fun p => -p.1)) (compoundMutation m ν)

private lemma evolve_symm (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hm : m.map flipZ = m) (ν : ℝ≥0) {F : Measure (ℝ × ℝ)} [IsFiniteMeasure F]
    (hF : F.map flipZ = F) : (evolve m ν F).map flipZ = evolve m ν F :=
  conv_symm (tilt_symm hF) (compound_symm m hm ν)

private lemma massF_evolve (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (ν : ℝ≥0)
    (F : Measure (ℝ × ℝ)) [IsFiniteMeasure F] (t : ℕ) :
    massF (evolve m ν F) t =
      tiltC F * massF F (t + 1) * massF (compoundMutation m ν) t := by
  rw [evolve, massF_conv, massF_tilt]

private lemma quadF_evolve (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hm : m.map flipZ = m) (ν : ℝ≥0) {F : Measure (ℝ × ℝ)} [IsFiniteMeasure F]
    (hF : F.map flipZ = F) (t : ℕ) :
    quadF (evolve m ν F) t = tiltC F * (quadF F (t + 1) + ν * quadF m t * massF F (t + 1)) *
      massF (compoundMutation m ν) t := by
  rw [evolve, quadF_conv (tilt_symm hF), quadF_tilt, massF_tilt, quadF_compound m hm]
  ring

private lemma sum_range_shift (g : ℕ → ℝ≥0∞) (t τ : ℕ) :
    ∑ s ∈ Finset.range (τ + 1), g (t + s) = g t + ∑ s ∈ Finset.range τ, g (t + 1 + s) := by
  rw [Finset.sum_range_succ', add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  omega


private lemma quadF_pop (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (hm : m.map flipZ = m)
    (ν : ℝ≥0) (f : ℕ → Measure (ℝ × ℝ)) (hprob : ∀ τ, IsProbabilityMeasure (f τ))
    (hsym : ∀ τ, (f τ).map flipZ = f τ) (hisogenic : f 0 = Measure.dirac (0, 0))
    (hevol : ∀ τ, f (τ + 1) = evolve m ν (f τ)) (τ : ℕ) :
    ∀ t, quadF (f τ) t = ν * (∑ s ∈ Finset.range τ, quadF m (t + s)) * massF (f τ) t := by
  induction τ with
  | zero =>
    intro t
    rw [hisogenic, Prod.mk_zero_zero, quadF_dirac]
    simp
  | succ τ ih =>
    intro t
    have := hprob τ
    rw [hevol τ, quadF_evolve m hm ν (hsym τ), massF_evolve, ih (t + 1), sum_range_shift]
    ring

private lemma tsum_quadF (m : Measure (ℝ × ℝ)) (hpos : ∀ᵐ p ∂m, 0 < p.1) :
    ∑' s : ℕ, quadF m s = weightedSecondMoment m := by
  simp only [quadF]
  rw [← lintegral_tsum fun s => (measurable_quad_integrand s).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with p hp
  rw [ENNReal.tsum_mul_left]
  have hS : 0 < 1 - Real.exp (-p.1) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    linarith
  have hwt : ∀ s : ℕ, wt s p = ENNReal.ofReal (Real.exp (-p.1)) ^ s := by
    intro s
    rw [wt, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    ring_nf
  have hgeom : ∑' s : ℕ, wt s p = ENNReal.ofReal (1 / selectionCoefficient p) := by
    simp_rw [hwt]
    rw [ENNReal.tsum_geometric, selectionCoefficient, one_div, ENNReal.ofReal_inv_of_pos hS,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  rw [hgeom, ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]

private lemma integral_odd {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → α}
    (hφ : Measurable φ) (hμ : μ.map φ = μ) {X : α → ℝ} (hX : Measurable X)
    (hodd : ∀ a, X (φ a) = -X a) : ∫ a, X a ∂μ = 0 := by
  have h := integral_map (μ := μ) hφ.aemeasurable hX.aestronglyMeasurable
  rw [hμ] at h
  simp only [hodd, integral_neg] at h
  linarith

private lemma integral_snd_eq_zero {F : Measure (ℝ × ℝ)} (hF : F.map flipZ = F) :
    ∫ p, p.2 ∂F = 0 :=
  integral_odd measurable_flipZ hF measurable_snd fun _ => rfl

private lemma evariance_snd {F : Measure (ℝ × ℝ)} (hF : F.map flipZ = F) :
    evariance (fun p => p.2) F = secondMoment F (fun p => p.2) := by
  simp only [evariance_eq_lintegral_ofReal, integral_snd_eq_zero hF, sub_zero, secondMoment]

private lemma diploid_eq {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] (hF : F.map flipZ = F) :
    diploidVariance F = 2 * evariance (fun p => p.2) F := by
  have hmap : (F.prod F).map (Prod.map flipZ flipZ) = F.prod F := by
    rw [← Measure.map_prod_map F F measurable_flipZ measurable_flipZ, hF]
  have hmean : ∫ p, (p.1.2 + p.2.2) ∂(F.prod F) = 0 :=
    integral_odd (measurable_flipZ.prodMap measurable_flipZ) hmap (by fun_prop)
      fun a => by simp only [Prod.map_fst, Prod.map_snd, flipZ, neg_add]
  have h := lintegral_prod_sq_add (G := F) hF 0
  simp only [wt_zero, mul_one] at h
  rw [diploidVariance, evariance_snd hF, evariance_eq_lintegral_ofReal]
  simp only [hmean, sub_zero]
  rw [h, massF_zero, quadF_zero]
  ring

private lemma ratio_le {z S U k : ℝ} (hS : 0 < S) (h : |z| ≤ k * Real.sqrt S * |U|) :
    z ^ 2 / S ≤ k ^ 2 * U ^ 2 := by
  rw [div_le_iff₀ hS]
  have := pow_le_pow_left₀ (abs_nonneg z) h 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hS.le, sq_abs] at this
  linarith

private lemma measurable_selectionCoefficient : Measurable selectionCoefficient := by
  unfold selectionCoefficient
  fun_prop

private lemma lintegral_fst_eq {η : Measure ((ℝ × ℝ) × ℝ)} {m : Measure (ℝ × ℝ)}
    (hηm : η.map Prod.fst = m) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂m = ∫⁻ q, g q.1 ∂η := by
  rw [← hηm, lintegral_map hg measurable_fst]

private lemma selection_pos_of_fst {η : Measure ((ℝ × ℝ) × ℝ)} {m : Measure (ℝ × ℝ)}
    (hηm : η.map Prod.fst = m) (hpos : ∀ᵐ p ∂m, 0 < p.1) :
    ∀ᵐ q ∂η, 0 < selectionCoefficient q.1 := by
  have h : ∀ᵐ p ∂(η.map Prod.fst), 0 < p.1 := by
    rw [hηm]
    exact hpos
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with q hq
  have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)
  simp only [selectionCoefficient]
  linarith

private lemma measurable_weight_integrand :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2 / selectionCoefficient p)) := by
  have := measurable_selectionCoefficient
  fun_prop

private lemma continuous_shift_integral (C : Measure (ℝ × ℝ)) [IsProbabilityMeasure C]
    (g : (ℝ × ℝ) →ᵇ ℝ) : Continuous (fun p : ℝ × ℝ => ∫ q, g (p + q) ∂C) :=
  continuous_of_dominated (bound := fun _ => ‖g‖)
    (fun _ => (g.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun _ => g.continuous.comp (continuous_id.add continuous_const))

private lemma norm_exp_neg_max_le (p : ℝ × ℝ) : ‖Real.exp (-max p.1 0)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [le_max_right p.1 0]

/-- The bounded selection weight `exp (-max x 0)`. -/
private noncomputable def expNeg : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => Real.exp (-max p.1 0))
    (by fun_prop) 1 norm_exp_neg_max_le

/-- The test function `p ↦ exp (-max x 0) * ∫ g (p + q) dC(q)` after one generation. -/
private noncomputable def selAvg (C : Measure (ℝ × ℝ)) [IsProbabilityMeasure C]
    (g : (ℝ × ℝ) →ᵇ ℝ) : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (∫ q, g (p + q) ∂C) * Real.exp (-max p.1 0))
    ((continuous_shift_integral C g).mul (by fun_prop)) ‖g‖ fun p => by
      rw [norm_mul]
      have h1 : ‖∫ q, g (p + q) ∂C‖ ≤ ‖g‖ := by
        have := norm_integral_le_of_norm_le_const (μ := C)
          (ae_of_all _ fun q => g.norm_coe_le_norm (p + q))
        simpa using this
      calc ‖∫ q, g (p + q) ∂C‖ * ‖Real.exp (-max p.1 0)‖ ≤ ‖g‖ * 1 :=
            mul_le_mul h1 (norm_exp_neg_max_le p) (norm_nonneg _) (norm_nonneg _)
        _ = ‖g‖ := mul_one _

private lemma integral_evolve (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (ν : ℝ≥0)
    {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] (hF : ∀ᵐ p ∂F, 0 ≤ p.1)
    (g : (ℝ × ℝ) →ᵇ ℝ) :
    ∫ p, g p ∂evolve m ν F =
      (∫ p, selAvg (compoundMutation m ν) g p ∂F) / ∫ p, expNeg p ∂F := by
  have hexp : ∀ᵐ p ∂F, Real.exp (-p.1) = expNeg p := by
    filter_upwards [hF] with p hp
    simp [expNeg, max_eq_left hp]
  have hZ : ∫ p, Real.exp (-p.1) ∂F = ∫ p, expNeg p ∂F := integral_congr_ae hexp
  let gs : ((ℝ × ℝ) × (ℝ × ℝ)) →ᵇ ℝ := g.compContinuous ⟨fun p => p.1 + p.2, by fun_prop⟩
  rw [evolve, conv, integral_map measurable_add_pair.aemeasurable g.continuous.aestronglyMeasurable,
    integral_prod (fun x : (ℝ × ℝ) × (ℝ × ℝ) => g (x.1 + x.2)) (gs.integrable _), integral_tilted,
    hZ, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hexp] with p hp
  simp only [selAvg, BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul, hp]
  simp only [expNeg, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  ring

private lemma limit_symm {f : ℕ → Measure (ℝ × ℝ)} {L : Measure (ℝ × ℝ)} [IsFiniteMeasure L]
    (hsym : ∀ τ, (f τ).map flipZ = f τ)
    (hconv : ∀ g : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun τ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂L))) :
    L.map flipZ = L := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  let g' : (ℝ × ℝ) →ᵇ ℝ := g.compContinuous ⟨flipZ, continuous_fst.prodMk continuous_snd.neg⟩
  have hg' : ∀ μ : Measure (ℝ × ℝ), ∫ p, g p ∂μ.map flipZ = ∫ p, g' p ∂μ := fun μ =>
    integral_map measurable_flipZ.aemeasurable g.continuous.aestronglyMeasurable
  rw [hg']
  refine tendsto_nhds_unique (hconv g') ?_
  have : ∀ τ, ∫ p, g' p ∂f τ = ∫ p, g p ∂f τ := fun τ => by
    rw [← hg', hsym τ]
  simp_rw [this]
  exact hconv g

private lemma limit_nonneg {f : ℕ → Measure (ℝ × ℝ)} {L : Measure (ℝ × ℝ)} [IsFiniteMeasure L]
    (hnn : ∀ τ, ∀ᵐ p ∂f τ, 0 ≤ p.1)
    (hconv : ∀ g : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun τ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂L))) :
    ∀ᵐ p ∂L, 0 ≤ p.1 := by
  have hnonneg : ∀ p : ℝ × ℝ, 0 ≤ min (max (-p.1) 0) 1 := fun p =>
    le_min (le_max_right _ _) zero_le_one
  let g : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => min (max (-p.1) 0) 1) (by fun_prop) 1 fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg p)]
      exact min_le_right _ _
  have hzero : ∀ τ, ∫ p, g p ∂f τ = 0 := fun τ => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hnn τ] with p hp
    simp [g, hp]
  have hL : ∫ p, g p ∂L = 0 := by
    refine tendsto_nhds_unique (hconv g) ?_
    simp_rw [hzero]
    exact tendsto_const_nhds
  have hae := (integral_eq_zero_iff_of_nonneg (fun p => hnonneg p) (g.integrable L)).1 hL
  filter_upwards [hae] with p hp
  have hp' : min (max (-p.1) 0) 1 = 0 := hp
  by_contra h
  have : 0 < min (max (-p.1) 0) 1 := lt_min (lt_max_of_lt_left (by linarith)) one_pos
  linarith

private lemma limit_fixed (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (ν : ℝ≥0)
    {f : ℕ → Measure (ℝ × ℝ)} (hprob : ∀ τ, IsProbabilityMeasure (f τ))
    (hnn : ∀ τ, ∀ᵐ p ∂f τ, 0 ≤ p.1) (hevol : ∀ τ, f (τ + 1) = evolve m ν (f τ))
    {L : Measure (ℝ × ℝ)} [IsProbabilityMeasure L]
    (hconv : ∀ g : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun τ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂L)))
    (hLnn : ∀ᵐ p ∂L, 0 ≤ p.1) : evolve m ν L = L := by
  have : IsFiniteMeasure (evolve m ν L) := by
    unfold evolve conv
    infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have h1 : Tendsto (fun τ => ∫ p, g p ∂f (τ + 1)) atTop (𝓝 (∫ p, g p ∂L)) :=
    (hconv g).comp (tendsto_add_atTop_nat 1)
  have hfun : (fun τ => ∫ p, g p ∂f (τ + 1)) = fun τ =>
      (∫ p, selAvg (compoundMutation m ν) g p ∂f τ) / ∫ p, expNeg p ∂f τ := by
    funext τ
    have := hprob τ
    rw [hevol τ, integral_evolve m ν (hnn τ) g]
  have hpos : 0 < ∫ p, expNeg p ∂L :=
    integral_exp_pos (f := fun p : ℝ × ℝ => -max p.1 0) (expNeg.integrable L)
  have h2 : Tendsto (fun τ => ∫ p, g p ∂f (τ + 1)) atTop (𝓝 (∫ p, g p ∂evolve m ν L)) := by
    rw [hfun, integral_evolve m ν hLnn g]
    exact (hconv _).div (hconv expNeg) hpos.ne'
  exact tendsto_nhds_unique h2 h1

private lemma quadF_fixed_lower (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (hm : m.map flipZ = m) (ν : ℝ≥0) {L : Measure (ℝ × ℝ)} [IsProbabilityMeasure L]
    (hL : L.map flipZ = L) (hfix : evolve m ν L = L) (n : ℕ) :
    ∀ t, ν * (∑ s ∈ Finset.range n, quadF m (t + s)) * massF L t ≤ quadF L t := by
  induction n with
  | zero =>
    intro t
    simp
  | succ n ih =>
    intro t
    have hq := quadF_evolve m hm ν hL t
    have hM := massF_evolve m ν L t
    rw [hfix] at hq hM
    have h := ih (t + 1)
    rw [hq, hM, sum_range_shift]
    calc (ν : ℝ≥0∞) * (quadF m t + ∑ s ∈ Finset.range n, quadF m (t + 1 + s)) *
          (tiltC L * massF L (t + 1) * massF (compoundMutation m ν) t) =
        tiltC L * (ν * (∑ s ∈ Finset.range n, quadF m (t + 1 + s)) * massF L (t + 1) +
          ν * quadF m t * massF L (t + 1)) * massF (compoundMutation m ν) t := by ring
      _ ≤ _ := by gcongr

private lemma secondMoment_limit_le {f : ℕ → Measure (ℝ × ℝ)}
    (hprob : ∀ τ, IsProbabilityMeasure (f τ)) {L : Measure (ℝ × ℝ)} [IsProbabilityMeasure L]
    (hconv : ∀ g : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun τ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂L)))
    {B : ℝ≥0∞} (hB : ∀ τ, secondMoment (f τ) (fun p => p.2) ≤ B) :
    secondMoment L (fun p => p.2) ≤ B := by
  rcases eq_or_ne B ⊤ with rfl | hBtop
  · exact le_top
  have hnonneg : ∀ (K : ℕ) (p : ℝ × ℝ), 0 ≤ min (p.2 ^ 2) (K : ℝ) := fun K p =>
    le_min (sq_nonneg _) (Nat.cast_nonneg _)
  let gK : ℕ → (ℝ × ℝ) →ᵇ ℝ := fun K => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => min (p.2 ^ 2) (K : ℝ)) (by fun_prop) K fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg K p)]
      exact min_le_right _ _
  have hK : ∀ K : ℕ, ∫⁻ p, ENNReal.ofReal (min (p.2 ^ 2) (K : ℝ)) ∂L ≤ B := by
    intro K
    have hle : ∀ τ, ∫ p, gK K p ∂f τ ≤ B.toReal := by
      intro τ
      have := hprob τ
      change ∫ p, min (p.2 ^ 2) (K : ℝ) ∂f τ ≤ B.toReal
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnonneg K))
        (gK K).continuous.aestronglyMeasurable]
      refine ENNReal.toReal_mono hBtop ((lintegral_mono fun p => ?_).trans (hB τ))
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hlim := le_of_tendsto' (hconv (gK K)) hle
    have heq := ofReal_integral_eq_lintegral_ofReal ((gK K).integrable L)
      (ae_of_all _ (hnonneg K))
    calc ∫⁻ p, ENNReal.ofReal (min (p.2 ^ 2) (K : ℝ)) ∂L = ENNReal.ofReal (∫ p, gK K p ∂L) :=
          heq.symm
      _ ≤ ENNReal.ofReal B.toReal := ENNReal.ofReal_le_ofReal hlim
      _ = B := ENNReal.ofReal_toReal hBtop
  have hsup : secondMoment L (fun p => p.2) =
      ⨆ K : ℕ, ∫⁻ p, ENNReal.ofReal (min (p.2 ^ 2) (K : ℝ)) ∂L := by
    have hmono : Monotone (fun (K : ℕ) (p : ℝ × ℝ) => ENNReal.ofReal (min (p.2 ^ 2) (K : ℝ))) :=
      fun K K' hKK' p => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hKK'))
    calc secondMoment L (fun p => p.2)
        = ∫⁻ p, ⨆ K : ℕ, ENNReal.ofReal (min (p.2 ^ 2) (K : ℝ)) ∂L := by
          refine lintegral_congr fun p => le_antisymm ?_ ?_
          · obtain ⟨K, hK⟩ := exists_nat_ge (p.2 ^ 2)
            exact le_iSup_of_le K (ENNReal.ofReal_le_ofReal (le_min le_rfl hK))
          · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = _ := lintegral_iSup (fun K => by fun_prop) hmono
  rw [hsup]
  exact iSup_le hK

/-- **Under pure pleiotropy the limiting genetic variance is 2 * ν * E_m[Z²/S].**
Mutation effects `(X, Z)` have probability law `m`, with `X > 0` and symmetry
under `Z ↦ -Z`. Selection acts on negative log-fitness alone, and each generation
adds an independent Poisson number of independent mutation effects. The laws `f`
start from an isogenic population and obey these measure-level dynamics, without
requiring an MGF domain or a weak limiting probability law.

The mutation mean `ν = n * μ` is strictly positive, as needed for the finiteness
equivalences. Each generation has a symmetric trait law, with mean zero whenever
integrable. Its diploid variance is twice its haplotype variance. Both variances are
nondecreasing. In the extended nonnegative reals the haplotype variance converges to
`geneticVariance f / 2` and the diploid variance to `geneticVariance f`, which equals
`2 * ν * E_m[Z²/S]`, where `S = 1 - exp(-X)`, and is finite exactly when the
persistence-weighted second moment is finite.

Independence of `S` and `Z` gives the harmonic-mean formula, including infinite
moments. Still assuming independence of `S` and `Z`, for a positive finite mutation
trait second moment the variance is finite exactly when the harmonic mean is positive;
a zero harmonic mean gives infinite variance without any weak-limit assumption.
A joint realization `(X, Z, U)` with
mutation marginal `m`, `U` independent of `S`, finite `E[U²]`, and
`|Z| ≤ k * sqrt(S) * |U|` gives the finite bound `2 * ν * k² * E[U²]`.
If `E_m[Z²]` is finite, this domination is needed only on `S < ε`, for some
`ε > 0`, giving the bound `2 * ν * (k² * E[U²] + E_m[Z²] / ε)`.

When the haplotype laws do converge weakly to a probability law, its diploid
variance equals this limit of generation variances, with the same symmetry and
zero-mean interpretation. If its trait MGF is finite in a neighbourhood of zero,
the second cumulant is the prerequisite's mixed CGF derivative `(0, 2)` and the
real-valued mutation-moment formula applies.

The source states the stationary identity (A 15), the independent case (A16) and the bound
(A17)–(A18) for a stationary law. It does not prove the generation-wise statements, the monotone
convergence of the variances, the localized bound `2 * ν * (k² * E[U²] + E_m[Z²] / ε)` or the
weak-limit statements; it states the harmonic-mean equivalence without the condition
`0 < E_m[Z²] < ∞` and the localization without `E_m[Z²] < ∞`, and prints (A18) as
`V_G = E_m[Z²/S] ≤ k² E[U²]`, without the factor `2 * ν`.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation
on quantitative traits", Philosophical Transactions of the Royal Society B
360 (2005), 1411–1425, Appendix A(a)(i), equations A15–A18,
https://doi.org/10.1098/rstb.2005.1667. -/
public theorem genetic_variance_pure_pleiotropy
    (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (ν : ℝ≥0) (hν : 0 < ν)
    (hmutation_pos : ∀ᵐ p ∂m, 0 < p.1)
    (hsymmetric : m.map (fun p => (p.1, -p.2)) = m)
    (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ τ : ℕ, IsProbabilityMeasure (f τ))
    (hpopulation_nonneg : ∀ τ : ℕ, ∀ᵐ p ∂f τ, 0 ≤ p.1)
    (hisogenic : f 0 = Measure.dirac (0, 0))
    (hevolution : ∀ τ : ℕ, f (τ + 1) =
      (((f τ).tilted (fun p => -p.1)).prod (compoundMutation m ν)).map
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2)) :
    (∀ τ : ℕ,
      (f τ).map (fun p => (p.1, -p.2)) = f τ ∧
      (Integrable (fun p => p.2) (f τ) → ∫ p, p.2 ∂f τ = 0) ∧
      evariance (fun p => p.2) (f τ) = secondMoment (f τ) (fun p => p.2) ∧
      diploidVariance (f τ) = 2 * evariance (fun p => p.2) (f τ)) ∧
    Monotone (fun τ : ℕ => evariance (fun p => p.2) (f τ)) ∧
    Monotone (fun τ : ℕ => diploidVariance (f τ)) ∧
    Tendsto (fun τ : ℕ => diploidVariance (f τ)) atTop (𝓝 (geneticVariance f)) ∧
    geneticVariance f = 2 * (⨆ τ : ℕ, evariance (fun p => p.2) (f τ)) ∧
    geneticVariance f = 2 * (ν : ℝ≥0∞) * weightedSecondMoment m ∧
    (geneticVariance f < ⊤ ↔ weightedSecondMoment m < ⊤) ∧
    (IndepFun selectionCoefficient (fun p => p.2) m →
      weightedSecondMoment m = secondMoment m (fun p => p.2) *
        (∫⁻ p, ENNReal.ofReal (1 / selectionCoefficient p) ∂m) ∧
      geneticVariance f =
        (2 * (ν : ℝ≥0∞) / harmonicSelection m) * secondMoment m (fun p => p.2) ∧
      (0 < secondMoment m (fun p => p.2) → secondMoment m (fun p => p.2) < ⊤ →
        (geneticVariance f < ⊤ ↔ 0 < harmonicSelection m) ∧
        (harmonicSelection m = 0 → geneticVariance f = ⊤))) ∧
    (∀ (η : Measure ((ℝ × ℝ) × ℝ)) (k : ℝ),
      IsProbabilityMeasure η → η.map Prod.fst = m → 0 ≤ k →
      IndepFun (fun q => selectionCoefficient q.1) (fun q => q.2) η →
      secondMoment η (fun q => q.2) < ⊤ →
      (∀ᵐ q ∂η, |q.1.2| ≤ k * Real.sqrt (selectionCoefficient q.1) * |q.2|) →
      geneticVariance f ≤
        2 * (ν : ℝ≥0∞) * ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) ∧
      2 * (ν : ℝ≥0∞) * ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) < ⊤) ∧
    (∀ (η : Measure ((ℝ × ℝ) × ℝ)) (k ε : ℝ),
      IsProbabilityMeasure η → η.map Prod.fst = m → 0 ≤ k → 0 < ε →
      IndepFun (fun q => selectionCoefficient q.1) (fun q => q.2) η →
      secondMoment η (fun q => q.2) < ⊤ → secondMoment m (fun p => p.2) < ⊤ →
      (∀ᵐ q ∂η, selectionCoefficient q.1 < ε →
        |q.1.2| ≤ k * Real.sqrt (selectionCoefficient q.1) * |q.2|) →
      geneticVariance f ≤ 2 * (ν : ℝ≥0∞) *
        (ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) +
          secondMoment m (fun p => p.2) / ENNReal.ofReal ε) ∧
      geneticVariance f < ⊤) ∧
    (∀ fLimit : Measure (ℝ × ℝ), IsProbabilityMeasure fLimit →
      (∀ g : (ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun τ : ℕ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂fLimit))) →
      fLimit.map (fun p => (p.1, -p.2)) = fLimit ∧
      (Integrable (fun p => p.2) fLimit → ∫ p, p.2 ∂fLimit = 0) ∧
      evariance (fun p => p.2) fLimit = secondMoment fLimit (fun p => p.2) ∧
      diploidVariance fLimit = 2 * evariance (fun p => p.2) fLimit ∧
      evariance (fun p => p.2) fLimit = (ν : ℝ≥0∞) * weightedSecondMoment m ∧
      diploidVariance fLimit = geneticVariance f ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Set.Ioo (-δ) δ,
          Integrable (fun p => Real.exp (v * p.2)) fLimit) →
        mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) 0 2 =
            variance (fun p => p.2) fLimit ∧
        mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) 0 2 =
            (ν : ℝ) * ∫ p, p.2 ^ 2 / selectionCoefficient p ∂m ∧
        geneticVariance f = 2 * ENNReal.ofReal (mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) 0 2)))
    := by
  have hm : m.map flipZ = m := hsymmetric
  have hevol : ∀ τ, f (τ + 1) = evolve m ν (f τ) := hevolution
  have hsym : ∀ τ, (f τ).map flipZ = f τ := by
    intro τ
    induction τ with
    | zero =>
      rw [hisogenic, Measure.map_dirac' measurable_flipZ]
      simp only [flipZ, neg_zero]
    | succ τ ih =>
      have := hprob τ
      rw [hevol τ]
      exact evolve_symm m hm ν ih
  have hvar : ∀ τ, evariance (fun p => p.2) (f τ) =
      ν * ∑ s ∈ Finset.range τ, quadF m s := by
    intro τ
    have := hprob τ
    rw [evariance_snd (hsym τ), ← quadF_zero,
      quadF_pop m hm ν f hprob hsym hisogenic hevol τ 0, massF_zero, mul_one]
    simp only [zero_add]
  have hdip : ∀ τ, diploidVariance (f τ) = 2 * evariance (fun p => p.2) (f τ) := by
    intro τ
    have := hprob τ
    exact diploid_eq (hsym τ)
  have hmono : Monotone (fun τ : ℕ => evariance (fun p => p.2) (f τ)) := by
    intro a b hab
    simp only [hvar]
    exact mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) _
  have hsupvar : ⨆ τ, evariance (fun p => p.2) (f τ) = ν * weightedSecondMoment m := by
    simp only [hvar]
    rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat, tsum_quadF m hmutation_pos]
  have hGV2 : geneticVariance f = 2 * ⨆ τ, evariance (fun p => p.2) (f τ) := by
    rw [geneticVariance, ENNReal.mul_iSup]
  have hGV : geneticVariance f = 2 * ν * weightedSecondMoment m := by
    rw [hGV2, hsupvar, mul_assoc]
  have hdipmono : Monotone (fun τ => diploidVariance (f τ)) := by
    intro a b hab
    simp only [hdip]
    exact mul_le_mul_right (hmono hab) 2
  have h2ν0 : 2 * (ν : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 hν.ne')
  have h2νtop : 2 * (ν : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
  have hsel := measurable_selectionCoefficient
  refine ⟨fun τ => ⟨hsym τ, fun _ => integral_snd_eq_zero (hsym τ), evariance_snd (hsym τ),
    hdip τ⟩, hmono, hdipmono, ?_, hGV2, hGV, ?_, ?_, ?_, ?_, ?_⟩
  · have : (fun τ => diploidVariance (f τ)) = fun τ => 2 * evariance (fun p => p.2) (f τ) :=
      funext hdip
    rw [this, geneticVariance]
    exact tendsto_atTop_iSup fun a b hab => mul_le_mul_right (hmono hab) 2
  · rw [hGV]
    constructor
    · intro h
      by_contra hW
      rw [not_lt, top_le_iff] at hW
      rw [hW, ENNReal.mul_top h2ν0] at h
      exact lt_irrefl _ h
    · intro h
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h2νtop) h
  · intro hind
    have hW : weightedSecondMoment m = secondMoment m (fun p => p.2) *
        ∫⁻ p, ENNReal.ofReal (1 / selectionCoefficient p) ∂m := by
      have hfg := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (μ := m)
        (f := fun p => ENNReal.ofReal (p.2 ^ 2))
        (g := fun p => ENNReal.ofReal (1 / selectionCoefficient p)) (by fun_prop) (by fun_prop)
        (hind.symm.comp (φ := fun z => ENNReal.ofReal (z ^ 2))
          (ψ := fun s => ENNReal.ofReal (1 / s)) (by fun_prop) (by fun_prop))
      rw [weightedSecondMoment, secondMoment, ← hfg]
      refine lintegral_congr fun p => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
    have hGVE : geneticVariance f = 2 * ν * secondMoment m (fun p => p.2) *
        ∫⁻ p, ENNReal.ofReal (1 / selectionCoefficient p) ∂m := by
      rw [hGV, hW]
      ring
    refine ⟨hW, ?_, fun hpos hfin => ?_⟩
    · rw [hGVE, harmonicSelection, div_eq_mul_inv, inv_inv]
      ring
    have ha0 : 2 * (ν : ℝ≥0∞) * secondMoment m (fun p => p.2) ≠ 0 := mul_ne_zero h2ν0 hpos.ne'
    have hatop : 2 * (ν : ℝ≥0∞) * secondMoment m (fun p => p.2) ≠ ⊤ :=
      ENNReal.mul_ne_top h2νtop hfin.ne
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hGVE, harmonicSelection, ENNReal.inv_pos]
      constructor
      · intro h hE
        rw [hE, ENNReal.mul_top ha0] at h
        exact lt_irrefl _ h
      · intro hE
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hatop) (lt_top_iff_ne_top.2 hE)
    · rw [harmonicSelection, ENNReal.inv_eq_zero] at h0
      rw [hGVE, h0, ENNReal.mul_top ha0]
  · intro η k _ hηm _ _ hU hdom
    have hle : weightedSecondMoment m ≤ ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) := by
      rw [weightedSecondMoment, lintegral_fst_eq hηm measurable_weight_integrand, secondMoment,
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ?_
      filter_upwards [selection_pos_of_fst hηm hmutation_pos, hdom] with q hq hd
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (ratio_le hq hd)
    refine ⟨?_, ?_⟩
    · rw [hGV, mul_assoc (2 * (ν : ℝ≥0∞))]
      exact mul_le_mul_right hle _
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h2νtop)
        ENNReal.ofReal_lt_top) hU
  · intro η k ε _ hηm _ hε _ hU hZ hdom
    have hpt : ∀ᵐ q ∂η, ENNReal.ofReal (q.1.2 ^ 2 / selectionCoefficient q.1) ≤
        ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (q.2 ^ 2) +
          ENNReal.ofReal (q.1.2 ^ 2) / ENNReal.ofReal ε := by
      filter_upwards [selection_pos_of_fst hηm hmutation_pos, hdom] with q hq hd
      by_cases hlt : selectionCoefficient q.1 < ε
      · calc ENNReal.ofReal (q.1.2 ^ 2 / selectionCoefficient q.1)
            ≤ ENNReal.ofReal (k ^ 2 * q.2 ^ 2) := ENNReal.ofReal_le_ofReal (ratio_le hq (hd hlt))
          _ = ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (q.2 ^ 2) :=
            ENNReal.ofReal_mul (sq_nonneg _)
          _ ≤ _ := le_self_add
      · have hdiv : q.1.2 ^ 2 / selectionCoefficient q.1 ≤ q.1.2 ^ 2 / ε :=
          div_le_div_of_nonneg_left (sq_nonneg _) hε (not_lt.1 hlt)
        calc ENNReal.ofReal (q.1.2 ^ 2 / selectionCoefficient q.1)
            ≤ ENNReal.ofReal (q.1.2 ^ 2 / ε) := ENNReal.ofReal_le_ofReal hdiv
          _ = ENNReal.ofReal (q.1.2 ^ 2) / ENNReal.ofReal ε := ENNReal.ofReal_div_of_pos hε
          _ ≤ _ := le_add_self
    have hle : weightedSecondMoment m ≤ ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) +
        secondMoment m (fun p => p.2) / ENNReal.ofReal ε := by
      rw [weightedSecondMoment, lintegral_fst_eq hηm measurable_weight_integrand]
      refine (lintegral_mono_ae hpt).trans_eq ?_
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), secondMoment,
        secondMoment, lintegral_fst_eq hηm (g := fun p => ENNReal.ofReal (p.2 ^ 2)) (by fun_prop)]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ (by fun_prop)]
    have hfinite : 2 * (ν : ℝ≥0∞) * (ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) +
        secondMoment m (fun p => p.2) / ENNReal.ofReal ε) < ⊤ :=
      ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h2νtop) (ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU,
          ENNReal.div_lt_top hZ.ne (ENNReal.ofReal_pos.2 hε).ne'⟩)
    have hGVle : geneticVariance f ≤ 2 * (ν : ℝ≥0∞) *
        (ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) +
          secondMoment m (fun p => p.2) / ENNReal.ofReal ε) := by
      rw [hGV]
      exact mul_le_mul_right hle _
    exact ⟨hGVle, hGVle.trans_lt hfinite⟩
  · intro L _ hconv
    have hLsym := limit_symm hsym hconv
    have hLnn := limit_nonneg hpopulation_nonneg hconv
    have hfix := limit_fixed m ν hprob hpopulation_nonneg hevol hconv hLnn
    have hupper : secondMoment L (fun p => p.2) ≤ ν * weightedSecondMoment m := by
      refine secondMoment_limit_le hprob hconv fun τ => ?_
      rw [← evariance_snd (hsym τ), ← hsupvar]
      exact le_iSup (fun τ => evariance (fun p => p.2) (f τ)) τ
    have hlower : (ν : ℝ≥0∞) * weightedSecondMoment m ≤ secondMoment L (fun p => p.2) := by
      rw [← tsum_quadF m hmutation_pos, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      refine iSup_le fun n => ?_
      have := quadF_fixed_lower m hm ν hLsym hfix n 0
      rw [massF_zero, mul_one, quadF_zero] at this
      simpa only [zero_add] using this
    have hevarL : evariance (fun p => p.2) L = ν * weightedSecondMoment m :=
      (evariance_snd hLsym).trans (le_antisymm hupper hlower)
    have hdipL := diploid_eq hLsym
    refine ⟨hLsym, fun _ => integral_snd_eq_zero hLsym, evariance_snd hLsym, hdipL, hevarL, ?_,
      ?_⟩
    · rw [hdipL, hevarL, hGV, mul_assoc]
    · rintro ⟨δ, hδ, hint⟩
      have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun p : ℝ × ℝ => p.2) L) :=
        mem_interior.2 ⟨Set.Ioo (-δ) δ, fun v hv => hint v hv, isOpen_Ioo, by
          constructor <;> linarith⟩
      have hmean := integral_snd_eq_zero hLsym
      have hmix : mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) L 1) 0 2 =
            iteratedDeriv 2 (cgf (fun p : ℝ × ℝ => p.2) L) 0 := by
        simp only [mixedDerivativeAtZero, iteratedDeriv_zero]
        congr 1
        funext v
        simp [cgf, mgf]
      have hvar_int : variance (fun p : ℝ × ℝ => p.2) L = ∫ p, p.2 ^ 2 ∂L := by
        rw [variance_eq_integral measurable_snd.aemeasurable]
        simp [hmean]
      have hderiv : iteratedDeriv 2 (cgf (fun p : ℝ × ℝ => p.2) L) 0 =
          variance (fun p => p.2) L := by
        rw [iteratedDeriv_two_cgf h0, deriv_cgf_zero h0, hvar_int]
        simp [hmean]
      have hW_int : ∫ p, p.2 ^ 2 / selectionCoefficient p ∂m =
          (weightedSecondMoment m).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae, weightedSecondMoment]
        · filter_upwards [hmutation_pos] with p hp
          have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
          exact div_nonneg (sq_nonneg _) (by simp only [selectionCoefficient]; linarith)
        · exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
            p.2 ^ 2 / selectionCoefficient p).aestronglyMeasurable
      refine ⟨hmix.trans hderiv, ?_, ?_⟩
      · rw [hmix, hderiv, variance, hevarL, ENNReal.toReal_mul, ENNReal.coe_toReal, hW_int]
      · rw [hmix, hderiv, ofReal_variance (memLp_of_mem_interior_integrableExpSet h0 2), hevarL,
          hGV, mul_assoc]

end WantedExt.Biology.GeneticVarianceWanted
