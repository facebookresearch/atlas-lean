/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import MathlibExt.Probability.Distributions.CochranIndependence
import MathlibExt.Probability.Distributions.GaussianTail
import MathlibExt.Probability.Moments.CovarianceMatrix
import MathlibExt.StatisticalMechanics.KahaneGaussianInterpolation

/-!
# Persistence of the random replicator polynomial

The logarithmic persistence probability, divided by `π√n`, converges to the negative
persistence exponent of the continuous centered Gaussian process with covariance
`exp (-(s - t)² / 4)`. The proof compares the processes in the coordinate `arctan (√y)`.
A recurrence for squared binomial weights controls the covariance on interior intervals
and gives a coarser bound near the endpoints.

Symmetry doubles the persistence probability for the event of no positive roots.
The same limiting rate holds with the square root of the player count in the denominator.
-/

@[expose] public section

namespace WantedExt.Biology.ReplicatorPolynomialPersistenceWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The replicator polynomial `fₙ(y) = ∑_{i=0}^n (n choose i) aᵢ yⁱ` for a
coefficient vector `a : Fin (n + 1) → ℝ`, where `aᵢ` is the payoff difference
between the two strategies when `i` of the `n` co-players use the first one. -/
noncomputable def replicatorPoly (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) * a i * y ^ (i : ℕ)

/-- Persistence probability of the degree-`n` random replicator polynomial:
the probability that `fₙ(y) > 0` for all `y > 0` when the coefficients are
i.i.d. standard normal (the product measure $N(0,1)^{\otimes(n+1)}$ of $n+1$ independent standard
normals). -/
noncomputable def polyPersistence (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).real
    {a | ∀ y : ℝ, 0 < y → 0 < replicatorPoly n a y}

/-- Probability that the degree-`n` random replicator polynomial has no positive
root, i.e. the `d = n + 1`-player game has no internal equilibrium: the
probability that `fₙ(y) ≠ 0` for all `y > 0` when the coefficients are i.i.d.
standard normal. -/
noncomputable def noInternalEquilibriumProb (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).real
    {a | ∀ y : ℝ, 0 < y → replicatorPoly n a y ≠ 0}

/-- Persistence probability of a real-valued process `Z` on `[0, T]`: the
probability that `Z t > 0` for all `t ∈ [0, T]`. For paths that are continuous
on the compact interval this is the event `inf_{0≤t≤T} Z(t) > 0`. -/
noncomputable def processPersistence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℝ → Ω → ℝ) (T : ℝ) : ℝ :=
  P.real {ω | ∀ t ∈ Set.Icc 0 T, 0 < Z t ω}

private lemma positive_of_no_root {n : ℕ} {a : Fin (n + 1) → ℝ}
    (h : ∀ y : ℝ, 0 < y → replicatorPoly n a y ≠ 0) (h₁ : 0 < replicatorPoly n a 1) :
    ∀ y : ℝ, 0 < y → 0 < replicatorPoly n a y := by
  have hc : Continuous (replicatorPoly n a) := by unfold replicatorPoly; fun_prop
  intro y hy
  by_contra! hle
  obtain ⟨t, ht, he⟩ := isPreconnected_Ioi.intermediate_value
    (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr one_pos) hc.continuousOn ⟨hle, h₁.le⟩
  exact h t ht he

/-- The two possible signs of a root-free polynomial have equal probability. -/
private lemma noInternalEquilibriumProb_eq (n : ℕ) :
    noInternalEquilibriumProb n = 2 * polyPersistence n := by
  let μ := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1
  let E := {a | ∀ y : ℝ, 0 < y → replicatorPoly n a y ≠ 0}
  let A := {a | ∀ y : ℝ, 0 < y → 0 < replicatorPoly n a y}
  let S := {a | 0 < replicatorPoly n a 1}
  have hS : MeasurableSet S := by
    exact measurableSet_lt measurable_const (by unfold replicatorPoly; fun_prop)
  have hneg (a : Fin (n + 1) → ℝ) (y : ℝ) :
      replicatorPoly n (-a) y = -replicatorPoly n a y := by
    simp [replicatorPoly, Finset.sum_neg_distrib]
  have hpos : E ∩ S = A := by
    ext a
    exact ⟨fun h => positive_of_no_root h.1 h.2,
      fun h => ⟨fun y hy => (h y hy).ne', h 1 one_pos⟩⟩
  have hnegSet : E \ S = Neg.neg ⁻¹' A := by
    ext a
    constructor
    · rintro ⟨ha, hs⟩
      apply positive_of_no_root
      · intro y hy
        rw [hneg, neg_ne_zero]
        exact ha y hy
      rw [hneg, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hs) (ha 1 one_pos)
    · intro h
      have hlt (y) (hy : 0 < y) : replicatorPoly n a y < 0 := by
        simpa only [hneg, neg_pos] using h y hy
      exact ⟨fun y hy => (hlt y hy).ne, (hlt 1 one_pos).not_gt⟩
  have hm : MeasurePreserving Neg.neg (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hp : MeasurePreserving Neg.neg μ μ :=
    measurePreserving_pi (fun _ : Fin (n + 1) => gaussianReal 0 1) _ (fun _ => hm)
  have he : μ (Neg.neg ⁻¹' A) = μ A :=
    hp.measure_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding A
  change μ.real E = 2 * μ.real A
  rw [← measureReal_inter_add_sdiff (s := E) hS, hpos, hnegSet, two_mul]
  exact congrArg (μ.real A + ·) (congrArg ENNReal.toReal he)

private lemma polyPersistence_pos (n : ℕ) : 0 < polyPersistence n := by
  let μ := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1
  let A := Set.univ.pi fun _ : Fin (n + 1) => Set.Ioi (0 : ℝ)
  have hA : 0 < μ.real A := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    simp [μ, A, Measure.pi_pi, gaussianReal_Ioi_zero one_ne_zero]
  refine hA.trans_le (measureReal_mono ?_)
  intro a ha y hy
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have hi : 0 < a i := ha i (Set.mem_univ i)
  have hc : 0 < n.choose i := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  positivity

/-- A degree-normalized persistence limit gives the corresponding player-count limit. -/
private lemma player_count_limit {b : ℝ}
    (h : Tendsto (fun n : ℕ => Real.log (polyPersistence n) / (Real.pi * Real.sqrt n))
      atTop (𝓝 (-b))) :
    Tendsto (fun n : ℕ => Real.log (noInternalEquilibriumProb n) /
      (Real.pi * Real.sqrt (n + 1))) atTop (𝓝 (-b)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log 2 / (Real.pi * Real.sqrt n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop Real.pi_pos)
  have hr : Tendsto (fun n : ℕ => Real.sqrt (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)).sqrt
  have hl := (hlog.add h).div hr one_ne_zero
  rw [zero_add, div_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt ((n : ℝ) + 1) = Real.sqrt n * Real.sqrt (1 + 1 / (n : ℝ)) := by
    rw [← Real.sqrt_mul hn'.le, mul_add, mul_one, mul_one_div, div_self hn'.ne']
  simp only [Pi.div_apply, noInternalEquilibriumProb_eq,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (polyPersistence_pos n).ne', hs,
    ← add_div, div_div, mul_assoc]

section Comparison

open WithLp Set

section Smooth

open scoped ContDiff

private abbrev Sample (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ}

private noncomputable def boxTest (f : Fin m → ℝ → ℝ) (x : Sample m) : ℝ :=
  ∏ i, f i (x i)

private noncomputable def partialBox (f : Fin m → ℝ → ℝ) (i : Fin m) :=
  Function.update f i (deriv (f i))

private lemma box_slice (f : Fin m → ℝ → ℝ) (i : Fin m) (x : Sample m) (t : ℝ) :
    boxTest f (toLp 2 (Function.update (ofLp x) i t)) =
      f i t * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
  unfold boxTest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma box_deriv {f : Fin m → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (i : Fin m) (x : Sample m) (t : ℝ) :
    HasDerivAt (fun s => boxTest f (toLp 2 (Function.update (ofLp x) i s)))
      (boxTest (partialBox f i) (toLp 2 (Function.update (ofLp x) i t))) t := by
  simp_rw [box_slice]
  have he : (∏ j ∈ Finset.univ.erase i, partialBox f i j (x j)) =
      ∏ j ∈ Finset.univ.erase i, f j (x j) :=
    Finset.prod_congr rfl fun j hj => by
      simp [partialBox, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, partialBox, Function.update_self]
  exact (hf i t).hasDerivAt.mul_const _

private lemma deriv_bound {g : ℝ → ℝ} {a b : ℝ} (h : Continuous (deriv g))
    (hf : ∀ x ∉ Icc a b, ∃ c, g =ᶠ[𝓝 x] fun _ => c) :
    ∃ C : ℝ, ∀ x, |deriv g x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (h.abs.continuousOn : ContinuousOn (fun x => |deriv g x|) (Icc a b))
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ := hf x hx
  simp [hc.deriv_eq]

private lemma box_growth {f : Fin m → ℝ → ℝ} (hb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : Sample m => |boxTest f x| * Real.exp (-a * ∑ j, x j ^ 2))
      (cocompact _) (𝓝 0) := by
  choose C hC using hb
  have ht : Tendsto (fun x : Sample m => ∑ j, x j ^ 2) (cocompact _) atTop := by
    simpa [Function.comp_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_norm_cocompact_atTop (E := Sample m))
  have he := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop ha))).const_mul (∏ i, C i)
  simp only [Function.comp_def, ← neg_mul, mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun x => by positivity) (fun x => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [boxTest, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hC i _)

-- Smooth products approximate an orthant indicator. For two different coordinates the
-- mixed partial is nonnegative, so Gaussian interpolation orders the expectations.
private lemma compare_box (hm : 1 ≤ m) {S T : Matrix (Fin m) (Fin m) ℝ}
    (hs : S.PosSemidef) (ht : T.PosSemidef) (hd : ∀ i, S i i = T i i)
    (hle : ∀ i j, S i j ≤ T i j) {a b : ℝ} (hab : a < b) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ (∀ x ≤ a, g x = 0) ∧
      (∀ x ≥ b, g x = 1) ∧ Continuous g ∧
      (∫ x, boxTest (fun _ => g) x ∂multivariateGaussian 0 S) ≤
      ∫ x, boxTest (fun _ => g) x ∂multivariateGaussian 0 T := by
  let g (x : ℝ) := Real.smoothTransition ((x - a) / (b - a))
  have h₀ (x) : 0 ≤ g x := Real.smoothTransition.nonneg _
  have h₁ (x) : g x ≤ 1 := Real.smoothTransition.le_one _
  have lo (x) (hx : x ≤ a) : g x = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))
  have hi (x) (hx : b ≤ x) : g x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  refine ⟨g, h₀, h₁, lo, hi, hg.continuous, ?_⟩
  have hmono : Monotone g := Real.smoothTransition.monotone.comp
    (fun x y h => div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_nonneg.mpr hab.le))
  have hc (x) (hx : x ∉ Icc a b) : ∃ c, g =ᶠ[𝓝 x] fun _ => c := by
    by_cases ha : x < a
    · exact ⟨0, (gt_mem_nhds ha).mono fun y hy => lo y hy.le⟩
    have hb : b < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt ha, h⟩
    exact ⟨1, (lt_mem_nhds hb).mono fun y hy => hi y hy.le⟩
  obtain ⟨d, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨d', hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  have G : ∃ C : ℝ, ∀ x, |g x| ≤ C := ⟨1, fun x => by rw [abs_of_nonneg (h₀ x)]; exact h₁ x⟩
  have G' := deriv_bound hg'.continuous hc
  have G'' := deriv_bound (a := a) (b := b) hg''.continuous fun x hx => by
    obtain ⟨c, he⟩ := hc x hx
    exact ⟨0, by simpa using he.deriv⟩
  let f : Fin m → ℝ → ℝ := fun _ => g
  have hf : ContDiff ℝ 2 (boxTest f) := by
    unfold boxTest
    refine contDiff_prod fun i _ => ?_
    exact (hg.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hdf (i j : Fin m) : Differentiable ℝ (partialBox f i j) := by
    by_cases h : j = i
    · simpa [partialBox, h, f] using d'
    simpa [partialBox, h, f] using d
  have gb (i j : Fin m) : ∃ C : ℝ, ∀ x, |partialBox f i j x| ≤ C := by
    by_cases h : j = i
    · simpa [partialBox, h, f] using G'
    simpa [partialBox, h, f] using G
  have gb' (i j k : Fin m) : ∃ C : ℝ, ∀ x, |partialBox (partialBox f j) i k x| ≤ C := by
    by_cases h : k = i
    · by_cases e : i = j
      · simpa [partialBox, h, e, f] using G''
      simpa [partialBox, h, e, f] using G'
    simpa [partialBox, h] using gb j k
  have cmp := (kahane_gaussian_interpolation m hm S T hs ht _ hf
    (fun i => boxTest (partialBox f i)) (box_deriv fun _ => d)
    (fun i j => boxTest (partialBox (partialBox f j) i))
    (fun i j => box_deriv (hdf j) i) (box_growth fun _ => G)
    (fun i => box_growth (gb i)) (fun i j => box_growth (gb' i j))).2.2.2
  refine (cmp {p | p.1 ≠ p.2} ∅ (by simp) ?_ (fun i j _ => hle i j) ?_
    (by simp) (by simp)).2
  · intro i j h
    have e : i = j := by simpa using h
    subst j
    exact hd i
  intro i j x hij
  change i ≠ j at hij
  apply Finset.prod_nonneg
  intro k _
  by_cases h : k = i
  · simpa [partialBox, h, hij, f] using (hmono.deriv_nonneg : 0 ≤ deriv g (x k))
  by_cases e : k = j
  · subst k
    simpa [partialBox, h, f] using (hmono.deriv_nonneg : 0 ≤ deriv g (x j))
  simpa [partialBox, h, e, f] using h₀ (x k)

end Smooth

variable {m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma sample_law {X : Fin m → Ω → ℝ} (h : IsGaussianProcess X P)
    (h₀ : ∀ i, ∫ ω, X i ω ∂P = 0) :
    HasLaw (fun ω => toLp 2 fun i => X i ω)
      (multivariateGaussian 0 (CDIS.covMatrix X P)) P := by
  let I := (Finset.univ : Finset (Fin m))
  let L : (I → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (⟨i, Finset.mem_univ i⟩ : I)
  have hg : HasGaussianLaw (fun ω => toLp 2 fun i => X i ω) P :=
    ((h.hasGaussianLaw I).map_fun L).toLp_pi 2
  have hp (i) := (h.hasGaussianLaw_eval i).memLp_two
  have hi := hg.isGaussian_map
  refine ⟨hg.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    simp only [id_eq, integral_id_multivariateGaussian]
    ext i
    rw [eval_integral_piLp]
    · exact h₀ i
    · exact fun j => (h.hasGaussianLaw_eval j).integrable
  ext x y
  rw [covarianceBilin_apply_pi hp,
    covarianceBilin_multivariateGaussian (CDIS.covMatrix_posSemidef hp)]
  simp only [dotProduct, Matrix.mulVec, CDIS.covMatrix, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def sampleSet (r : ℝ) : Set (Sample m) := {x | ∀ i, r ≤ x i}

private lemma sampleSet_measurable (r : ℝ) : MeasurableSet (sampleSet (m := m) r) := by
  simp only [sampleSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) i).measurable

omit [IsProbabilityMeasure P] in
private lemma transfer {Z : Fin m → Ω → ℝ} {ν : Measure (Sample m)} (r : ℝ)
    (hz : HasLaw (fun ω => toLp 2 fun i => Z i ω) ν P) :
    P.real {ω | ∀ i, r ≤ Z i ω} = ∫ x, (sampleSet r).indicator (fun _ => (1 : ℝ)) x ∂ν := by
  rw [integral_indicator_const (1 : ℝ) (sampleSet_measurable r), smul_eq_mul, mul_one,
    measureReal_def, measureReal_def,
    ← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable (sampleSet_measurable r)]
  rfl

private lemma finite_compare (hm : 1 ≤ m) {X : Fin m → Ω → ℝ} {Y : Fin m → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (mx : ∀ i, ∫ ω, X i ω ∂P = 0) (my : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hd : ∀ i, covariance (X i) (X i) P = covariance (Y i) (Y i) Q)
    (hle : ∀ i j, covariance (X i) (X j) P ≤ covariance (Y i) (Y j) Q)
    {a b : ℝ} (hab : a < b) :
    P.real {ω | ∀ i, b ≤ X i ω} ≤ Q.real {ω | ∀ i, a ≤ Y i ω} := by
  have hx := sample_law hX mx
  have hy := sample_law hY my
  obtain ⟨g, h₀, h₁, lo, hi, hg, hcmp⟩ := compare_box hm
    (CDIS.covMatrix_posSemidef fun i => (hX.hasGaussianLaw_eval i).memLp_two)
    (CDIS.covMatrix_posSemidef fun i => (hY.hasGaussianLaw_eval i).memLp_two) hd hle hab
  let F := boxTest (m := m) fun _ => g
  have hF : Continuous F := continuous_finsetProd _ fun i _ =>
    hg.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hFi (μ : Measure (Sample m)) [IsProbabilityMeasure μ] : Integrable F μ := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F x from Finset.prod_nonneg fun i _ => h₀ _)]
    exact Finset.prod_le_one₀ (fun i _ => h₀ _) (fun i _ => h₁ _)
  rw [transfer b hx, transfer a hy]
  refine le_trans ?_ (hcmp.trans ?_)
  · refine integral_mono ((integrable_const _).indicator (sampleSet_measurable b)) (hFi _)
      fun x => ?_
    by_cases h : x ∈ sampleSet b
    · rw [indicator_of_mem h]
      exact le_of_eq (Finset.prod_eq_one (fun i _ => hi (x i) (h i))).symm
    rw [indicator_of_notMem h]
    exact Finset.prod_nonneg fun i _ => h₀ _
  refine integral_mono (hFi _) ((integrable_const _).indicator (sampleSet_measurable a)) fun x => ?_
  by_cases h : x ∈ sampleSet a
  · rw [indicator_of_mem h]
    exact Finset.prod_le_one₀ (fun i _ => h₀ _) (fun i _ => h₁ _)
  rw [indicator_of_notMem h]
  change ¬∀ i, a ≤ x i at h
  push Not at h
  obtain ⟨i, hi'⟩ := h
  exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (lo (x i) hi'.le))

-- On the first process use a positive margin. On the second, pass to a dense sequence
-- and then use path continuity. This also works when the first process jumps between blocks.
private lemma compare_paths {ι : Type*} [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    [Nonempty ι] {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (mx : ∀ i, ∫ ω, X i ω ∂P = 0) (my : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hd : ∀ i, covariance (X i) (X i) P = covariance (Y i) (Y i) Q)
    (hle : ∀ i j, covariance (X i) (X j) P ≤ covariance (Y i) (Y j) Q)
    (hc : ∀ᵐ ω ∂Q, Continuous fun i => Y i ω)
    {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E → ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ X i ω) :
    P.real E ≤ Q.real {ω | ∀ i, 0 < Y i ω} := by
  obtain ⟨d, hdense⟩ := TopologicalSpace.exists_dense_seq ι
  let A (n : ℕ) := {ω | ∀ i, 1 / ((n : ℝ) + 1) ≤ X i ω}
  have hA : Monotone A := by
    intro k l h ω hk i
    exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) 1)).trans (hk i)
  have hsub : E ≤ᵐ[P] ⋃ n, A n := by
    filter_upwards [hE] with ω hω h
    obtain ⟨r, hr, hXr⟩ := hω h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact mem_iUnion.mpr ⟨n, fun i => hn.le.trans (hXr i)⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine (measure_mono_ae hsub).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop hA) ?_)
  intro n
  obtain ⟨a, ha, ha'⟩ := exists_between (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let B (j : ℕ) := {ω | a ≤ Y (d j) ω}
  have hB := tendsto_measure_iInter_le (μ := Q) (s := B)
    (fun j => nullMeasurableSet_le aemeasurable_const (hY.aemeasurable _))
    ⟨0, measure_ne_top _ _⟩
  refine le_trans (ge_of_tendsto' hB ?_) (measure_mono_ae ?_)
  · intro k
    let u (i : Fin (k + 1)) := d i
    have h := finite_compare (Nat.succ_pos k) (hX.comp_right u) (hY.comp_right u)
      (fun i => mx _) (fun i => my _) (fun i => hd _) (fun i j => hle _ _) ha'
    have hm := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h
    refine (measure_mono ?_).trans (hm.trans (measure_mono ?_))
    · exact fun ω hω i => hω (u i)
    · intro ω hω
      exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hω ⟨i, Nat.lt_succ_of_le hi⟩
  · filter_upwards [hc] with ω hω h i
    exact ha.trans_le (hdense.induction_on (p := fun j => a ≤ Y j ω) i
      (isClosed_le continuous_const hω) (fun j => mem_iInter.mp h j))

private noncomputable abbrev coeffLaw (n : ℕ) :=
  Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1

private noncomputable def kernel (n : ℕ) (x y : ℝ) :=
  ∑ i : Fin (n + 1), (n.choose i : ℝ) ^ 2 * (x * y) ^ (i : ℕ)

private lemma kernel_pos {x y : ℝ} (n : ℕ) (hx : 0 < x) (hy : 0 < y) :
    0 < kernel n x y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have hi := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  positivity

private noncomputable def corr (n : ℕ) (x y : ℝ) :=
  kernel n x y / (Real.sqrt (kernel n x x) * Real.sqrt (kernel n y y))

private noncomputable def normalized (n : ℕ) (x : ℝ) (a : Fin (n + 1) → ℝ) :=
  replicatorPoly n a x / Real.sqrt (kernel n x x)

private lemma normalized_gaussian (n : ℕ) : IsGaussianProcess (normalized n) (coeffLaw n) := by
  have h : HasLaw (toLp 2 : (Fin (n + 1) → ℝ) → Sample (n + 1))
      (stdGaussian (Sample (n + 1))) (coeffLaw n) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  constructor
  intro I
  let L : Sample (n + 1) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun x =>
    ∑ i : Fin (n + 1), ((n.choose i : ℝ) * (x : ℝ) ^ (i : ℕ) /
      Real.sqrt (kernel n x x)) • EuclideanSpace.proj i
  have he : (fun a => I.restrict (fun x => normalized n x a)) =
      fun a => L (toLp 2 a) := by
    funext a x
    simp only [Finset.restrict, normalized, replicatorPoly, Finset.sum_div, L,
      ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by change _ = _ * a i; ring
  rw [he]
  exact h.hasGaussianLaw.map_fun L

private lemma normalized_mean (n : ℕ) (x : ℝ) :
    ∫ a, normalized n x a ∂coeffLaw n = 0 := by
  have h (i : Fin (n + 1)) := (measurePreserving_eval
    (fun _ : Fin (n + 1) => gaussianReal 0 1) i).hasLaw
  unfold normalized replicatorPoly
  rw [integral_div, integral_finsetSum]
  · simp_rw [integral_mul_const, integral_const_mul]
    simp [(h _).integral_eq, integral_id_gaussianReal]
  · exact fun i _ => ((h i).hasGaussianLaw.integrable.const_mul _).mul_const _

private lemma normalized_cov (n : ℕ) (x y : ℝ) :
    covariance (normalized n x) (normalized n y) (coeffLaw n) = corr n x y := by
  let A := Matrix.of fun z : ℝ => fun i : Fin (n + 1) => (n.choose i : ℝ) * z ^ (i : ℕ)
  have he (s : ℝ) : (fun a => replicatorPoly n a s) = fun a => (A.mulVec a) s := by
    funext a
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  unfold normalized corr
  rw [covariance_fun_div_left, covariance_fun_div_right, div_div, he, he,
    covariance_mulVec_pi_gaussianReal, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, mul_pow]
    ring
  exact mul_comm _ _

private lemma normalized_var (n : ℕ) {x : ℝ} (hx : 0 < x) :
    covariance (normalized n x) (normalized n x) (coeffLaw n) = 1 := by
  have h := kernel_pos n hx hx
  rw [normalized_cov, corr, Real.mul_self_sqrt h.le, div_self h.ne']

private lemma continuous_normalized (n : ℕ) (a : Fin (n + 1) → ℝ) :
    ContinuousOn (fun x => normalized n x a) (Ioi 0) := by
  unfold normalized
  exact ContinuousOn.div (by unfold replicatorPoly; fun_prop)
    (by unfold kernel; fun_prop) fun x hx => (Real.sqrt_pos.2 (kernel_pos n hx hx)).ne'

variable {Z : ℝ → Ω → ℝ}

private lemma persistence_upper (hG : IsGaussianProcess Z P)
    (hm : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hv : ∀ s t, covariance (Z s) (Z t) P = Real.exp (-((s - t) ^ 2 / 4)))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (y : Icc 0 T → ℝ) (hy : Continuous y) (hp : ∀ t, 0 < y t)
    (h : ∀ s t, corr n (y s) (y t) ≤ Real.exp (-(((s : ℝ) - t) ^ 2 / 4))) :
    polyPersistence n ≤ processPersistence P Z T := by
  have instLocalAuto1 : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  let E := {a | ∀ x : ℝ, 0 < x → 0 < replicatorPoly n a x}
  have hE : ∀ᵐ a ∂coeffLaw n, a ∈ E → ∃ r : ℝ, 0 < r ∧ ∀ t, r ≤ normalized n (y t) a := by
    refine ae_of_all _ fun a ha => ?_
    have hcont : Continuous fun t => normalized n (y t) a :=
      (continuous_normalized n a).comp_continuous hy hp
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
    exact ⟨_, div_pos (ha _ (hp t)) (Real.sqrt_pos.mpr (kernel_pos n (hp t) (hp t))),
      fun s => ht (mem_univ s)⟩
  refine le_trans (compare_paths ((normalized_gaussian n).comp_right y)
    (hG.comp_right Subtype.val) (fun _ => normalized_mean _ _) (fun _ => hm _)
    ?_ ?_ (hc.mono fun ω hω => hω.comp continuous_subtype_val) hE) ?_
  · intro i
    simp [normalized_var n (hp i), hv]
  · intro i j
    simpa only [Function.comp_apply, normalized_cov, hv] using h i j
  · exact measureReal_mono fun ω hω t ht => hω ⟨t, ht⟩

private lemma copies_gaussian {ι : Type*} (hG : IsGaussianProcess Z P)
    (d : ι → Fin m) (u : ι → ℝ) :
    IsGaussianProcess (fun t (w : Fin m → Ω) => Z (u t) (w (d t)))
      (Measure.pi fun _ => P) := by
  constructor
  intro I
  let F (ω : Ω) := I.restrict (fun i => Z (u i) ω)
  have hf : HasGaussianLaw F P := (hG.comp_right u).hasGaussianLaw I
  have h (i : Fin m) : HasLaw (fun w : Fin m → Ω => F (w i)) (P.map F)
      (Measure.pi fun _ => P) :=
    (show HasLaw F (P.map F) P from ⟨hf.aemeasurable, rfl⟩).comp
      (measurePreserving_eval (fun _ : Fin m => P) i).hasLaw
  have hi : iIndepFun (fun i (w : Fin m → Ω) => F (w i)) (Measure.pi fun _ => P) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (h i).aemeasurable]
    simp_rw [(h _).map_eq]
    exact Measure.pi_map_pi (fun _ => hf.aemeasurable)
  have hGauss := hf.isGaussian_map
  have hg := iIndepFun.hasGaussianLaw (fun i => (h i).hasGaussianLaw) hi
  let L : (Fin m → I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (d i) : (Fin m → I → ℝ) →L[ℝ] (I → ℝ))
  exact hg.map_fun L

private lemma copies_cov (hG : IsGaussianProcess Z P) (i j : Fin m) (s t : ℝ) :
    covariance (fun w : Fin m → Ω => Z s (w i)) (fun w => Z t (w j))
      (Measure.pi fun _ => P) = if i = j then covariance (Z s) (Z t) P else 0 := by
  have h (i : Fin m) := measurePreserving_eval (fun _ : Fin m => P) i
  have ha (i : Fin m) (x) :
      AEStronglyMeasurable (Z x) ((Measure.pi fun _ : Fin m => P).map (fun w => w i)) := by
    rw [(h i).map_eq]
    exact (hG.aemeasurable x).aestronglyMeasurable
  split_ifs with hij
  · subst j
    have e := covariance_map_fun (ha i s) (ha i t) (h i).measurable.aemeasurable
    rw [(h i).map_eq] at e
    exact e.symm
  have hi : iIndepFun (fun i (w : Fin m → Ω) => w i) (Measure.pi fun _ => P) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  exact ((hi.indepFun hij).comp₀ (h i).measurable.aemeasurable (h j).measurable.aemeasurable
    (ha i s).aemeasurable (ha j t).aemeasurable).covariance_eq_zero
    ((hG.hasGaussianLaw_eval s).memLp_two.comp_measurePreserving (h i))
    ((hG.hasGaussianLaw_eval t).memLp_two.comp_measurePreserving (h j))

section Curvature

open Real

-- Tilting the squared binomial coefficients gives a probability distribution.
private noncomputable def weight (n : ℕ) (s : ℝ) (i : Fin (n + 1)) :=
  (n.choose i : ℝ) ^ 2 * (exp s * exp s) ^ (i : ℕ) / kernel n (exp s) (exp s)

private lemma weight_pos (n : ℕ) (s : ℝ) (i : Fin (n + 1)) : 0 < weight n s i := by
  have hi := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  exact div_pos (by positivity) (kernel_pos n (exp_pos s) (exp_pos s))

private lemma weight_sum (n : ℕ) (s : ℝ) : ∑ i, weight n s i = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (kernel_pos n (exp_pos s) (exp_pos s)).ne'

private noncomputable def mom (n : ℕ) (s a : ℝ) (k : ℕ) :=
  ∑ i, weight n s i * ((i.val : ℝ) - a) ^ k

private noncomputable def spread (n : ℕ) (s : ℝ) :=
  mom n s 0 2 - mom n s 0 1 ^ 2

private lemma spread_center (n : ℕ) (s a : ℝ) :
    spread n s = mom n s a 2 - mom n s a 1 ^ 2 := by
  have h₁ : mom n s a 1 = mom n s 0 1 - a := by
    simp only [mom, pow_one, sub_zero, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, weight_sum, one_mul]
  have h₂ : mom n s a 2 = mom n s 0 2 - 2 * a * mom n s 0 1 + a ^ 2 := by
    conv => rhs; arg 2; rw [← one_mul (a ^ 2), ← weight_sum n s]
    simp only [mom, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h₁, h₂, spread]
  ring

-- Apply the recurrence for consecutive binomial coefficients before estimating moments.
private lemma shift_weight {p : ℝ} (n : ℕ) (s : ℝ) (he : (1 - p) * exp s = p)
    (g : ℝ → ℝ) :
    ∑ i, weight n s i * ((1 - p) * (i.val : ℝ)) ^ 2 * g (i.val : ℝ) =
    ∑ i, weight n s i * (p * (n - (i.val : ℝ))) ^ 2 * g (i.val + 1) := by
  rw [Fin.sum_univ_succ]
  conv => rhs; rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_add, Fin.val_last, sub_self, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    Fin.val_castSucc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i.val)
  push_cast [Nat.cast_sub i.isLt.le] at h
  simp only [weight, Fin.val_succ, Fin.val_castSucc, pow_succ (exp s * exp s)]
  have e := congrArg (fun z : ℝ => z ^ 2) h
  conv => rhs; rw [← he]
  linear_combination
    (1 - p) ^ 2 * (exp s * exp s) ^ i.val * exp s ^ 2 * g (i.val + 1) /
      kernel n (exp s) (exp s) * e

-- With D = i - np and v = np(1-p), the constant test gives
-- 2v E[D] + (1-2p) E[D²] = 0. The linear test then controls E[D²] even at the ends.
private lemma basic_bounds {n : ℕ} {s p v : ℝ} (hn : 2 ≤ (n : ℝ))
    (hp : 0 < p) (hq : 0 < 1 - p) (he : (1 - p) * exp s = p)
    (hv : v = n * p * (1 - p)) :
    mom n s (n * p) 2 ≤ 2 * v ∧ |mom n s (n * p) 1| ≤ 1 := by
  have hvp : 0 < v := by
    rw [hv]
    have : 0 < (n : ℝ) := by linarith
    positivity
  have h₀ : 2 * v * mom n s (n * p) 1 + (1 - 2 * p) * mom n s (n * p) 2 = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr (shift_weight n s he (fun _ => 1)))
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hv]; ring
  have h₁ : v * mom n s (n * p) 2 ≤ v ^ 2 + p * (1 - p) * mom n s (n * p) 2 := by
    have e := sub_eq_zero.mpr (shift_weight n s he (fun x => x - n * p))
    conv => rhs; lhs; rw [← mul_one (v ^ 2), ← weight_sum n s]
    conv => rhs; rw [← add_zero (_ + _), ← e, ← sub_zero (_ + _), ← mul_zero p, ← h₀]
    simp only [mom, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hd := add_nonneg (mul_nonneg (sq_nonneg (1 - p)) (Nat.cast_nonneg (α := ℝ) i.val))
      (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hle))
    rw [hv]
    linear_combination mul_nonneg (weight_pos n s i).le
      (mul_nonneg (sq_nonneg ((i.val : ℝ) - n * p)) hd)
  have h₂ : 0 ≤ mom n s (n * p) 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos _ _ _).le (sq_nonneg _)
  have h₃ : mom n s (n * p) 2 ≤ 2 * v := by
    have hqv : 2 * p * (1 - p) ≤ v := by rw [hv]; gcongr
    apply le_of_mul_le_mul_left _ hvp
    nlinarith [mul_le_mul_of_nonneg_right hqv h₂]
  refine ⟨h₃, abs_le.mpr ⟨?_, ?_⟩⟩ <;> apply le_of_mul_le_mul_left _ hvp <;>
    nlinarith [mul_nonneg hp.le h₂, mul_nonneg hq.le h₂]

private lemma rational_error {a b v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : 2 ≤ v) (hr : |r| ≤ 1) (hw : v ≤ a + b) (he : a + b = 2 * v + r * (a - b)) :
    |2 * ((b ^ 2 * ((a - b + 1) / (a + b + r)) - a ^ 2 * ((a - b) / (a + b))) +
      (a - b) ^ 2) - v| ≤ 6 * |a - b| + 2 := by
  have h : 0 < a + b := by linarith
  have ht : 0 < a + b + r := by linarith [(abs_le.mp hr).1]
  have e : 2 * ((b ^ 2 * ((a - b + 1) / (a + b + r)) - a ^ 2 * ((a - b) / (a + b))) +
      (a - b) ^ 2) - v =
      v / (a + b + r) * (-(a - b) * ((a + 3 * b) / (a + b)) - r) := by
    field_simp
    linear_combination 2 * b ^ 2 * he
  rw [e, abs_mul, abs_of_pos (div_pos (by linarith : 0 < v) ht)]
  have h₁ : v / (a + b + r) ≤ 2 := (div_le_iff₀ ht).mpr (by linarith [(abs_le.mp hr).1])
  have h₂ : |(a + 3 * b) / (a + b)| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ h).mpr (by linarith)
  refine (mul_le_mul h₁ (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul, abs_neg]
  linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg (a - b))]

-- Write A = (1-p)i and B = p(n-i). Testing with (A-B)/(A+B) turns the factor
-- A²-B² into (i-np)². The shift by one contributes v/2 up to an error linear in |i-np|.
private lemma spread_bound {n : ℕ} {s p v δ : ℝ} (hn : 2 ≤ (n : ℝ))
    (hp : 0 < p) (hq : 0 < 1 - p) (he : (1 - p) * exp s = p)
    (hv : v = n * p * (1 - p)) (hv₂ : 2 ≤ v) (hd : 0 < δ) :
    |2 * spread n s - v| ≤ 2 * δ * v + 9 / δ + 4 := by
  obtain ⟨h₂, h₁⟩ := basic_bounds hn hp hq he hv
  let g (x : ℝ) := (x - n * p) / ((1 - p) * x + p * (n - x))
  have e := sub_eq_zero.mpr (shift_weight n s he g).symm
  have h : |2 * mom n s (n * p) 2 - v| ≤ δ * mom n s (n * p) 2 + (9 / δ + 2) := by
    conv => lhs; arg 1; lhs; rhs; rw [← zero_add (mom _ _ _ _), ← e]
    conv => lhs; arg 1; rhs; rw [← one_mul v, ← weight_sum n s]
    conv => rhs; rhs; rw [← one_mul (9 / δ + 2), ← weight_sum n s]
    simp only [mom, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    let x : ℝ := i.val
    let a := (1 - p) * x
    let b := p * (n - x)
    have hx : x ≤ n := by unfold x; exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hx₀ : 0 ≤ x := Nat.cast_nonneg _
    have ha : 0 ≤ a := mul_nonneg hq.le hx₀
    have hb : 0 ≤ b := mul_nonneg hp.le (sub_nonneg.mpr hx)
    have hw : v ≤ a + b := by
      dsimp [a, b]
      rw [hv]
      nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hx),
        mul_nonneg (sq_nonneg (1 - p)) hx₀]
    have hw' : a + b = 2 * v + (1 - 2 * p) * (a - b) := by dsimp [a, b]; rw [hv]; ring
    have hr : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₀ := rational_error ha hb hv₂ hr hw hw'
    have hδ : 6 * |a - b| + 2 ≤ δ * (a - b) ^ 2 + (9 / δ + 2) := by
      apply le_of_mul_le_mul_left _ hd
      rw [mul_add δ _ (9 / δ + 2), mul_add δ (9 / δ), mul_div_cancel₀ _ hd.ne']
      nlinarith [sq_nonneg (δ * |a - b| - 3), show (δ * |a - b|) ^ 2 =
        δ ^ 2 * (a - b) ^ 2 by rw [mul_pow, sq_abs]]
    have eg : g (x + 1) = (a - b + 1) / (a + b + (1 - 2 * p)) := by
      dsimp [g, a, b]; congr 1 <;> ring
    have eg' : g x = (a - b) / (a + b) := by dsimp [g, a, b]; congr 1; ring
    have ed : x - n * p = a - b := by dsimp [a, b]; ring
    change |2 * (weight n s i * b ^ 2 * g (x + 1) - weight n s i * a ^ 2 * g x +
      weight n s i * (x - n * p) ^ 2) - weight n s i * v| ≤
      δ * (weight n s i * (x - n * p) ^ 2) + weight n s i * _
    rw [eg, eg', ed]
    have hh := mul_le_mul_of_nonneg_left (h₀.trans hδ) (weight_pos n s i).le
    rw [← abs_of_pos (weight_pos n s i)] at hh
    rw [← abs_mul, abs_of_pos (weight_pos n s i)] at hh
    convert hh using 1
    · congr 1; ring
    · ring
  rw [spread_center n s (n * p)]
  have hm := sq_le_sq.mpr (show |mom n s (n * p) 1| ≤ |(1 : ℝ)| by simpa)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₂ hd.le, sq_nonneg (mom n s (n * p) 1)]

private noncomputable def raw (n k : ℕ) (s : ℝ) :=
  ∑ i : Fin (n + 1), (n.choose i : ℝ) ^ 2 * (i.val : ℝ) ^ k * exp (2 * i.val * s)

private lemma raw_eq (n k : ℕ) (s : ℝ) :
    raw n k s = ∑ i : Fin (n + 1),
      (n.choose i : ℝ) ^ 2 * (exp s * exp s) ^ (i : ℕ) * (i.val : ℝ) ^ k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← exp_add, ← exp_nat_mul, show 2 * (i.val : ℝ) * s = i.val * (s + s) by ring]
  ring

private lemma raw_zero (n : ℕ) (s : ℝ) : raw n 0 s = kernel n (exp s) (exp s) := by
  simp [raw_eq, kernel]

private lemma mom_eq (n k : ℕ) (s : ℝ) : mom n s 0 k = raw n k s / raw n 0 s := by
  rw [raw_zero]
  simp only [mom, sub_zero, raw_eq, Finset.sum_div, weight, div_mul_eq_mul_div]

private lemma raw_deriv (n k : ℕ) (s : ℝ) :
    HasDerivAt (raw n k) (2 * raw n (k + 1) s) s := by
  unfold raw
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (((hasDerivAt_id' s).const_mul (2 * (i.val : ℝ))).exp.const_mul
    ((n.choose i : ℝ) ^ 2 * (i.val : ℝ) ^ k)) using 1
  ring

private noncomputable def logK (n : ℕ) (s : ℝ) := log (raw n 0 s)

private noncomputable def slope (n : ℕ) (s : ℝ) := 2 * (raw n 1 s / raw n 0 s)

private lemma logK_deriv (n : ℕ) (s : ℝ) : HasDerivAt (logK n) (slope n s) s := by
  have hp : 0 < raw n 0 s := raw_zero n s ▸ kernel_pos n (exp_pos s) (exp_pos s)
  unfold logK slope
  rw [← mul_div_assoc]
  exact (raw_deriv n 0 s).log hp.ne'

private lemma slope_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (slope n) (4 * spread n s) s := by
  have hp : 0 < raw n 0 s := by rw [raw_zero]; exact kernel_pos _ (exp_pos s) (exp_pos s)
  unfold slope
  convert ((raw_deriv n 1 s).div (raw_deriv n 0 s) hp.ne').const_mul 2 using 1
  simp only [spread, mom_eq, Nat.reduceAdd]
  field_simp
  ring

private noncomputable def frac (s : ℝ) := exp s / (1 + exp s)

private lemma frac_deriv (s : ℝ) : HasDerivAt frac (frac s * (1 - frac s)) s := by
  unfold frac
  convert (hasDerivAt_exp s).div ((hasDerivAt_exp s).const_add 1) (by positivity) using 1
  field_simp

private lemma frac_props (s : ℝ) :
    0 < frac s ∧ 0 < 1 - frac s ∧ (1 - frac s) * exp s = frac s := by
  unfold frac
  have e : 1 - exp s / (1 + exp s) = 1 / (1 + exp s) := by field_simp; ring
  rw [e]
  exact ⟨by positivity, by positivity, by ring⟩

private noncomputable def ang (s : ℝ) := arctan (exp (s / 2))

private lemma ang_mem (s : ℝ) : ang s ∈ Ioo 0 (π / 2) :=
  ⟨arctan_pos.mpr (exp_pos _), arctan_lt_pi_div_two _⟩

private lemma exp_half (s : ℝ) : exp (s / 2) ^ 2 = exp s := by
  rw [sq, ← exp_add, add_halves]

private lemma log_cos_ang (s t : ℝ) :
    log (cos (ang s - ang t)) =
      log (1 + exp ((s + t) / 2)) - (log (1 + exp s) + log (1 + exp t)) / 2 := by
  have e : cos (ang s - ang t) =
      (1 + exp ((s + t) / 2)) / (√(1 + exp s) * √(1 + exp t)) := by
    simp only [ang, cos_sub, sin_arctan, cos_arctan, exp_half, add_div, exp_add]
    ring
  rw [e, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt (by positivity), log_sqrt (by positivity)]
  ring

private lemma log_corr (n : ℕ) (s t : ℝ) :
    log (corr n (exp s) (exp t)) =
      logK n ((s + t) / 2) - (logK n s + logK n t) / 2 := by
  have e : kernel n (exp ((s + t) / 2)) (exp ((s + t) / 2)) =
      kernel n (exp s) (exp t) := by
    simp only [kernel, ← exp_add, add_halves]
  have h := kernel_pos n (exp_pos s) (exp_pos s)
  have h' := kernel_pos n (exp_pos t) (exp_pos t)
  simp only [logK, raw_zero, e, corr]
  rw [log_div (kernel_pos n (exp_pos s) (exp_pos t)).ne' (by positivity),
    log_mul (by positivity) (by positivity), log_sqrt h.le, log_sqrt h'.le]
  ring

-- Compare the two midpoint gaps by comparing their curvatures in log coordinates.
private lemma gap {n : ℕ} {s t c d : ℝ}
    (h : ∀ x ∈ uIcc s t, c * (n * frac x * (1 - frac x)) ≤ d * (2 * spread n x)) :
    d * log (corr n (exp s) (exp t)) ≤ 2 * c * n * log (cos (ang s - ang t)) := by
  let F (x : ℝ) := d * logK n x - 2 * c * n * log (1 + exp x)
  let G (x : ℝ) := d * slope n x - 2 * c * n * frac x
  have hF (x : ℝ) : HasDerivAt F (G x) x :=
    ((logK_deriv n x).const_mul d).sub
      ((((hasDerivAt_exp x).const_add 1).log (by positivity)).const_mul _)
  have hG (x : ℝ) : HasDerivAt G
      (d * (4 * spread n x) - 2 * c * n * (frac x * (1 - frac x))) x :=
    ((slope_deriv n x).const_mul d).sub ((frac_deriv x).const_mul _)
  have e : deriv F = G := funext fun x => (hF x).deriv
  have hc : ConvexOn ℝ (uIcc s t) F := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt)
    · rw [e]
      exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
    intro x hx
    change 0 ≤ deriv (deriv F) x
    rw [e, (hG x).deriv]
    linarith [h x hx]
  have m := hc.2 left_mem_uIcc right_mem_uIcc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * s + 1 / 2 * t = (s + t) / 2 by ring, F] at m
  rw [log_corr, log_cos_ang]
  linarith

private lemma log_cos_upper {x : ℝ} (hx : |x| < π / 2) :
    log (cos x) ≤ -(x ^ 2 / 2) := by
  let f (t : ℝ) := -log (cos t) - t ^ 2 / 2
  have hd (t) (ht : t ∈ Icc 0 |x|) : HasDerivAt f (tan t - t) t := by
    have h := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith [ht.1, pi_pos], ht.2.trans_lt hx⟩)
    convert (((hasDerivAt_cos t).log h.ne').neg.sub
      (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    rw [tan_eq_sin_div_cos]
    norm_num
    ring
  have hm : MonotoneOn f (Icc 0 |x|) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact sub_nonneg.mpr (lt_tan ht.1 (ht.2.trans hx)).le
  have h := hm (left_mem_Icc.mpr (abs_nonneg x)) (right_mem_Icc.mpr (abs_nonneg x))
    (abs_nonneg x)
  simp [f, sq_abs] at h
  linarith

private lemma log_cos_lower {w x : ℝ} (hw : 0 < w) (hw' : w < 1) (hx : |x| ≤ w) :
    -((1 + w) * (x ^ 2 / 2)) ≤ log (cos x) := by
  have h₂ : x ^ 2 ≤ w := by nlinarith [sq_abs x, abs_nonneg x]
  have hc := one_sub_sq_div_two_le_cos (x := x)
  have hp : 0 < cos x := by linarith
  have h : 1 ≤ (1 + w) * cos x := by nlinarith
  have h' := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h'
  have he : (cos x)⁻¹ - 1 ≤ (1 + w) * (x ^ 2 / 2) := by
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  linarith

private noncomputable def coord (a : ℝ) := 2 * log (tan a)

private lemma ang_coord {a : ℝ} (ha : a ∈ Ioo 0 (π / 2)) : ang (coord a) = a := by
  unfold ang coord
  rw [mul_div_cancel_left₀ _ two_ne_zero, exp_log (tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2),
    arctan_tan (by linarith [pi_pos, ha.1]) ha.2]

private lemma ang_strict : StrictMono ang := by
  intro x y h
  exact arctan_strictMono (exp_lt_exp.mpr (by linarith : x / 2 < y / 2))

private def middle (w s : ℝ) := ang s ∈ Icc (w / 4) (π / 2 - w / 4)

private lemma middle_between {w s t : ℝ} (hs : middle w s) (ht : middle w t)
    {x : ℝ} (hx : x ∈ uIcc s t) : middle w x := by
  rcases mem_uIcc.mp hx with h | h
  · exact ⟨hs.1.trans (ang_strict.monotone h.1), (ang_strict.monotone h.2).trans ht.2⟩
  · exact ⟨ht.1.trans (ang_strict.monotone h.1), (ang_strict.monotone h.2).trans hs.2⟩

private noncomputable def scale (n : ℕ) (s : ℝ) := n * frac s * (1 - frac s)

private def accurate (w : ℝ) (n : ℕ) :=
  ∀ s, middle w s → |2 * spread n s - scale n s| ≤ w * scale n s

private lemma eventually_accurate {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    ∀ᶠ n : ℕ in atTop, accurate w n := by
  let a := w / 4
  let b := π / 2 - w / 4
  have ha : a ∈ Ioo 0 (π / 2) := by
    dsimp [a]; constructor <;> linarith [pi_gt_three]
  have hb : b ∈ Ioo 0 (π / 2) := by
    dsimp [b]; constructor <;> linarith [pi_gt_three]
  have hab : coord a ≤ coord b := by
    apply ang_strict.le_iff_le.mp
    rw [ang_coord ha, ang_coord hb]
    dsimp [a, b]; linarith [pi_gt_three]
  have hf : Continuous frac := continuous_iff_continuousAt.mpr fun s =>
    (frac_deriv s).continuousAt
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (hf.mul (continuous_const.sub hf) : Continuous (fun s => frac s * (1 - frac s))).continuousOn
  have hx₀ := mul_pos (frac_props x).1 (frac_props x).2.1
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hx₀
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop ((9 / (w / 4) + 4) * 2 / w)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 2)]
    with n hn hm hn₂ s hs
  have hi : s ∈ Icc (coord a) (coord b) := by
    rw [mem_Icc, ← ang_strict.le_iff_le, ← ang_strict.le_iff_le (a := s),
      ang_coord ha, ang_coord hb]
    exact hs
  have hv : (n : ℝ) * (frac x * (1 - frac x)) ≤ scale n s := by
    rw [scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx hi) (Nat.cast_nonneg _)
  obtain ⟨hp, hq, he⟩ := frac_props s
  refine (spread_bound hn₂ hp hq he (show scale n s = _ from rfl)
    (le_trans hn hv) (show 0 < w / 4 by positivity)).trans ?_
  linarith [(div_le_iff₀ hw).mp (le_trans hm hv)]

private lemma corr_pos (n : ℕ) (s t : ℝ) : 0 < corr n (exp s) (exp t) :=
  div_pos (kernel_pos _ (exp_pos _) (exp_pos _)) (mul_pos
    (sqrt_pos.mpr (kernel_pos _ (exp_pos _) (exp_pos _)))
    (sqrt_pos.mpr (kernel_pos _ (exp_pos _) (exp_pos _))))

private lemma corr_upper {n : ℕ} {w s t : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hn : accurate w n) (hs : middle w s) (ht : middle w t) :
    corr n (exp s) (exp t) ≤ exp (-((2 * (1 - w) * √n * (ang s - ang t)) ^ 2 / 4)) := by
  have h := gap (n := n) (s := s) (t := t) (c := (1 - w) ^ 2) (d := 1) fun x hx => by
    have hm := (abs_le.mp (hn x (middle_between hs ht hx))).1
    rw [← scale, one_mul]
    have h₀ : 0 ≤ scale n x := mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (frac_props x).1.le) (frac_props x).2.1.le
    nlinarith [mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hw'.le)) h₀]
  rw [one_mul] at h
  have hcos := log_cos_upper (x := ang s - ang t)
    (abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩)
  rw [← log_le_log_iff (corr_pos n s t) (exp_pos _), log_exp]
  refine h.trans ((mul_le_mul_of_nonneg_left hcos (by positivity)).trans ?_)
  rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_eq (by ring)

private lemma corr_lower {n : ℕ} {w s t c : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hc : 0 ≤ c) (hd : |ang s - ang t| ≤ w)
    (h : ∀ x ∈ uIcc s t, 2 * spread n x ≤ c * scale n x) :
    exp (-(c * (1 + w) * n * (ang s - ang t) ^ 2)) ≤ corr n (exp s) (exp t) := by
  have hg := gap (n := n) (s := s) (t := t) (c := -c) (d := -1) fun x hx => by
    rw [← scale]; linarith [h x hx]
  rw [← log_le_log_iff (exp_pos _) (corr_pos n s t), log_exp]
  linarith [mul_le_mul_of_nonneg_left (log_cos_lower hw hw' hd)
    (show 0 ≤ c * n by positivity)]

end Curvature

private lemma persistence_lower (hG : IsGaussianProcess Z P)
    (hm : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hv : ∀ s t, covariance (Z s) (Z t) P = Real.exp (-((s - t) ^ 2 / 4)))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (d : ℝ → Fin m) (u : ℝ → ℝ) (hu : ∀ s, u s ∈ Icc 0 T)
    (h : ∀ s t, d s = d t →
      Real.exp (-((u s - u t) ^ 2 / 4)) ≤ corr n (Real.exp s) (Real.exp t)) :
    processPersistence P Z T ^ m ≤ polyPersistence n := by
  let μ := Measure.pi fun _ : Fin m => P
  let E := {ω | ∀ t ∈ Icc 0 T, 0 < Z t ω}
  let A := univ.pi fun _ : Fin m => E
  have hA : processPersistence P Z T ^ m = μ.real A := by
    simp [μ, A, measureReal_def, Measure.pi_pi, processPersistence, E]
  have he (i : Fin m) := measurePreserving_eval (fun _ : Fin m => P) i
  have hm' (s : ℝ) : ∫ w : Fin m → Ω, Z (u s) (w (d s)) ∂μ = 0 := by
    rw [← hm (u s)]
    have hx : AEStronglyMeasurable (Z (u s)) (μ.map (Function.eval (d s))) := by
      rw [(he (d s)).map_eq]; exact (hG.aemeasurable _).aestronglyMeasurable
    have h := integral_map (he (d s)).measurable.aemeasurable hx
    rw [(he (d s)).map_eq] at h
    exact h.symm
  have hE : ∀ᵐ w ∂μ, w ∈ A → ∃ r : ℝ, 0 < r ∧ ∀ s, r ≤ Z (u s) (w (d s)) := by
    have ha : ∀ᵐ w ∂μ, ∀ i, Continuous fun t => Z t (w i) :=
      ae_all_iff.mpr fun i => (he i).quasiMeasurePreserving.ae hc
    filter_upwards [ha] with w hw hwA
    have hl (i : Fin m) : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 T, r ≤ Z t (w i) := by
      obtain ⟨t, ht, hmin⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) (hw i).continuousOn
      exact ⟨_, hwA i (mem_univ i) t ht, fun _ h => hmin h⟩
    choose r hr hr' using hl
    have instLocalAuto2 : Nonempty (Fin m) := ⟨d 0⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨_, hr i, fun s => (hi (d s) (Finset.mem_univ _)).trans (hr' _ _ (hu s))⟩
  rw [hA]
  refine le_trans (compare_paths (copies_gaussian hG d u)
    ((normalized_gaussian n).comp_right Real.exp) hm' (fun s => normalized_mean n _)
    ?_ ?_ ?_ hE) ?_
  · intro s
    simp [copies_cov hG, hv, normalized_var n (Real.exp_pos s)]
  · intro s t
    simp only [Function.comp_apply, copies_cov hG, hv, normalized_cov]
    split_ifs with e
    · exact h s t e
    · exact (corr_pos _ _ _).le
  · exact ae_of_all _ fun a => (continuous_normalized n a).comp_continuous
      Real.continuous_exp (fun x => Real.exp_pos x)
  · refine measureReal_mono fun a ha y hy => ?_
    have h' := ha (Real.log y)
    rw [Function.comp_apply, Real.exp_log hy] at h'
    have h₀ := Real.sqrt_pos.mpr (kernel_pos n hy hy)
    simpa using (lt_div_iff₀ h₀).mp h'

open Real

private lemma upper_bound (hG : IsGaussianProcess Z P)
    (hm : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hv : ∀ s t, covariance (Z s) (Z t) P = exp (-((s - t) ^ 2 / 4)))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1) {n : ℕ} (hn : 0 < (n : ℝ))
    (ha : accurate w n) :
    polyPersistence n ≤ processPersistence P Z ((1 - w) * (π - w) * √n) := by
  let T := (1 - w) * (π - w) * √n
  let v := 2 * (1 - w) * √n
  have hp : 0 < π - w := by linarith [pi_gt_three]
  have hv₀ : 0 < v := by unfold v; have h := sub_pos.mpr hw'; positivity
  have hT : 0 ≤ T := by unfold T; have h := sub_pos.mpr hw'; positivity
  let a (t : Icc 0 T) := w / 4 + (t : ℝ) / v
  have h₁ (t : Icc 0 T) : a t ∈ Icc (w / 4) (π / 2 - w / 4) := by
    refine ⟨le_add_of_nonneg_right (div_nonneg t.property.1 hv₀.le), ?_⟩
    apply add_le_of_le_sub_left
    apply (div_le_iff₀ hv₀).mpr
    exact t.property.2.trans (le_of_eq (by unfold T v; ring))
  have h₂ (t : Icc 0 T) : a t ∈ Ioo 0 (π / 2) :=
    ⟨by linarith [(h₁ t).1], by linarith [(h₁ t).2]⟩
  have h₃ (t : Icc 0 T) : middle w (coord (a t)) := by
    rw [middle, ang_coord (h₂ t)]; exact h₁ t
  refine persistence_upper hG hm hv hc n hT (fun t => exp (coord (a t))) ?_
    (fun _ => exp_pos _) ?_
  · have ht : Continuous fun t => tan (a t) :=
      continuousOn_tan.comp_continuous (by unfold a; fun_prop) fun t =>
        (cos_pos_of_mem_Ioo ⟨by linarith [(h₂ t).1, pi_pos], (h₂ t).2⟩).ne'
    exact (continuous_const.mul (ht.log fun t =>
      (tan_pos_of_pos_of_lt_pi_div_two (h₂ t).1 (h₂ t).2).ne')).rexp
  intro s t
  have h := corr_upper hw hw' ha (h₃ s) (h₃ t)
  rw [ang_coord (h₂ s), ang_coord (h₂ t)] at h
  have e : v * (a s - a t) = (s : ℝ) - t := by unfold a; field_simp; ring
  rw [show (s : ℝ) - t = _ from e.symm]
  exact h

-- The two extra blocks cover the ends where only the coarse estimate is uniform.
private lemma blocks {w : ℝ} (hw : 0 < w) {m : ℕ} (hm : (m : ℝ) * w = π / 2) :
    ∃ (d : ℝ → Fin (m + 2)) (u : ℝ → ℝ), (∀ s, u s ∈ Icc 0 w) ∧
      ∀ s t, d s = d t →
        (middle w s ∧ middle w t ∧ u s - u t = ang s - ang t) ∨
        u s - u t = 2 * (ang s - ang t) := by
  let left : Fin (m + 2) := ⟨m, by omega⟩
  let right : Fin (m + 2) := ⟨m + 1, by omega⟩
  let f (i : Fin (m + 2)) (s : ℝ) :=
    if i.val = m then 2 * ang s else if i.val = m + 1 then 2 * (ang s - (π / 2 - w / 4))
    else ang s - i.val * w
  have cover (s : ℝ) : ∃ i, f i s ∈ Icc 0 w ∧ (i.val < m → middle w s) := by
    obtain ⟨h₀, h₁⟩ := ang_mem s
    by_cases h : ang s < w / 4
    · refine ⟨left, ?_, by simp [left]⟩
      simp only [left, f, ↓reduceIte, mem_Icc]; constructor <;> linarith
    by_cases h' : π / 2 - w / 4 < ang s
    · refine ⟨right, ?_, by simp [right]⟩
      simp only [right, f, Nat.succ_ne_self, ↓reduceIte, mem_Icc]
      constructor <;> linarith
    let k := ⌊ang s / w⌋₊
    have hdiv := div_nonneg h₀.le hw.le
    have hk : k < m := (Nat.floor_lt hdiv).mpr ((div_lt_iff₀ hw).mpr (by linarith))
    refine ⟨⟨k, by omega⟩, ?_, fun _ => ⟨le_of_not_gt h, le_of_not_gt h'⟩⟩
    simp only [f, hk.ne, (show k ≠ m + 1 by omega), ↓reduceIte, mem_Icc]
    have hl : (k : ℝ) * w ≤ ang s := (le_div_iff₀ hw).mp (Nat.floor_le hdiv)
    have hu : ang s < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
    constructor <;> linarith
  choose d hd hd' using cover
  refine ⟨d, fun s => f (d s) s, hd, ?_⟩
  intro s t e
  simp only [e]
  unfold f
  split_ifs with h h'
  · right; ring
  · right; ring
  · have hi : (d t).val < m := by have := (d t).isLt; omega
    exact Or.inl ⟨hd' s (by rw [e]; exact hi), hd' t hi, by ring⟩

private lemma lower_bound (hG : IsGaussianProcess Z P)
    (hm : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hv : ∀ s t, covariance (Z s) (Z t) P = exp (-((s - t) ^ 2 / 4)))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1) (hmw : (m : ℝ) * w = π / 2)
    {n : ℕ} (hn : 2 ≤ (n : ℝ)) (ha : accurate w n) :
    processPersistence P Z (2 * (1 + w) * w * √n) ^ (m + 2) ≤ polyPersistence n := by
  obtain ⟨d, u, hu, hd⟩ := blocks hw hmw
  let v := 2 * (1 + w) * √n
  have hv₀ : 0 ≤ v := by unfold v; positivity
  refine persistence_lower hG hm hv hc n (by positivity) d (fun s => v * u s) ?_ ?_
  · intro s
    refine ⟨mul_nonneg hv₀ (hu s).1, (mul_le_mul_of_nonneg_left (hu s).2 hv₀).trans ?_⟩
    exact le_of_eq (by unfold v; ring)
  intro s t hst
  have hh : |u s - u t| ≤ w := abs_le.mpr
    ⟨by linarith [(hu s).1, (hu t).2], by linarith [(hu t).1, (hu s).2]⟩
  rw [← mul_sub]
  have e : v ^ 2 = 4 * (1 + w) ^ 2 * n := by
    unfold v
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [mul_pow, e]
  rcases hd s t hst with ⟨hs, ht, h⟩ | h
  · rw [h] at hh ⊢
    refine le_trans (le_of_eq ?_) (corr_lower hw hw' (by positivity : 0 ≤ 1 + w) hh ?_)
    · congr 1; ring
    intro x hx
    linarith [(abs_le.mp (ha x (middle_between hs ht hx))).2]
  rw [h] at hh ⊢
  have h' : |ang s - ang t| ≤ w := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    linarith
  refine le_trans (le_of_eq ?_) (corr_lower hw hw' (by positivity : 0 ≤ 4 * (1 + w)) h' ?_)
  · congr 1; ring
  intro x _
  obtain ⟨hp, hq, he⟩ := frac_props x
  have hb := (basic_bounds hn hp hq he (show scale n x = _ from rfl)).1
  have h₀ : 0 ≤ scale n x := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.le) hq.le
  rw [spread_center n x (n * frac x)]
  nlinarith [mul_nonneg hw.le h₀, sq_nonneg (mom n x (n * frac x) 1)]

private lemma process_pos (hG : IsGaussianProcess Z P)
    (hm : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hv : ∀ s t, covariance (Z s) (Z t) P = exp (-((s - t) ^ 2 / 4)))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) (T : ℝ) :
    0 < processPersistence P Z T := by
  have h := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul_atTop (show 0 < (1 - 1 / 2) * (π - 1 / 2) by
    have : 0 < π - 1 / 2 := by linarith [pi_gt_three]
    positivity)
  obtain ⟨n, hn, ha, ht⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_accurate (w := 1 / 2) (by norm_num) (by norm_num)).and
      (h'.eventually (eventually_ge_atTop T)))).exists
  refine (polyPersistence_pos n).trans_le ((upper_bound hG hm hv hc (by norm_num)
    (by norm_num) (by exact_mod_cast hn) ha).trans (measureReal_mono ?_))
  exact fun ω hω t ht' => hω t ⟨ht'.1, ht'.2.trans ht⟩

omit [IsProbabilityMeasure P] in
private lemma scaled_limit {b c : ℝ} (hc : 0 < c) (k : ℕ)
    (hb : Tendsto (fun T : ℝ => log (processPersistence P Z T) / T) atTop (𝓝 (-b))) :
    Tendsto (fun n : ℕ => log (processPersistence P Z (c * √n) ^ k) / (π * √n))
      atTop (𝓝 (-b * (k * c / π))) := by
  have ht := (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  refine ((hb.comp ht).mul_const (k * c / π)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, log_pow]
  field_simp

-- First take n to infinity for a fixed partition. The two comparison lengths, divided
-- by √n and summed over the copies, both tend to π as the mesh goes to zero.
private lemma persistence_limit (hG : IsGaussianProcess Z P)
    (hm : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hv : ∀ s t, covariance (Z s) (Z t) P = exp (-((s - t) ^ 2 / 4)))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) {b : ℝ}
    (hb : Tendsto (fun T : ℝ => log (processPersistence P Z T) / T) atTop (𝓝 (-b))) :
    Tendsto (fun n : ℕ => log (polyPersistence n) / (π * √n)) atTop (𝓝 (-b)) := by
  let W (m : ℕ) := (π / 2) / m
  have hw : Tendsto W atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have small : ∀ᶠ m in atTop, 0 < W m ∧ W m < 1 ∧ (m : ℝ) * W m = π / 2 := by
    filter_upwards [eventually_gt_atTop 0, hw.eventually_lt_const zero_lt_one] with m hm hw'
    have h : 0 < (m : ℝ) := by exact_mod_cast hm
    exact ⟨by unfold W; positivity, hw', mul_div_cancel₀ _ h.ne'⟩
  have hn₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 2)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hlim : Tendsto (fun m => -b * ((π + 4 * W m) * (1 + W m) / π))
        atTop (𝓝 (-b)) := by
      simpa [pi_pos.ne'] using (((((hw.const_mul 4).const_add π).mul
        (hw.const_add 1)).div_const π).const_mul (-b))
    obtain ⟨m, ⟨hw₀, hw₁, he⟩, hlt⟩ := (small.and (hlim.eventually_const_lt ha)).exists
    have e : ((m + 2 : ℕ) : ℝ) * (2 * (1 + W m) * W m) =
        (π + 4 * W m) * (1 + W m) := by
      push_cast
      linear_combination 2 * (1 + W m) * he
    have ht := scaled_limit (by positivity : 0 < 2 * (1 + W m) * W m) (m + 2) hb
    rw [e] at ht
    filter_upwards [hn₂, eventually_accurate hw₀ hw₁, ht.eventually_const_lt hlt]
      with n hn hacc hlow
    refine hlow.trans_le (div_le_div_of_nonneg_right (log_le_log ?_
      (lower_bound hG hm hv hc hw₀ hw₁ he hn hacc)) (by positivity))
    exact pow_pos (process_pos hG hm hv hc _) _
  · have hlim : Tendsto (fun m => -b * ((1 - W m) * (π - W m) / π))
        atTop (𝓝 (-b)) := by
      simpa [pi_pos.ne'] using ((((hw.const_sub 1).mul
        (hw.const_sub π)).div_const π).const_mul (-b))
    obtain ⟨m, ⟨hw₀, hw₁, _⟩, hlt⟩ := (small.and (hlim.eventually_lt_const ha)).exists
    have hp : 0 < (1 - W m) * (π - W m) :=
      mul_pos (sub_pos.mpr hw₁) (by linarith [pi_gt_three])
    have ht := scaled_limit hp 1 hb
    simp only [Nat.cast_one, one_mul, pow_one] at ht
    filter_upwards [hn₂, eventually_accurate hw₀ hw₁, ht.eventually_lt_const hlt]
      with n hn hacc hupp
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log (polyPersistence_pos n)
      (upper_bound hG hm hv hc hw₀ hw₁ (by linarith) hacc)) (by positivity)) hupp

end Comparison

/-- **Persistence probability of the random replicator polynomial**
(Can–Duong–Pham 2019, Theorem 1.1). Let `fₙ(y) = ∑_{i=0}^n C(n,i) aᵢ yⁱ` with
`n = d - 1` and i.i.d. standard normal coefficients `aᵢ`. With `b` the
persistence exponent of the centered stationary Gaussian process `Z` with
correlation `E[Z₀Zₜ] = e^{-t²/4}`, i.e.
`b = -lim_{T→∞} T⁻¹ log P(inf_{0≤t≤T} Z(t) > 0)`, one has
`lim_{n→∞} (log P(fₙ > 0 on (0,∞))) / (π√n) = -b`. The probability that a
random `d`-player two-strategy game has no internal equilibrium is twice the
persistence probability, by symmetry of the coefficients, hence decays like
`exp(-(b+o(1))π√d)`: subexponentially in the number of players.

The conclusion is the conjunction of the polynomial persistence limit, the
identification of the no-internal-equilibrium probability `qₙ` as
`qₙ = 2 * polyPersistence n`, and the corollary limit
`(log qₙ) / (π√(n+1)) → -b` with player count `d = n + 1`. Only the first conjunct is the source's
Theorem 1.1; the source states neither the factor `2` nor the limit in `d`.

The hypotheses state that `Z` is that process: `hGauss` (Gaussian),
`hmean` (centered), `hcov` (stationary covariance `e^{-(s-t)²/4}`). `hcont`
(sample paths a.s. continuous) is the standard regularity condition under which
the persistence event `∀ t ∈ [0,T], Z t > 0` agrees with `inf > 0`. `hb` states
that `b` is the persistence exponent of `Z`.

Sources: Van Hao Can, Manh Hong Duong, Viet Hung Pham, "Persistence probability
of a random polynomial arising from evolutionary game theory", Journal of Applied
Probability 56 (2019), 870–890, Theorem 1.1 (with Lemmas 2.1, 2.3–2.4 and
Propositions 3.1–3.2), https://doi.org/10.1017/jpr.2019.50; arXiv:1804.05908,
https://doi.org/10.48550/arXiv.1804.05908. -/
public theorem replicator_polynomial_persistence_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → Ω → ℝ)
    (hGauss : IsGaussianProcess Z P)
    (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hcov : ∀ s t, covariance (Z s) (Z t) P = Real.exp (-((s - t) ^ 2 / 4)))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    (b : ℝ)
    (hb : Tendsto (fun T : ℝ => Real.log (processPersistence P Z T) / T)
      atTop (𝓝 (-b))) :
    Tendsto (fun n : ℕ => Real.log (polyPersistence n) / (Real.pi * Real.sqrt n))
      atTop (𝓝 (-b)) ∧
    (∀ n, noInternalEquilibriumProb n = 2 * polyPersistence n) ∧
    Tendsto (fun n : ℕ => Real.log (noInternalEquilibriumProb n) /
      (Real.pi * Real.sqrt (n + 1))) atTop (𝓝 (-b))
    := by
  have h := persistence_limit hGauss hmean hcov hcont hb
  exact ⟨h, noInternalEquilibriumProb_eq, player_count_limit h⟩

end WantedExt.Biology.ReplicatorPolynomialPersistenceWanted
