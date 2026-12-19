/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
import all MathlibExt.Probability.Distributions.PoissonRace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Good–Toulmin prediction in two Poisson batches

For one label, the prediction error simplifies to the indicator that both counts vanish
minus a signed power of the first count. This makes its first two moments explicit. To
optimize the risk over finite alphabets, write each summand per unit of rate as an integral
of exponentials. Convexity leaves only a single active label and the limit of diffuse
uniform alphabets to compare.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal
namespace ProbabilityTheory.GoodToulmin

/-- **Good–Toulmin prediction error for two batches.**
For a finite alphabet with initial and future counts $(a_j,b_j)$ and future-to-initial
exposure ratio $t$, the predictor assigns $-(-t)^{a_j}$ to labels already seen and zero
otherwise. Its signed error is this total prediction minus the number of labels absent
from the first batch and present in the second.

Source: B. Efron and R. Thisted, *Estimating the number of unseen species: How many words
did Shakespeare know?*, [§2, (2.3)–(2.4), p. 437](https://doi.org/10.1093/biomet/63.3.435),
identify the alternating series as formula (24) of I. J. Good and G. H. Toulmin (1956).
The error here subtracts the realized future count, not its expectation. -/
@[expose] public def predictionError {ι : Type*} [Fintype ι] (t : ℝ≥0) (c : ι → ℕ × ℕ) : ℝ :=
  (∑ j, if (c j).1 = 0 then 0 else - (-(t : ℝ)) ^ (c j).1) -
    ∑ j, if (c j).1 = 0 ∧ (c j).2 ≠ 0 then 1 else 0

private abbrev atom (c : ℕ × ℕ) : ℝ := if c = (0, 0) then 1 else 0
private abbrev delta (t : ℝ≥0) (c : ℕ × ℕ) := atom c - (-(t : ℝ)) ^ c.1
private abbrev w (t x : ℝ) := Real.exp ((t ^ 2 - 1) * x) - Real.exp (-(1 + t) * x)
private abbrev batch (t q : ℝ≥0) := (poissonMeasure q).prod (poissonMeasure (t * q))

private lemma cell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → ℕ × ℕ} {t q : ℝ≥0} (h : HasLaw c (batch t q) P) :
    MemLp (delta t ∘ c) 2 P ∧ (∫ ω, delta t (c ω) ∂P) = 0 ∧
      variance (delta t ∘ c) P = w t q := by
  let A := atom ∘ c
  let F (z : ℝ) (ω : Ω) := z ^ (c ω).1
  have hx : HasLaw (Prod.fst ∘ c) (poissonMeasure q) P := measurePreserving_fst.hasLaw.comp h
  have ha : MemLp A 2 P := MemLp.of_bound
    ((measurable_of_countable atom).comp_aemeasurable h.aemeasurable).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by by_cases hh : c ω = (0, 0) <;> simp [A, atom, hh])
  have hA : (∫ ω, A ω ∂P) = Real.exp (-(1 + t) * (q : ℝ)) := by
    rw [show (∫ ω, A ω ∂P) = ∫ k, atom k ∂batch t q from h.integral_comp (f := atom) .of_discrete]
    have he := integral_indicator_one (μ := batch t q) (measurableSet_singleton ((0, 0) : ℕ × ℕ))
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply] at he
    dsimp only [atom]
    rw [he, measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
    change (poissonMeasure q).real {0} * (poissonMeasure (t * q)).real {0} = _
    simp only [poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, ← Real.exp_add, NNReal.coe_mul]; congr 1; ring
  have hF (z : ℝ) : Integrable (F z) P := by
    apply hx.integrable_comp (f := fun k ↦ z ^ k)
    rw [integrable_poissonMeasure_iff]; simpa only [norm_pow, Real.norm_eq_abs, mul_comm] using
      (hasSum_pow_mul_poisson q |z|).summable
  have hE (z : ℝ) : (∫ ω, F z ω ∂P) = Real.exp (q * (z - 1)) := by
    rw [show (∫ ω, F z ω ∂P) = ∫ k : ℕ, z ^ k ∂poissonMeasure q from
      hx.integral_comp (f := fun k ↦ z ^ k) .of_discrete, integral_poissonMeasure]
    simpa only [smul_eq_mul, mul_comm] using (hasSum_pow_mul_poisson q z).tsum_eq
  have hpow (z : ℝ) (ω) : F z ω ^ 2 = F (z ^ 2) ω := by simp only [F, ← pow_mul, Nat.mul_comm]
  have h₂ := (memLp_two_iff_integrable_sq (hF (-(t : ℝ))).1).2 (by
    simp_rw [hpow]; exact hF _)
  have hd : MemLp (delta t ∘ c) 2 P := ha.sub h₂
  have h₀ : (∫ ω, delta t (c ω) ∂P) = 0 := by
    change (∫ ω, A ω - F (-(t : ℝ)) ω ∂P) = 0
    rw [integral_sub (ha.integrable (by simp)) (hF _), hA, hE, sub_eq_zero]; congr 1; ring
  refine ⟨hd, h₀, ?_⟩
  have he (ω) : delta t (c ω) ^ 2 = F ((t : ℝ) ^ 2) ω - A ω := by
    by_cases hz : c ω = (0, 0)
    · simp [delta, atom, A, F, hz]
    · simp [delta, atom, A, F, hz, sq, ← mul_pow]
  rw [variance_eq_sub hd]; change (∫ ω, delta t (c ω) ^ 2 ∂P) - (∫ ω, delta t (c ω) ∂P) ^ 2 = _
  simp_rw [he, h₀]; rw [integral_sub (hF _) (ha.integrable (by simp)), hE, hA]
  simp [w, mul_comm (q : ℝ)]

/-- **Exact mean-square prediction error in the Poisson model.**
For each label in a finite alphabet the initial and future counts are independent Poisson
variables of means $q_j$ and $tq_j$, and these pairs are independent across labels.
The unsmoothed Good–Toulmin predictor is unbiased for the random number of newly observed
labels. Its error has finite second moment equal to
$\sum_j [\exp((t^2-1)q_j)-\exp(-(1+t)q_j)]$.

Sources:
- B. Efron and R. Thisted, *Estimating the number of unseen species: How many words did
  Shakespeare know?*, [§2, (2.2)–(2.4), p. 437](https://doi.org/10.1093/biomet/63.3.435),
  for the alternating expectation identity in their Poisson model.
- A. Orlitsky, A. T. Suresh and Y. Wu, *Estimating the number of unseen species*,
  [§4.1, Lemma 1, and §4.2, proof of Lemma 3, pp. 9–11](https://arxiv.org/pdf/1511.07428v3#page=9),
  for unbiased prediction and the per-label second moment for general linear predictors.
  The displayed exponential risk specializes their calculation to the unsmoothed coefficients. -/
public theorem predictionError_poisson {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (q : ι → ℝ≥0) (t : ℝ≥0) (C : ι → Ω → ℕ × ℕ)
    (hlaw : ∀ j, HasLaw (C j) ((poissonMeasure (q j)).prod (poissonMeasure (t * q j))) P)
    (hi : iIndepFun C P) :
    let D (ω : Ω) := predictionError t (fun j ↦ C j ω)
    MemLp D 2 P ∧ (∫ ω, D ω ∂P) = 0 ∧ (∫ ω, (D ω) ^ 2 ∂P) =
      ∑ j, (Real.exp (((t : ℝ) ^ 2 - 1) * q j) - Real.exp (-(1 + (t : ℝ)) * q j)) := by
  intro D
  let Y j := delta t ∘ C j
  have h j := cell (hlaw j)
  have he : D = ∑ j, Y j := by
    funext ω; simp only [D, predictionError, Finset.sum_apply, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _; dsimp only [Y, Function.comp_apply]
    by_cases hu : (C j ω).1 = 0 <;> by_cases hv : (C j ω).2 = 0 <;>
      simp [hu, hv, delta, atom, Prod.ext_iff]
  rw [he]; have h₂ := memLp_finsetSum' univ (f := Y) (fun i _ ↦ (h i).1)
  have h₀ : (∫ ω, (∑ j, Y j) ω ∂P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum univ (f := Y) (fun i _ ↦ (h i).1.integrable (by simp))]
    simp only [Y, Function.comp_apply, (h _).2.1, sum_const_zero]
  have H := IndepFun.variance_sum (s := univ) (X := Y) (fun j _ ↦ (h j).1) (fun i _ j _ hij ↦
    (hi.indepFun hij).comp (measurable_of_countable _) (measurable_of_countable _))
  rw [variance_eq_sub h₂] at H
  simp only [Pi.pow_apply, h₀, zero_pow (by decide : 2 ≠ 0), sub_zero] at H
  exact ⟨h₂, h₀, H.trans (sum_congr rfl fun i _ ↦ (h i).2.2)⟩

private abbrev R {ι : Type*} [Fintype ι] (t : ℝ≥0) (q : ι → ℝ≥0) :=
  ∫ c, (predictionError t c) ^ 2 ∂(Measure.pi fun i ↦ batch t (q i))
private lemma eval {ι : Type*} [Fintype ι] (t : ℝ≥0) (q : ι → ℝ≥0) : R t q = ∑ j, w t (q j) := by
  let μ := Measure.pi (fun i ↦ batch t (q i))
  let X (j : ι) (z : ι → ℕ × ℕ) := z j
  have H (j : ι) : HasLaw (X j) (batch t (q j)) μ :=
    (measurePreserving_eval (fun i ↦ batch t (q i)) j).hasLaw
  have hi : iIndepFun X μ := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  exact (predictionError_poisson q t X H hi).2.2

private lemma envelope {ι : Type*} [Fintype ι] (t : ℝ≥0) (q : ι → ℝ≥0) {n : ℝ≥0}
    (hs : ∑ i, q i = n) :
    R t q ≤ max ((n : ℝ) * (t ^ 2 + t : ℝ)) (w t n) := by
  let a := -(1 + (t : ℝ)); let b := (t : ℝ) ^ 2 - 1
  have hab : a ≤ b := by dsimp [a, b]; nlinarith [t.coe_nonneg, sq_nonneg (t : ℝ)]
  let I (x : ℝ) := ∫ s in a..b, Real.exp (s * x)
  have hc (x : ℝ) : Continuous (fun s ↦ Real.exp (s * x)) := by fun_prop
  have prodI (x : ℝ) : x * I x = w t x := by
    by_cases hx : x = 0
    · simp [hx, w]
    · dsimp only [I]; rw [intervalIntegral.integral_comp_mul_right _ hx, integral_exp, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hconv : ConvexOn ℝ Set.univ I := by
    refine ⟨convex_univ, ?_⟩; intro x _ y _ u v hu hv huv
    simp only [smul_eq_mul]; dsimp only [I]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hc x).const_mul u |>.intervalIntegrable ..)
        ((hc y).const_mul v |>.intervalIntegrable ..)]
    apply intervalIntegral.integral_mono_on hab ((hc _).intervalIntegrable ..)
      (((hc x).const_mul u).add ((hc y).const_mul v) |>.intervalIntegrable ..)
    intro s _
    have h := convexOn_exp.2 (x := s * x) (y := s * y) (Set.mem_univ _) (Set.mem_univ _) hu hv huv
    simpa only [Pi.add_apply, smul_eq_mul,
      show s * (u * x + v * y) = u * (s * x) + v * (s * y) by ring] using h
  have hzero : I 0 = t ^ 2 + (t : ℝ) := by simp [I, a, b]; ring
  have H (j : ι) : w t (q j) ≤ (q j : ℝ) * max (I 0) (I n) := by
    rw [← prodI]; apply mul_le_mul_of_nonneg_left _ (q j).coe_nonneg
    apply hconv.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _)
    exact ⟨(q j).coe_nonneg, by exact_mod_cast hs ▸ (single_le_sum (s := univ) (f := q)
      (fun i _ ↦ zero_le) (mem_univ j))⟩
  rw [eval]; refine (sum_le_sum fun j _ ↦ H j).trans_eq ?_
  have hsum : ∑ j, (q j : ℝ) = n := by exact_mod_cast hs
  rw [← sum_mul, hsum, mul_max_of_nonneg _ _ n.coe_nonneg, hzero, prodI]

private lemma diffuse (t n : ℝ≥0) (hn : 0 < n) :
    Tendsto (fun m : ℕ ↦ R t (fun _ : Fin (m + 1) ↦ n / (m + 1))) atTop
      (𝓝 ((n : ℝ) * (t ^ 2 + t : ℝ))) := by
  let a := (t : ℝ) ^ 2 - 1; let b := -(1 + (t : ℝ))
  have der (c : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) c 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (c * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have h := ((der a).sub (der b)).tendsto_slope_zero_right
  let x (m : ℕ) := (n : ℝ) / ((m : ℝ) + 1)
  have hx : Tendsto x atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m ↦
      div_pos (by exact_mod_cast hn) (by positivity)⟩
    simpa [x, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (n : ℝ)
  have H := (h.comp hx).const_mul (n : ℝ)
  have hab : a - b = (t : ℝ) ^ 2 + t := by dsimp [a, b]; ring
  rw [hab] at H; apply H.congr; intro m
  rw [eval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Pi.sub_apply, Function.comp_apply, zero_add, mul_zero, Real.exp_zero,
    sub_self, sub_zero,
    smul_eq_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one, Nat.cast_add_one]
  dsimp [x, w, a, b]; have hn' : (n : ℝ) ≠ 0 := (show 0 < (n : ℝ) from hn).ne'
  field_simp

/-- **Sharp worst-case risk of unsmoothed Good–Toulmin prediction.**
For first-batch exposure $n>0$ and follow-up ratio $t\ge0$, take the supremum of the mean
squared prediction error over all finite alphabets and nonnegative label rates $q_j$ summing to
$n$, where the pairs of counts are independent across labels and the pair of label $j$ has law
$\operatorname{Pois}(q_j)\otimes\operatorname{Pois}(tq_j)$. It is
$\max\{n(t^2+t),\exp((t^2-1)n)-\exp(-(1+t)n)\}$.

Source: A. Orlitsky, A. T. Suresh and Y. Wu, *Estimating the number of unseen species:
A bird in the hand is worth log n in the bush*, arXiv:1511.07428v3,
[§4.1, Lemma 2, p. 9](https://arxiv.org/pdf/1511.07428v3#page=9). The exact finite-exposure
supremum over finite alphabets is not stated in that lemma and is derived here.

Source claims: Orlitsky, Suresh and Wu (§4.1, Lemma 2, p. 9) prove that the worst-case
normalized risk diverges for $t>1$. -/
public theorem isLUB_poisson_risks (t n : ℝ≥0) (hn : 0 < n) :
    IsLUB {v : ℝ | ∃ (k : ℕ) (q : Fin k → ℝ≥0), ∑ i, q i = n ∧
      v = ∫ c, (predictionError t c) ^ 2 ∂(Measure.pi fun i ↦
        (poissonMeasure (q i)).prod (poissonMeasure (t * q i)))}
    (max ((n : ℝ) * ((t : ℝ) ^ 2 + t))
      (Real.exp (((t : ℝ) ^ 2 - 1) * n) - Real.exp (-(1 + (t : ℝ)) * n))) := by
  constructor
  · rintro y ⟨k, q, hs, rfl⟩; exact envelope t q hs
  · intro y hy; apply max_le
    · apply le_of_tendsto' (diffuse t n hn); intro m
      apply hy; refine ⟨m + 1, fun _ ↦ n / (m + 1), ?_, rfl⟩
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]; field_simp
    · have he : R t (fun _ : Fin 1 ↦ n) = w t n := by simp [eval]
      apply hy; exact ⟨1, fun _ ↦ n, by simp, he.symm⟩

end ProbabilityTheory.GoodToulmin
