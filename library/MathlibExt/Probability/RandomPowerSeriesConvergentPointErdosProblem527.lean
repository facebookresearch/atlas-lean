/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import MathlibExt.Probability.RandomSignSequenceShared
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Convergent points of random power series (Erdős Problem 527)

Source: T. F. Bloom, Erdős Problems, Problem #527, erdosproblems.com/527 (not read; unverified);
UnsolvedMath record UM-30006919 (`EP-527`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0
(not read; unverified).

The names below lie in the namespace
`MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527Wanted`.

## Main definitions

* `randomSeriesHasConvergentPoint`: if `∑ aₙ ^ 2 = ∞` and `aₙ = o(1/√n)` for real `aₙ`, then for
  independent uniform random signs `εₙ` on any probability space, almost surely the partial sums of
  `∑ εₙ aₙ z ^ n` converge at some `z` with `|z| = 1`.

## Main results

* `randomSeriesHasConvergentPoint_holds`: this statement is true.

## Proof

Cut the series into the blocks `s ^ 2 ≤ n < (s + 1) ^ 2` and start at a large block `s₀`. Since the
block variances have divergent sum, there are squared radii `R s` with `R s₀ = 1` that tend to zero,
decrease over each block by at most its variance, and stay above a fixed multiple of an antitone
majorant of `n aₙ ^ 2`. An angle is alive at time `s` if the partial sum from `s₀ ^ 2` has stayed in
the discs of squared radius `R i` for all `i ≤ s`. The weight of the living angles is the integral
of `(R s - |partial sum| ^ 2) ^ 2` over them. Second and fourth moments of the block sums, together
with Bessel's inequality in the angle, bound the mean loss and the mean square change of the weight
over one block. Hence the mean of `((1 - s ^ (1/4) * weight)₊) ^ 2` grows by at most a constant
times `s ^ (-5/4)` per block, starting at zero. By Markov's inequality, the probability that no
living angle remains at time `s` is at most the tail from `s₀` of a convergent series.
Outside this event
for every `s`, compactness gives an angle that stays alive forever, and there the partial sums
converge because `R s` tends to zero. Letting `s₀` tend to infinity gives the almost sure statement.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527Wanted

open MathlibExt.Probability.RandomSignSequenceShared

open MeasureTheory in
/-- Erdős Problem 527: if `aₙ ∈ ℝ` with `∑ aₙ ^ 2 = ∞` and `aₙ = o(n ^ (-1/2))`, then for almost
every choice of independent uniform signs `εₙ` there is `z` with `|z| = 1` at which
`∑ₙ εₙ aₙ z ^ n` converges (its partial sums have a limit). -/
def randomSeriesHasConvergentPoint : Prop :=
  ∀ a : ℕ → ℝ, ¬ Summable (fun n => a n ^ 2) →
    (fun n : ℕ => a n) =o[Filter.atTop] (fun n : ℕ => 1 / Real.sqrt n) →
    ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      (ε : ℕ → Ω → ℝ), IsRandomSignSequence ε →
      ∀ᵐ ω, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ L : ℂ, Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, ((ε n ω * a n : ℝ) : ℂ) * z ^ n) Filter.atTop (nhds L)

end MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527Wanted

end

namespace MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527Wanted

open MathlibExt.Probability.RandomSignSequenceShared
open MeasureTheory ProbabilityTheory

section Proof

/-- A sequence of independent uniform signs taking the values `±1` everywhere. -/
private structure Signs {Ω : Type} [MeasureSpace Ω] (ε : ℕ → Ω → ℝ) : Prop where
  meas : ∀ n, Measurable (ε n)
  indep : iIndepFun ε
  val : ∀ n ω, ε n ω = 1 ∨ ε n ω = -1
  half : ∀ n, volume {ω | ε n ω = 1} = 1 / 2

variable {Ω : Type} [MeasureSpace Ω] {ε : ℕ → Ω → ℝ}

private lemma Signs.sign_sq (h : Signs ε) (n : ℕ) (ω : Ω) : ε n ω ^ 2 = 1 := by
  rcases h.val n ω with h | h <;> simp [h]

private lemma Signs.sign_abs (h : Signs ε) (n : ℕ) (ω : Ω) : |ε n ω| = 1 := by
  rcases h.val n ω with h | h <;> simp [h]

private lemma Signs.meas_sum (h : Signs ε) (c : ℕ → ℝ) (I : Finset ℕ) :
    Measurable (fun ω => ∑ n ∈ I, ε n ω * c n) :=
  Finset.measurable_sum _ fun n _ => (h.meas n).mul_const _

private lemma Signs.abs_sum_le (h : Signs ε) (c : ℕ → ℝ) (I : Finset ℕ) (ω : Ω) :
    |∑ n ∈ I, ε n ω * c n| ≤ ∑ n ∈ I, |c n| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, h.sign_abs])

variable [IsProbabilityMeasure (volume : Measure Ω)]

private lemma Signs.compl (h : Signs ε) (n : ℕ) : volume {ω | ε n ω = 1}ᶜ = 1 / 2 := by
  have h1 : MeasurableSet {ω | ε n ω = 1} := h.meas n (measurableSet_singleton 1)
  rw [prob_compl_eq_one_sub h1, h.half]
  simp

/-- A uniform sign has the same law as its negative. -/
private lemma Signs.neg_law (h : Signs ε) (n : ℕ) :
    IdentDistrib (ε n) (fun ω => -ε n ω) volume volume where
  aemeasurable_fst := (h.meas n).aemeasurable
  aemeasurable_snd := (h.meas n).neg.aemeasurable
  map_eq := by
    ext s hs
    have hm : Measurable (fun ω => -ε n ω) := (h.meas n).neg
    rw [Measure.map_apply (h.meas n) hs, Measure.map_apply hm hs]
    have key : ∀ (f : Ω → ℝ) (p q : Prop), (∀ ω, ε n ω = 1 → (f ω ∈ s ↔ p)) →
        (∀ ω, ε n ω = -1 → (f ω ∈ s ↔ q)) →
        f ⁻¹' s = {ω | (ε n ω = 1 ∧ p) ∨ (¬ε n ω = 1 ∧ q)} := by
      intro f p q hp hq
      ext ω
      rcases h.val n ω with h1 | h1
      · simp [hp ω h1, h1]
      · have : ¬ (-1 : ℝ) = 1 := by norm_num
        simp [hq ω h1, h1, this]
    rw [key (ε n) (1 ∈ s) (-1 ∈ s) (fun ω h1 => by rw [h1]) (fun ω h1 => by rw [h1]),
      key (fun ω => -ε n ω) (-1 ∈ s) (1 ∈ s) (fun ω h1 => by rw [h1])
        (fun ω h1 => by rw [h1, neg_neg])]
    have h1 := h.half n
    have h2 := h.compl n
    rw [Set.compl_ofPred] at h2
    by_cases hp : (1 : ℝ) ∈ s <;> by_cases hq : (-1 : ℝ) ∈ s <;> simp [hp, hq, h1, h2]

/-- The whole sign sequence has the same law as its negative. -/
private lemma Signs.integral_neg (h : Signs ε) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω, F (fun n => -ε n ω) = ∫ ω, F (fun n => ε n ω) := by
  have h2 : iIndepFun (fun n ω => -ε n ω) (volume : Measure Ω) :=
    h.indep.comp (fun _ t => -t) (fun _ => measurable_neg)
  exact (((IdentDistrib.pi h.neg_law h.indep h2).comp hF).integral_eq).symm

/-- Keep the entries of `e` before `N` and take the later ones from `e'`. -/
private def splice (N : ℕ) (e e' : ℕ → ℝ) (n : ℕ) : ℝ := if n < N then e n else e' n

/-- Signs from `N` on may be resampled independently of the earlier ones. -/
private lemma Signs.integral_splice (h : Signs ε) (N M : ℕ) {F : (ℕ → ℝ) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ e, |F e| ≤ C)
    (hdep : ∀ e e' : ℕ → ℝ, (∀ n < M, e n = e' n) → F e = F e') :
    ∫ ω, F (fun n => ε n ω) = ∫ ω, ∫ ω', F (splice N (fun n => ε n ω) (fun n => ε n ω')) := by
  set S := Finset.range N
  set T := Finset.Ico N M
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [S, T, Finset.mem_range, Finset.mem_Ico] at hn hn'
    omega
  set U : Ω → S → ℝ := fun ω i => ε i ω
  set W : Ω → T → ℝ := fun ω i => ε i ω
  have hU : Measurable U := Measurable.of_eval fun i => h.meas i
  have hW : Measurable W := Measurable.of_eval fun i => h.meas i
  have hUW : IndepFun U W := h.indep.indepFun_finset S T hST h.meas
  let glue : (S → ℝ) × (T → ℝ) → ℕ → ℝ := fun p n =>
    if hn : n ∈ S then p.1 ⟨n, hn⟩ else if hn : n ∈ T then p.2 ⟨n, hn⟩ else 0
  have hglue : Measurable glue := by
    refine Measurable.of_eval fun n => ?_
    by_cases hn : n ∈ S
    · simp only [glue, hn, dite_eq_left]
      exact (measurable_pi_apply _).comp measurable_fst
    · by_cases hn' : n ∈ T
      · simp only [glue, hn, hn', dite_eq_left, dite_eq_right, not_false_eq_true]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [glue, hn, hn', dite_eq_right, not_false_eq_true]
        exact measurable_const
  have hmap : Measure.map (fun ω => (U ω, W ω)) volume =
      Measure.map (Prod.map U W) ((volume : Measure Ω).prod volume) := by
    rw [hUW.map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable,
      Measure.map_prod_map _ _ hU hW]
  have h1 : ∀ ω, F (fun n => ε n ω) = F (glue (U ω, W ω)) := by
    intro ω
    refine hdep _ _ fun n hn => ?_
    by_cases hn1 : n ∈ S
    · simp [glue, hn1, U]
    · have hn2 : n ∈ T := by
        simp only [S, T, Finset.mem_range, Finset.mem_Ico] at hn1 ⊢
        omega
      simp [glue, hn1, hn2, W]
  have h2 : ∀ ω ω', F (splice N (fun n => ε n ω) (fun n => ε n ω')) =
      F (glue (U ω, W ω')) := by
    intro ω ω'
    refine hdep _ _ fun n hn => ?_
    by_cases hn1 : n < N
    · have : n ∈ S := Finset.mem_range.2 hn1
      simp [glue, this, U, splice, hn1]
    · have hn2 : n ∈ T := by
        simp only [T, Finset.mem_Ico]
        omega
      have hn3 : n ∉ S := by simpa [S] using hn1
      simp [glue, hn3, hn2, W, splice, hn1]
  have hFg : Measurable (fun p => F (glue p)) := hF.comp hglue
  calc ∫ ω, F (fun n => ε n ω) = ∫ ω, F (glue (U ω, W ω)) := integral_congr_ae (.of_forall h1)
    _ = ∫ p, F (glue p) ∂(Measure.map (fun ω => (U ω, W ω)) volume) :=
        (integral_map (hU.prodMk hW).aemeasurable hFg.aestronglyMeasurable).symm
    _ = ∫ q : Ω × Ω, F (glue (Prod.map U W q)) ∂((volume : Measure Ω).prod volume) := by
        rw [hmap, integral_map (hU.prodMap hW).aemeasurable hFg.aestronglyMeasurable]
    _ = ∫ ω, ∫ ω', F (glue (U ω, W ω')) := by
        rw [integral_prod]
        · rfl
        · exact Integrable.of_bound (hFg.comp (hU.prodMap hW)).aestronglyMeasurable C
            (.of_forall fun q => hC _)
    _ = _ := by simp only [h2]

private lemma Signs.integral_eq_zero (h : Signs ε) (n : ℕ) : ∫ ω, ε n ω = 0 := by
  have h1 := (h.neg_law n).integral_eq
  rw [MeasureTheory.integral_neg] at h1
  linarith

/-- A bounded measurable function on a finite measure space is integrable. -/
private lemma integrable_of_bdd {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)

private lemma Signs.int_pow (h : Signs ε) (c : ℕ → ℝ) (I : Finset ℕ) (k : ℕ) :
    Integrable (fun ω => (∑ n ∈ I, ε n ω * c n) ^ k) :=
  integrable_of_bdd ((h.meas_sum c I).pow_const k) (C := (∑ n ∈ I, |c n|) ^ k) fun ω => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_sum_le c I ω) k

/-- A fresh sign is uncorrelated with powers of an earlier linear form. -/
private lemma Signs.cross (h : Signs ε) (c : ℕ → ℝ) {I : Finset ℕ} {m : ℕ} (hm : m ∉ I) (k : ℕ) :
    ∫ ω, ε m ω * (∑ n ∈ I, ε n ω * c n) ^ k = 0 := by
  have h1 : iIndepFun (fun n ω => ε n ω * c n) (volume : Measure Ω) :=
    h.indep.comp (fun n t => t * c n) (fun n => measurable_id.mul_const _)
  have h2 : IndepFun (fun ω => ∑ n ∈ I, ε n ω * c n) (ε m) (volume : Measure Ω) := by
    have h3 : IndepFun (fun a (i : I) => ε i a) (fun a (i : ({m} : Finset ℕ)) => ε i a)
        (volume : Measure Ω) :=
      h.indep.indepFun_finset I {m} (by simpa using hm) h.meas
    have m1 : Measurable (fun u : I → ℝ => ∑ i : I, u i * c i) :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _
    have m2 : Measurable (fun u : ({m} : Finset ℕ) → ℝ => u ⟨m, by simp⟩) :=
      measurable_pi_apply _
    have h4 := h3.comp m1 m2
    have h5 : (fun ω => ∑ n ∈ I, ε n ω * c n) =
        (fun u : I → ℝ => ∑ i : I, u i * c i) ∘ (fun a (i : I) => ε i a) := by
      ext ω
      exact (Finset.sum_coe_sort I fun n => ε n ω * c n).symm
    rw [h5]
    exact h4
  have h6 := h2.symm.comp measurable_id (measurable_id.pow_const k)
  have h3 := h6.integral_fun_mul_eq_mul_integral
    (h.meas m).aestronglyMeasurable ((h.meas_sum c I).pow_const k).aestronglyMeasurable
  simp only [Function.comp_def, id] at h3
  rw [h3, h.integral_eq_zero, zero_mul]

/-- Second and fourth moments of a linear form in independent signs. -/
private lemma Signs.moments (h : Signs ε) (c : ℕ → ℝ) (I : Finset ℕ) :
    ∫ ω, (∑ n ∈ I, ε n ω * c n) ^ 2 = ∑ n ∈ I, c n ^ 2 ∧
      ∫ ω, (∑ n ∈ I, ε n ω * c n) ^ 4 ≤ 3 * (∑ n ∈ I, c n ^ 2) ^ 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert m I hm ih =>
    obtain ⟨ih2, ih4⟩ := ih
    have i1 := (h.int_pow c I 1)
    have i2 := (h.int_pow c I 2)
    have i4 := (h.int_pow c I 4)
    have j : ∀ k, Integrable (fun ω => ε m ω * (∑ n ∈ I, ε n ω * c n) ^ k) := fun k =>
      integrable_of_bdd ((h.meas m).mul ((h.meas_sum c I).pow_const k))
        (C := (∑ n ∈ I, |c n|) ^ k) fun ω => by
          rw [abs_mul, h.sign_abs, one_mul, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_sum_le c I ω) k
    have e2 : ∀ ω, (∑ n ∈ insert m I, ε n ω * c n) ^ 2 = c m ^ 2 +
        (2 * c m * (ε m ω * (∑ n ∈ I, ε n ω * c n) ^ 1) + (∑ n ∈ I, ε n ω * c n) ^ 2) := by
      intro ω
      rw [Finset.sum_insert hm]
      linear_combination c m ^ 2 * h.sign_sq m ω
    have e4 : ∀ ω, (∑ n ∈ insert m I, ε n ω * c n) ^ 4 = c m ^ 4 +
        (6 * c m ^ 2 * (∑ n ∈ I, ε n ω * c n) ^ 2 + ((∑ n ∈ I, ε n ω * c n) ^ 4 +
          (4 * c m ^ 3 * (ε m ω * (∑ n ∈ I, ε n ω * c n) ^ 1) +
            4 * c m * (ε m ω * (∑ n ∈ I, ε n ω * c n) ^ 3)))) := by
      intro ω
      rw [Finset.sum_insert hm]
      have := h.sign_sq m ω
      linear_combination (c m ^ 4 * (ε m ω ^ 2 + 1) + 4 * c m ^ 3 * ε m ω *
        (∑ n ∈ I, ε n ω * c n) + 6 * c m ^ 2 * (∑ n ∈ I, ε n ω * c n) ^ 2) * this
    constructor
    · simp_rw [e2]
      rw [integral_add (integrable_const _) (((j 1).const_mul _).fun_add i2),
        integral_add ((j 1).const_mul _) i2, integral_const_mul, h.cross c hm 1, ih2,
        Finset.sum_insert hm]
      simp
    · simp_rw [e4]
      rw [integral_add (integrable_const _) ((i2.const_mul _).fun_add
          (i4.fun_add (((j 1).const_mul _).fun_add ((j 3).const_mul _)))),
        integral_add (i2.const_mul _)
          (i4.fun_add (((j 1).const_mul _).fun_add ((j 3).const_mul _))),
        integral_add i4 (((j 1).const_mul _).fun_add ((j 3).const_mul _)),
        integral_add ((j 1).const_mul _) ((j 3).const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul, h.cross c hm 1, h.cross c hm 3, ih2,
        Finset.sum_insert hm]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
      nlinarith [sq_nonneg (c m), sq_nonneg (c m ^ 2)]

/-- The circle `ℝ / ℤ` with its normalized Haar measure. -/
private noncomputable abbrev haar : Measure UnitAddCircle := AddCircle.haarAddCircle

/-- Bessel's inequality for a bounded function on the circle and distinct frequencies. -/
private lemma bessel {g : UnitAddCircle → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ θ, ‖g θ‖ ≤ C)
    {φ : ℕ → ℤ} (hφ : Function.Injective φ) (I : Finset ℕ) :
    ∑ n ∈ I, ‖∫ θ, fourier (φ n) θ * g θ ∂haar‖ ^ 2 ≤ ∫ θ, ‖g θ‖ ^ 2 ∂haar := by
  have hL : MemLp g 2 haar := MemLp.of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have h1 := hasSum_sq_fourierCoeff hL.toLp
  have h2 : ∫ θ, ‖hL.toLp g θ‖ ^ 2 ∂haar = ∫ θ, ‖g θ‖ ^ 2 ∂haar := by
    refine integral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with θ hθ
    rw [hθ]
  have h3 : ∀ n : ℤ, fourierCoeff (hL.toLp g) n = ∫ θ, fourier (-n) θ * g θ ∂haar := by
    intro n
    refine integral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with θ hθ
    rw [hθ, smul_eq_mul]
  rw [h2] at h1
  have hinj : Function.Injective (fun n => -φ n) := fun a b hab => hφ (neg_injective hab)
  have h4 := sum_le_hasSum (I.image fun n => -φ n) (fun i _ => by positivity) h1
  rw [Finset.sum_image fun a _ b _ hab => hinj hab] at h4
  simpa only [h3, neg_neg] using h4

/-- The partial sum `∑ eₙ aₙ zⁿ` over `n ∈ I` at the point `z` of the circle with angle `θ`. -/
private noncomputable def blk (a e : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle) : ℂ :=
  ∑ n ∈ I, ((e n * a n : ℝ) : ℂ) * fourier (n : ℤ) θ

private lemma norm_wave (n : ℤ) (θ : UnitAddCircle) : ‖(fourier n θ : ℂ)‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma meas_wave (n : ℤ) : Measurable (fun θ : UnitAddCircle => (fourier n θ : ℂ)) :=
  (fourier n).continuous.measurable

private lemma meas_blk (a : ℕ → ℝ) (I : Finset ℕ) :
    Measurable (fun p : (ℕ → ℝ) × UnitAddCircle => blk a p.1 I p.2) := by
  refine Finset.measurable_sum _ fun n _ => ?_
  have h1 : Measurable (fun p : (ℕ → ℝ) × UnitAddCircle => p.1 n * a n) :=
    ((measurable_pi_apply n).comp measurable_fst).mul_const _
  exact (Complex.measurable_ofReal.comp h1).mul ((meas_wave n).comp measurable_snd)

private lemma re_mul_blk (a e : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle) (u : ℂ) :
    (u * blk a e I θ).re = ∑ n ∈ I, e n * (a n * (u * fourier (n : ℤ) θ).re) := by
  rw [blk, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, mul_assoc]

private lemma norm_blk_le {a e : ℕ → ℝ} (I : Finset ℕ) (he : ∀ n, |e n| = 1)
    (θ : UnitAddCircle) : ‖blk a e I θ‖ ≤ ∑ n ∈ I, |a n| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, he, one_mul]

private lemma norm_sq_split (z : ℂ) :
    ‖z‖ ^ 2 = (1 * z).re ^ 2 + (-Complex.I * z).re ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private lemma blk_neg (a e : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle) :
    blk a (fun n => -e n) I θ = -blk a e I θ := by
  simp [blk, Finset.sum_neg_distrib]

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma Signs.meas_seq (h : Signs ε) : Measurable (fun ω n => ε n ω) :=
  Measurable.of_eval h.meas

/-- Second moment of the projection of a block sum on a direction. -/
private lemma Signs.proj_sq (h : Signs ε) (a : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle)
    (u : ℂ) : ∫ ω, (u * blk a (fun n => ε n ω) I θ).re ^ 2 =
      ∑ n ∈ I, a n ^ 2 * (u * fourier (n : ℤ) θ).re ^ 2 := by
  simp_rw [re_mul_blk]
  rw [(h.moments _ I).1]
  exact Finset.sum_congr rfl fun n _ => by ring

private lemma Signs.int_proj (h : Signs ε) (a : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle)
    (u : ℂ) (k : ℕ) : Integrable (fun ω => (u * blk a (fun n => ε n ω) I θ).re ^ k) := by
  simp_rw [re_mul_blk]
  exact h.int_pow _ I k

private lemma Signs.int_norm_sq (h : Signs ε) (a : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle) :
    Integrable (fun ω => ‖blk a (fun n => ε n ω) I θ‖ ^ 2) := by
  simp_rw [norm_sq_split]
  exact (h.int_proj a I θ 1 2).fun_add (h.int_proj a I θ (-Complex.I) 2)

/-- The mean square of a block sum. -/
private lemma Signs.mean_norm_sq (h : Signs ε) (a : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle) :
    ∫ ω, ‖blk a (fun n => ε n ω) I θ‖ ^ 2 = ∑ n ∈ I, a n ^ 2 := by
  simp_rw [norm_sq_split]
  rw [integral_add (h.int_proj a I θ 1 2) (h.int_proj a I θ (-Complex.I) 2), h.proj_sq,
    h.proj_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_add, ← norm_sq_split, norm_wave]
  ring

private lemma Signs.int_norm_four (h : Signs ε) (a : ℕ → ℝ) (I : Finset ℕ)
    (θ : UnitAddCircle) : Integrable (fun ω => ‖blk a (fun n => ε n ω) I θ‖ ^ 4) := by
  have hm : Measurable (fun ω => ‖blk a (fun n => ε n ω) I θ‖ ^ 4) :=
    (((meas_blk a I).comp (h.meas_seq.prodMk measurable_const)).norm).pow_const 4
  refine integrable_of_bdd hm (C := (∑ n ∈ I, |a n|) ^ 4) fun ω => ?_
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_blk_le I (fun n => h.sign_abs n ω) θ) 4

/-- The mean fourth power of a block sum is at most twelve times the square of its variance. -/
private lemma Signs.mean_norm_four (h : Signs ε) (a : ℕ → ℝ) (I : Finset ℕ) (θ : UnitAddCircle) :
    ∫ ω, ‖blk a (fun n => ε n ω) I θ‖ ^ 4 ≤ 12 * (∑ n ∈ I, a n ^ 2) ^ 2 := by
  have h1 : ∀ u : ℂ, ‖u‖ = 1 → ∫ ω, (u * blk a (fun n => ε n ω) I θ).re ^ 4 ≤
      3 * (∑ n ∈ I, a n ^ 2) ^ 2 := by
    intro u hu
    simp_rw [re_mul_blk]
    refine (h.moments _ I).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun n _ => sq_nonneg _) (Finset.sum_le_sum fun n _ => ?_) 2) (by simp))
    have h2 : |(u * fourier (n : ℤ) θ).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_wave, hu, one_mul]
    have h3 : (u * fourier (n : ℤ) θ).re ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h2
    rw [mul_pow]
    nlinarith [sq_nonneg (a n)]
  have h2 : ∀ ω, ‖blk a (fun n => ε n ω) I θ‖ ^ 4 ≤
      2 * (1 * blk a (fun n => ε n ω) I θ).re ^ 4 +
        2 * (-Complex.I * blk a (fun n => ε n ω) I θ).re ^ 4 := by
    intro ω
    have := norm_sq_split (blk a (fun n => ε n ω) I θ)
    have h4 : ‖blk a (fun n => ε n ω) I θ‖ ^ 4 = (‖blk a (fun n => ε n ω) I θ‖ ^ 2) ^ 2 := by
      ring
    rw [h4, this]
    nlinarith [sq_nonneg ((1 * blk a (fun n => ε n ω) I θ).re ^ 2 -
      (-Complex.I * blk a (fun n => ε n ω) I θ).re ^ 2)]
  have i1 := (h.int_proj a I θ 1 4).const_mul 2
  have i2 := (h.int_proj a I θ (-Complex.I) 4).const_mul 2
  refine (integral_mono (h.int_norm_four a I θ) (i1.fun_add i2) h2).trans ?_
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  have := h1 1 (by simp)
  have := h1 (-Complex.I) (by simp)
  linarith

/-- Symmetrized lower bound for the squared positive part. -/
private lemma pos_sq_symm {q w z : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) :
    2 * (q ^ 2 - 2 * q * w + z ^ 2 / 4 - 3 / 2 * w ^ 2) ≤
      max (q - w - z) 0 ^ 2 + max (q - w + z) 0 ^ 2 := by
  rcases le_total 0 (q - w - z) with h1 | h1 <;> rcases le_total 0 (q - w + z) with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2]
    nlinarith [sq_nonneg z, sq_nonneg w]
  · rw [max_eq_left h1, max_eq_right h2]
    rcases le_total 0 (q - w) with h3 | h3
    · nlinarith [sq_nonneg z, sq_nonneg w, mul_nonneg h3 (by linarith : 0 ≤ -z)]
    · nlinarith [sq_nonneg (z - 2 * (q - w)), sq_nonneg w, mul_nonneg hq hw]
  · rw [max_eq_right h1, max_eq_left h2]
    rcases le_total 0 (q - w) with h3 | h3
    · nlinarith [sq_nonneg z, sq_nonneg w, mul_nonneg h3 (by linarith : 0 ≤ z)]
    · nlinarith [sq_nonneg (z + 2 * (q - w)), sq_nonneg w, mul_nonneg hq hw]
  · rw [max_eq_right h1, max_eq_right h2]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(q - w - z)) (by linarith : 0 ≤ -(q - w + z)),
      mul_nonneg hq hw]

/-- First-order expansion of the squared positive part. -/
private lemma pos_sq_taylor {q w z : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) :
    |max (q - w - z) 0 ^ 2 - q ^ 2 + 2 * q * z| ≤ 2 * q * w + (w + z) ^ 2 := by
  have h0 := mul_nonneg hq hw
  rw [abs_le]
  rcases le_total 0 (q - w - z) with h1 | h1
  · rw [max_eq_left h1]
    constructor <;> nlinarith [sq_nonneg (w + z)]
  · rw [max_eq_right h1]
    constructor <;> nlinarith [sq_nonneg (w + z), sq_nonneg (q - w - z)]

/-- Second-order upper bound for the squared positive part. -/
private lemma pos_sq_upper (t t' : ℝ) :
    max t' 0 ^ 2 ≤ max t 0 ^ 2 + 2 * max t 0 * (t' - t) + (t' - t) ^ 2 := by
  rcases le_total 0 t with h1 | h1 <;> rcases le_total 0 t' with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> nlinarith [sq_nonneg (t' - t), sq_nonneg t']

private lemma norm_add_sq_eq (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (starRingEnd ℂ x * y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Interchange of the averages over the signs and over a set of angles. -/
private lemma swap_avg {K : Ω × UnitAddCircle → ℝ} (hK : Measurable K) {C : ℝ}
    (hC : ∀ p, |K p| ≤ C) (A : Set UnitAddCircle) :
    ∫ ω, (∫ θ in A, K (ω, θ) ∂haar) = ∫ θ in A, (∫ ω, K (ω, θ)) ∂haar :=
  integral_integral_swap (integrable_of_bdd hK hC)

/-- The square of an average is at most the average of the square. -/
private lemma sq_avg_le {g : UnitAddCircle → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ θ, |g θ| ≤ C) : (∫ θ, g θ ∂haar) ^ 2 ≤ ∫ θ, g θ ^ 2 ∂haar := by
  set m := ∫ θ, g θ ∂haar
  have i1 : Integrable g haar := integrable_of_bdd hg hC
  have i3 : Integrable (fun θ => 2 * m * g θ) haar := i1.const_mul _
  have i2 : Integrable (fun θ => g θ ^ 2) haar :=
    integrable_of_bdd (hg.pow_const 2) (C := C ^ 2) fun θ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC θ) 2
  have h1 : 0 ≤ ∫ θ, (g θ - m) ^ 2 ∂haar := integral_nonneg fun θ => sq_nonneg _
  have h2 : ∀ θ, (g θ - m) ^ 2 = g θ ^ 2 - (2 * m * g θ - m ^ 2) := fun θ => by ring
  simp_rw [h2] at h1
  rw [integral_sub i2 (i3.sub' (integrable_const _)),
    integral_sub i3 (integrable_const _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  change 0 ≤ ∫ θ, g θ ^ 2 ∂haar - (2 * m * m - m ^ 2) at h1
  nlinarith

/-- Bessel's inequality for the real parts of the coefficients of a function bounded by one. -/
private lemma bessel_re {g : UnitAddCircle → ℂ} (hg : Measurable g) (h1 : ∀ θ, ‖g θ‖ ≤ 1)
    {A : Set UnitAddCircle} (hA : MeasurableSet A) {φ : ℕ → ℤ} (hφ : Function.Injective φ)
    (I : Finset ℕ) : ∑ n ∈ I, (∫ θ in A, (g θ * fourier (φ n) θ).re ∂haar) ^ 2 ≤ 1 := by
  have hb : ∀ θ, ‖A.indicator g θ‖ ≤ 1 := fun θ => (norm_indicator_le_norm_self _ _).trans (h1 θ)
  have h2 := bessel (hg.indicator hA) hb hφ I
  have h3 : ∫ θ, ‖A.indicator g θ‖ ^ 2 ∂haar ≤ 1 := by
    have h4 : ∫ θ, ‖A.indicator g θ‖ ^ 2 ∂haar ≤ ∫ _, (1 : ℝ) ∂haar := by
      refine integral_mono (integrable_of_bdd (((hg.indicator hA).norm).pow_const 2) (C := 1)
        fun θ => ?_) (integrable_const _) fun θ => pow_le_one₀ (norm_nonneg _) (hb θ)
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (norm_nonneg _) (hb θ)
    simpa using h4
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (h2.trans h3)
  have h5 : ∫ θ in A, (g θ * fourier (φ n) θ).re ∂haar =
      (∫ θ, fourier (φ n) θ * A.indicator g θ ∂haar).re := by
    have h6 : ∀ θ, fourier (φ n) θ * A.indicator g θ =
        A.indicator (fun θ => g θ * fourier (φ n) θ) θ := by
      intro θ
      by_cases hθ : θ ∈ A
      · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ, mul_comm]
      · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, mul_zero]
    simp_rw [h6]
    rw [integral_indicator hA]
    refine integral_re (𝕜 := ℂ) (Integrable.of_bound
      (hg.mul (meas_wave (φ n))).aestronglyMeasurable 1 (.of_forall fun θ => ?_))
    change ‖g θ * fourier (φ n) θ‖ ≤ 1
    rw [norm_mul, norm_wave, mul_one]
    exact h1 θ
  rw [h5, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The weight `∫_A ((r - |x + Y|²)₊)²` of the angles in `A` after adding the block `Y`. -/
private noncomputable def mass (a : ℕ → ℝ) (I : Finset ℕ) (x : UnitAddCircle → ℂ)
    (A : Set UnitAddCircle) (r : ℝ) (e : ℕ → ℝ) : ℝ :=
  ∫ θ in A, max (r - ‖x θ + blk a e I θ‖ ^ 2) 0 ^ 2 ∂haar

section Step

variable {a : ℕ → ℝ} {I : Finset ℕ} {x : UnitAddCircle → ℂ} {A : Set UnitAddCircle} {R R' : ℝ}

private lemma bump_bound {r : ℝ} (hr : r ≤ 1) (z : ℂ) : |max (r - ‖z‖ ^ 2) 0 ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith [sq_nonneg ‖z‖]) zero_le_one)

private lemma meas_bump (hx : Measurable x) (r : ℝ) :
    Measurable (fun p : (ℕ → ℝ) × UnitAddCircle =>
      max (r - ‖x p.2 + blk a p.1 I p.2‖ ^ 2) 0 ^ 2) := by
  have h1 : Measurable (fun p : (ℕ → ℝ) × UnitAddCircle => x p.2 + blk a p.1 I p.2) :=
    (hx.comp measurable_snd).add (meas_blk a I)
  exact ((measurable_const.sub (h1.norm.pow_const 2)).max measurable_const).pow_const 2

private lemma meas_mass (hx : Measurable x) (r : ℝ) : Measurable (mass a I x A r) :=
  ((meas_bump hx r).stronglyMeasurable.integral_prod_right' (ν := haar.restrict A)).measurable

omit a I x A in
private lemma mass_nonneg (a : ℕ → ℝ) (I : Finset ℕ) (x : UnitAddCircle → ℂ)
    (A : Set UnitAddCircle) (r : ℝ) (e : ℕ → ℝ) : 0 ≤ mass a I x A r e :=
  integral_nonneg fun θ => by positivity

private lemma int_bump (hx : Measurable x) {r : ℝ} (hr : r ≤ 1) (e : ℕ → ℝ) :
    Integrable (fun θ => max (r - ‖x θ + blk a e I θ‖ ^ 2) 0 ^ 2) (haar.restrict A) := by
  have h1 := (meas_bump (a := a) (I := I) hx r).comp (measurable_prodMk_left (x := e))
  exact integrable_of_bdd h1 (C := 1) fun θ => bump_bound hr _

private lemma mass_le_one (hx : Measurable x) {r : ℝ} (hr : r ≤ 1) (e : ℕ → ℝ) :
    mass a I x A r e ≤ 1 := by
  have h1 : mass a I x A r e ≤ ∫ _ in A, (1 : ℝ) ∂haar :=
    integral_mono (int_bump hx hr e) (integrable_const _)
      fun θ => (le_abs_self _).trans (bump_bound hr _)
  refine h1.trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact measureReal_le_one

private lemma int_mass (hx : Measurable x) {r : ℝ} (hr : r ≤ 1) {f : Ω → ℕ → ℝ}
    (hf : Measurable f) : Integrable (fun ω => mass a I x A r (f ω)) :=
  integrable_of_bdd ((meas_mass hx r).comp hf) (C := 1) fun ω => by
    rw [abs_of_nonneg (mass_nonneg _ _ _ _ _ _)]
    exact mass_le_one hx hr _

/-- A polynomial minorant of the symmetrized new weight at one angle. -/
private noncomputable def low (R R' : ℝ) (u y : ℂ) : ℝ :=
  (R - ‖u‖ ^ 2) ^ 2 - 2 * (R - ‖u‖ ^ 2) * (R - R' + ‖y‖ ^ 2) +
    (starRingEnd ℂ u * y).re ^ 2 - 3 * (R - R') ^ 2 - 3 * ‖y‖ ^ 4

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma meas_low (h : Signs ε) (hx : Measurable x) (a : ℕ → ℝ) (I : Finset ℕ) (R R' : ℝ) :
    Measurable (fun p : Ω × UnitAddCircle =>
      low R R' (x p.2) (blk a (fun n => ε n p.1) I p.2)) := by
  have hY : Measurable (fun p : Ω × UnitAddCircle => blk a (fun n => ε n p.1) I p.2) := by
    have h1 : Measurable (fun p : Ω × UnitAddCircle => ((fun n => ε n p.1 : ℕ → ℝ), p.2)) :=
      (h.meas_seq.comp measurable_fst).prodMk measurable_snd
    have h2 := (meas_blk a I).comp h1
    exact h2
  have hX : Measurable (fun p : Ω × UnitAddCircle => x p.2) := hx.comp measurable_snd
  have m1 := (measurable_const (a := R)).sub (hX.norm.pow_const 2)
  have m2 : Measurable (fun p : Ω × UnitAddCircle =>
      (starRingEnd ℂ (x p.2) * blk a (fun n => ε n p.1) I p.2).re) :=
    Complex.measurable_re.comp ((Complex.continuous_conj.measurable.comp hX).mul hY)
  exact ((((m1.pow_const 2).sub ((m1.const_mul 2).mul ((measurable_const (a := R - R')).add
    (hY.norm.pow_const 2)))).add (m2.pow_const 2)).sub measurable_const).sub
    ((hY.norm.pow_const 4).const_mul 3)

private lemma low_abs_le {u y : ℂ} (hu : ‖u‖ ^ 2 ≤ R) (hR1 : R ≤ 1) (hle : R' ≤ R)
    (hdrop : R - R' ≤ 1) (hy : ‖y‖ ≤ 1) : |low R R' u y| ≤ 12 := by
  have q0 : 0 ≤ R - ‖u‖ ^ 2 := sub_nonneg.2 hu
  have q1 : R - ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
  have hu1 : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have d0 : 0 ≤ R - R' := sub_nonneg.2 hle
  have y0 := sq_nonneg ‖y‖
  have y1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have y2 : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have y3 : 0 ≤ ‖y‖ ^ 4 := by positivity
  have i0 := sq_nonneg (starRingEnd ℂ u * y).re
  have i1 : (starRingEnd ℂ u * y).re ^ 2 ≤ 1 := by
    rw [← sq_abs]
    refine pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans hy
  have t1 : (R - ‖u‖ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  have t2 := sq_nonneg (R - ‖u‖ ^ 2)
  have t3 : (R - R') ^ 2 ≤ 1 := pow_le_one₀ d0 hdrop
  have t4 := sq_nonneg (R - R')
  have t5 : (R - ‖u‖ ^ 2) * (R - R' + ‖y‖ ^ 2) ≤ 1 * 2 :=
    mul_le_mul q1 (by linarith) (by linarith) (by norm_num)
  have t6 : 0 ≤ (R - ‖u‖ ^ 2) * (R - R' + ‖y‖ ^ 2) := mul_nonneg q0 (by linarith)
  rw [low, abs_le]
  constructor <;> linarith

private lemma two_low_le {u : ℂ} (y : ℂ) (hu : ‖u‖ ^ 2 ≤ R) (hle : R' ≤ R) :
    2 * low R R' u y ≤ max (R' - ‖u + y‖ ^ 2) 0 ^ 2 + max (R' - ‖u + -y‖ ^ 2) 0 ^ 2 := by
  have q0 : 0 ≤ R - ‖u‖ ^ 2 := sub_nonneg.2 hu
  have w0 : 0 ≤ R - R' + ‖y‖ ^ 2 := by
    have := sub_nonneg.2 hle
    positivity
  have h1 := pos_sq_symm (z := 2 * (starRingEnd ℂ u * y).re) q0 w0
  have e1 : R' - ‖u + y‖ ^ 2 = R - ‖u‖ ^ 2 - (R - R' + ‖y‖ ^ 2) -
      2 * (starRingEnd ℂ u * y).re := by
    rw [norm_add_sq_eq]
    ring
  have e2 : R' - ‖u + -y‖ ^ 2 = R - ‖u‖ ^ 2 - (R - R' + ‖y‖ ^ 2) +
      2 * (starRingEnd ℂ u * y).re := by
    rw [norm_add_sq_eq, norm_neg, mul_neg, Complex.neg_re]
    ring
  rw [e1, e2]
  refine le_trans ?_ h1
  rw [low]
  nlinarith [sq_nonneg (R - R' - ‖y‖ ^ 2)]

/-- The mean of the polynomial minorant, with its oscillating part displayed. -/
private lemma Signs.mean_low (h : Signs ε) (θ : UnitAddCircle) {u : ℂ} (hu : ‖u‖ ^ 2 ≤ R)
    (hR0 : 0 < R) (hle : R' ≤ R) (hdrop : R - R' ≤ ∑ n ∈ I, a n ^ 2)
    (hV : 156 * ∑ n ∈ I, a n ^ 2 ≤ R) {ρ : ℝ} (hρ : 81 * ∑ n ∈ I, a n ^ 2 ≤ 4 * ρ * R) :
    (1 - ρ) * (R - ‖u‖ ^ 2) ^ 2 + 1 / 2 * ∑ n ∈ I, a n ^ 2 *
      (starRingEnd ℂ u ^ 2 * fourier (2 * (n : ℤ)) θ).re ≤
        ∫ ω, low R R' u (blk a (fun n => ε n ω) I θ) := by
  have hV0 : 0 ≤ ∑ n ∈ I, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have q0 : 0 ≤ R - ‖u‖ ^ 2 := sub_nonneg.2 hu
  have d0 : 0 ≤ R - R' := sub_nonneg.2 hle
  have j1 := (h.int_norm_sq a I θ).const_mul (2 * (R - ‖u‖ ^ 2))
  have j2 := h.int_proj a I θ (starRingEnd ℂ u) 2
  have j4 := (h.int_norm_four a I θ).const_mul 3
  have e1 : ∀ ω, low R R' u (blk a (fun n => ε n ω) I θ) =
      ((R - ‖u‖ ^ 2) ^ 2 - 2 * (R - ‖u‖ ^ 2) * (R - R') - 3 * (R - R') ^ 2) +
        ((starRingEnd ℂ u * blk a (fun n => ε n ω) I θ).re ^ 2 -
          (2 * (R - ‖u‖ ^ 2) * ‖blk a (fun n => ε n ω) I θ‖ ^ 2 +
            3 * ‖blk a (fun n => ε n ω) I θ‖ ^ 4)) := by
    intro ω
    rw [low]
    ring
  have e2 : ∑ n ∈ I, a n ^ 2 * (starRingEnd ℂ u * fourier (n : ℤ) θ).re ^ 2 =
      1 / 2 * ((∑ n ∈ I, a n ^ 2) * ‖u‖ ^ 2) + 1 / 2 * ∑ n ∈ I, a n ^ 2 *
        (starRingEnd ℂ u ^ 2 * fourier (2 * (n : ℤ)) θ).re := by
    rw [Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e3 : ∀ v : ℂ, v.re ^ 2 = 1 / 2 * (‖v‖ ^ 2 + (v ^ 2).re) := by
      intro v
      rw [Complex.sq_norm, Complex.normSq_apply, sq v, Complex.mul_re]
      ring
    rw [e3, norm_mul, norm_wave, RCLike.norm_conj, mul_one, mul_pow, two_mul, fourier_add,
      ← sq (fourier (n : ℤ) θ : ℂ)]
    ring
  simp_rw [e1]
  rw [integral_add (integrable_const _) (j2.sub' (j1.fun_add j4)),
    integral_sub j2 (j1.fun_add j4), integral_add j1 j4, integral_const_mul, integral_const_mul,
    h.proj_sq, h.mean_norm_sq, e2, integral_const, probReal_univ, one_smul]
  have h4 := h.mean_norm_four a I θ
  generalize ∑ n ∈ I, a n ^ 2 = V at *
  generalize ∑ n ∈ I, a n ^ 2 * (starRingEnd ℂ u ^ 2 * fourier (2 * (n : ℤ)) θ).re = W
  generalize ∫ ω, ‖blk a (fun n => ε n ω) I θ‖ ^ 4 = F at *
  obtain ⟨q, hq⟩ : ∃ q, q = R - ‖u‖ ^ 2 := ⟨_, rfl⟩
  have e4 : ‖u‖ ^ 2 = R - q := by linarith
  rw [← hq] at q0 ⊢
  rw [e4]
  have k1 : q * (R - R') ≤ q * V := mul_le_mul_of_nonneg_left hdrop q0
  have k2 : (R - R') ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ d0 hdrop 2
  have k3 : 156 * V * V ≤ R * V := mul_le_mul_of_nonneg_right hV hV0
  have k4 : 9 / 2 * q * V ≤ R * V / 4 + ρ * q ^ 2 := by
    have k5 : 81 * V * q ^ 2 ≤ 4 * ρ * R * q ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg q)
    have k6 : 0 ≤ V * (R - 9 * q) ^ 2 := by positivity
    have k7 : R * (9 / 2 * q * V) ≤ R * (R * V / 4 + ρ * q ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left k7 hR0
  nlinarith

/-- The oscillating part of the mean is negligible after integrating over the angles. -/
private lemma osc_lower (hx : Measurable x) (hA : MeasurableSet A) (hx1 : ∀ θ, ‖x θ‖ ≤ 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ4 : ∑ n ∈ I, a n ^ 4 ≤ 4 * κ ^ 2) :
    -(2 * κ) ≤ ∑ n ∈ I, a n ^ 2 *
      ∫ θ in A, (starRingEnd ℂ (x θ) ^ 2 * fourier (2 * (n : ℤ)) θ).re ∂haar := by
  have hcx : Measurable (fun θ => starRingEnd ℂ (x θ)) :=
    Complex.continuous_conj.measurable.comp hx
  set c : ℕ → ℝ := fun n =>
    ∫ θ in A, (starRingEnd ℂ (x θ) ^ 2 * fourier (2 * (n : ℤ)) θ).re ∂haar with hc
  have hc2 : ∑ n ∈ I, c n ^ 2 ≤ 1 := by
    refine bessel_re (φ := fun n => 2 * (n : ℤ)) (hcx.pow_const 2) (fun θ => ?_) hA
      (fun m n hmn => ?_) I
    · rw [norm_pow, RCLike.norm_conj]
      exact pow_le_one₀ (norm_nonneg _) (hx1 θ)
    · have : 2 * (m : ℤ) = 2 * (n : ℤ) := hmn
      omega
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => a n ^ 2) c
  have h2 : ∑ n ∈ I, (a n ^ 2) ^ 2 = ∑ n ∈ I, a n ^ 4 :=
    Finset.sum_congr rfl fun n _ => by ring
  have h3 : 0 ≤ ∑ n ∈ I, a n ^ 4 := Finset.sum_nonneg fun n _ => by positivity
  rw [h2] at h1
  have h4 : (∑ n ∈ I, a n ^ 2 * c n) ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith
  exact (abs_le.1 (abs_le_of_sq_le_sq h4 (by positivity))).1

private lemma int_quad (hx : Measurable x) (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR1 : R ≤ 1) :
    Integrable (fun θ => (R - ‖x θ‖ ^ 2) ^ 2) (haar.restrict A) := by
  refine integrable_of_bdd ((measurable_const.sub (hx.norm.pow_const 2)).pow_const 2) (C := 1)
    fun θ => ?_
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (sub_nonneg.2 (hxR θ)) (by nlinarith [sq_nonneg ‖x θ‖])

/-- Integrated form of the symmetrized lower bound for one realization of the signs. -/
private lemma two_low_integral_le (hx : Measurable x) (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hle : R' ≤ R)
    (hR1 : R' ≤ 1) (e : ℕ → ℝ)
    (hi : Integrable (fun θ => low R R' (x θ) (blk a e I θ)) (haar.restrict A)) :
    2 * ∫ θ in A, low R R' (x θ) (blk a e I θ) ∂haar ≤
      mass a I x A R' e + mass a I x A R' (fun n => -e n) := by
  have i1 := int_bump (a := a) (I := I) (A := A) hx hR1 e
  have i2 := int_bump (a := a) (I := I) (A := A) hx hR1 (fun n => -e n)
  have h1 : ∫ θ in A, 2 * low R R' (x θ) (blk a e I θ) ∂haar ≤
      ∫ θ in A, (max (R' - ‖x θ + blk a e I θ‖ ^ 2) 0 ^ 2 +
        max (R' - ‖x θ + blk a (fun n => -e n) I θ‖ ^ 2) 0 ^ 2) ∂haar := by
    refine integral_mono (hi.const_mul 2) (i1.fun_add i2) fun θ => ?_
    have h2 := two_low_le (R' := R') (blk a e I θ) (hxR θ) hle
    rw [← blk_neg] at h2
    exact h2
  rw [integral_const_mul, integral_add i1 i2] at h1
  exact h1

/-- The averaged weight after a block is at least `1 - ρ` times the old weight, up to `κ`. -/
private lemma Signs.mean_mass_ge (h : Signs ε) (hx : Measurable x) (hA : MeasurableSet A)
    (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR0 : 0 < R) (hR1 : R ≤ 1) (hle : R' ≤ R)
    (hdrop : R - R' ≤ ∑ n ∈ I, a n ^ 2) (hB : ∑ n ∈ I, |a n| ≤ 1)
    (hV : 156 * ∑ n ∈ I, a n ^ 2 ≤ R) {ρ κ : ℝ} (hρ : 81 * ∑ n ∈ I, a n ^ 2 ≤ 4 * ρ * R)
    (hκ : 0 ≤ κ) (hκ4 : ∑ n ∈ I, a n ^ 4 ≤ 4 * κ ^ 2) :
    (1 - ρ) * (∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar) - κ ≤
      ∫ ω, mass a I x A R' (fun n => ε n ω) := by
  have hV0 : 0 ≤ ∑ n ∈ I, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hx1 : ∀ θ, ‖x θ‖ ≤ 1 := fun θ => by
    have := hxR θ
    nlinarith [norm_nonneg (x θ)]
  have hcx : Measurable (fun θ => starRingEnd ℂ (x θ)) :=
    Complex.continuous_conj.measurable.comp hx
  have hR'1 : R' ≤ 1 := hle.trans hR1
  have hLm := meas_low h hx a I R R'
  have hLb : ∀ p : Ω × UnitAddCircle, |low R R' (x p.2) (blk a (fun n => ε n p.1) I p.2)| ≤ 12 :=
    fun p => low_abs_le (hxR _) hR1 hle (by linarith)
      ((norm_blk_le I (fun n => h.sign_abs n _) _).trans hB)
  have iw : ∀ n : ℕ, Integrable (fun θ => a n ^ 2 *
      (starRingEnd ℂ (x θ) ^ 2 * fourier (2 * (n : ℤ)) θ).re) (haar.restrict A) := by
    intro n
    refine Integrable.const_mul (integrable_of_bdd
      (Complex.measurable_re.comp ((hcx.pow_const 2).mul (meas_wave _)))
      (C := 1) fun θ => (Complex.abs_re_le_norm _).trans ?_) _
    change ‖starRingEnd ℂ (x θ) ^ 2 * fourier (2 * (n : ℤ)) θ‖ ≤ 1
    rw [norm_mul, norm_wave, mul_one, norm_pow, RCLike.norm_conj]
    exact pow_le_one₀ (norm_nonneg _) (hx1 θ)
  have iq := (int_quad (A := A) hx hxR hR1).const_mul (1 - ρ)
  have isum := (integrable_finsetSum I fun n _ => iw n).const_mul (1 / 2)
  have hprod := integrable_of_bdd (ν := (volume : Measure Ω).prod (haar.restrict A)) hLm hLb
  have hlow : (1 - ρ) * (∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar) - κ ≤
      ∫ θ in A, (∫ ω, low R R' (x θ) (blk a (fun n => ε n ω) I θ)) ∂haar := by
    refine le_trans ?_ (integral_mono (iq.fun_add isum) hprod.integral_prod_right
      fun θ => h.mean_low θ (hxR θ) hR0 hle hdrop hV hρ)
    rw [integral_add iq isum, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun n _ => iw n]
    simp_rw [integral_const_mul]
    linarith [osc_lower hx hA hx1 hκ hκ4]
  rw [← swap_avg hLm hLb] at hlow
  have im := int_mass (a := a) (I := I) (A := A) hx hR'1 h.meas_seq
  have im' := int_mass (a := a) (I := I) (A := A) hx hR'1
    (Measurable.of_eval fun n => (h.meas n).neg : Measurable (fun ω n => -ε n ω))
  have hsum : 2 * ∫ ω, (∫ θ in A, low R R' (x θ) (blk a (fun n => ε n ω) I θ) ∂haar) ≤
      ∫ ω, (mass a I x A R' (fun n => ε n ω) + mass a I x A R' (fun n => -ε n ω)) := by
    rw [← integral_const_mul]
    refine integral_mono (hprod.integral_prod_left.const_mul 2) (im.fun_add im') fun ω => ?_
    have m1 := hLm.comp (measurable_prodMk_left (x := ω))
    have i1 := integrable_of_bdd (ν := haar.restrict A) m1 fun θ => hLb (ω, θ)
    exact two_low_integral_le hx hxR hle hR'1 (fun n => ε n ω) i1
  rw [integral_add im im', h.integral_neg (meas_mass hx R')] at hsum
  linarith

/-- Pointwise first-order expansion of the new weight. -/
private lemma bump_taylor {u : ℂ} (y : ℂ) (hu : ‖u‖ ^ 2 ≤ R) (hR1 : R ≤ 1) (hle : R' ≤ R)
    (hdrop : R - R' ≤ 1) (hy : ‖y‖ ≤ 1) :
    |max (R' - ‖u + y‖ ^ 2) 0 ^ 2 - (R - ‖u‖ ^ 2) ^ 2 +
      4 * ((((R - ‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u) * y).re| ≤
        6 * (R - R') + 14 * ‖y‖ ^ 2 := by
  have q0 : 0 ≤ R - ‖u‖ ^ 2 := sub_nonneg.2 hu
  have q1 : R - ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
  have d0 : 0 ≤ R - R' := sub_nonneg.2 hle
  have y0 := sq_nonneg ‖y‖
  have y1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have h1 := pos_sq_taylor (z := 2 * (starRingEnd ℂ u * y).re) q0
    (by positivity : 0 ≤ R - R' + ‖y‖ ^ 2)
  have e1 : R' - ‖u + y‖ ^ 2 = R - ‖u‖ ^ 2 - (R - R' + ‖y‖ ^ 2) -
      2 * (starRingEnd ℂ u * y).re := by
    rw [norm_add_sq_eq]
    ring
  have hip : (starRingEnd ℂ u * y).re ^ 2 ≤ ‖y‖ ^ 2 := by
    have h2 : |(starRingEnd ℂ u * y).re| ≤ ‖y‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg u])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [e1, mul_assoc ((R - ‖u‖ ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]
  have e2 : 4 * ((R - ‖u‖ ^ 2) * (starRingEnd ℂ u * y).re) =
      2 * (R - ‖u‖ ^ 2) * (2 * (starRingEnd ℂ u * y).re) := by ring
  rw [e2]
  refine h1.trans ?_
  generalize (starRingEnd ℂ u * y).re = t at *
  obtain ⟨w, hw⟩ : ∃ w, w = R - R' + ‖y‖ ^ 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have w2 : w ≤ 2 := by linarith
  rw [← hw]
  have k1 : (R - ‖u‖ ^ 2) * w ≤ 1 * w := mul_le_mul_of_nonneg_right q1 w0
  have k2 : w * w ≤ 2 * w := mul_le_mul_of_nonneg_right w2 w0
  nlinarith [sq_nonneg (w - 2 * t)]

private lemma meas_grad (hx : Measurable x) :
    Measurable (fun θ => ((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) :=
  (Complex.measurable_ofReal.comp (measurable_const.sub (hx.norm.pow_const 2))).mul
    (Complex.continuous_conj.measurable.comp hx)

private lemma norm_grad_le {u : ℂ} (hu : ‖u‖ ^ 2 ≤ R) (hR1 : R ≤ 1) :
    ‖((R - ‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u‖ ≤ 1 := by
  rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hu)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [sq_nonneg ‖u‖])).trans
    (by nlinarith [norm_nonneg u])

private lemma int_grad (hx : Measurable x) (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR1 : R ≤ 1) (n : ℤ) :
    Integrable (fun θ => ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) *
      fourier n θ).re) (haar.restrict A) := by
  have h1 := Complex.measurable_re.comp ((meas_grad (R := R) hx).mul (meas_wave n))
  refine integrable_of_bdd h1 (C := 1) fun θ => (Complex.abs_re_le_norm _).trans ?_
  change ‖(((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * fourier n θ‖ ≤ 1
  rw [norm_mul, norm_wave, mul_one]
  exact norm_grad_le (hxR θ) hR1

/-- The linear part of the change of weight is a linear form in the signs. -/
private lemma integral_linear (hx : Measurable x) (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR1 : R ≤ 1)
    (e : ℕ → ℝ) :
    Integrable (fun θ => ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) *
      blk a e I θ).re) (haar.restrict A) ∧
    ∫ θ in A, ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * blk a e I θ).re ∂haar =
      ∑ n ∈ I, e n * (a n * ∫ θ in A,
        ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * fourier (n : ℤ) θ).re ∂haar) := by
  have h1 : ∀ n ∈ I, Integrable (fun θ => e n * (a n *
      ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * fourier (n : ℤ) θ).re))
      (haar.restrict A) := fun n _ => ((int_grad hx hxR hR1 n).const_mul _).const_mul _
  simp_rw [re_mul_blk]
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  rw [integral_finsetSum _ h1]
  simp_rw [integral_const_mul]

/-- For one sign realization, the squared weight change is bounded by the square of a linear form
in the signs, `(R - R') ^ 2`, and the fourth power of the block. -/
private lemma mass_dev_le (hx : Measurable x) (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR1 : R ≤ 1)
    (hle : R' ≤ R) (hdrop : R - R' ≤ 1) (e : ℕ → ℝ) (he : ∀ θ, ‖blk a e I θ‖ ≤ 1) :
    (mass a I x A R' e - ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar) ^ 2 ≤
      32 * (∑ n ∈ I, e n * (a n * ∫ θ in A,
        ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * fourier (n : ℤ) θ).re ∂haar)) ^ 2 +
      2 * ∫ θ, (72 * (R - R') ^ 2 + 392 * ‖blk a e I θ‖ ^ 4) ∂haar := by
  obtain ⟨l1, l2⟩ := integral_linear (A := A) (a := a) (I := I) hx hxR hR1 e
  rw [← l2]
  have d0 : 0 ≤ R - R' := sub_nonneg.2 hle
  have i1 := int_bump (a := a) (I := I) (A := A) hx (hle.trans hR1) e
  have i2 := int_quad (A := A) hx hxR hR1
  have mY : Measurable (fun θ => blk a e I θ) := by
    have h1 := (meas_blk a I).comp (measurable_prodMk_left (x := e))
    exact h1
  have hY2 : ∀ θ, ‖blk a e I θ‖ ^ 2 ≤ 1 := fun θ => pow_le_one₀ (norm_nonneg _) (he θ)
  have mS : Measurable (fun θ => 6 * (R - R') + 14 * ‖blk a e I θ‖ ^ 2) :=
    measurable_const.add ((mY.norm.pow_const 2).const_mul 14)
  have bS : ∀ θ, |6 * (R - R') + 14 * ‖blk a e I θ‖ ^ 2| ≤ 20 := fun θ => by
    rw [abs_of_nonneg (by positivity)]
    linarith [hY2 θ]
  have iS : Integrable (fun θ => 6 * (R - R') + 14 * ‖blk a e I θ‖ ^ 2) haar :=
    integrable_of_bdd mS bS
  have iS2 : Integrable (fun θ => (6 * (R - R') + 14 * ‖blk a e I θ‖ ^ 2) ^ 2) haar :=
    integrable_of_bdd (mS.pow_const 2) (C := 20 ^ 2) fun θ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (bS θ) 2
  have iW : Integrable (fun θ => 72 * (R - R') ^ 2 + 392 * ‖blk a e I θ‖ ^ 4) haar := by
    refine integrable_of_bdd (measurable_const.add ((mY.norm.pow_const 4).const_mul 392))
      (C := 72 + 392) fun θ => ?_
    have h1 : ‖blk a e I θ‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (he θ)
    have h2 : (R - R') ^ 2 ≤ 1 := pow_le_one₀ d0 hdrop
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hT : |mass a I x A R' e - ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar + 4 * ∫ θ in A,
      ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * blk a e I θ).re ∂haar| ≤
        ∫ θ, (6 * (R - R') + 14 * ‖blk a e I θ‖ ^ 2) ∂haar := by
    rw [mass, ← integral_sub i1 i2, ← integral_const_mul, ← integral_add (i1.sub' i2)
      (l1.const_mul 4)]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (((i1.sub' i2).fun_add (l1.const_mul 4)).abs) iS.restrict fun θ =>
      bump_taylor _ (hxR θ) hR1 hle hdrop (he θ)).trans ?_
    exact setIntegral_le_integral iS (.of_forall fun θ => by positivity)
  have hS := sq_avg_le mS bS
  have hW : ∫ θ, (6 * (R - R') + 14 * ‖blk a e I θ‖ ^ 2) ^ 2 ∂haar ≤
      ∫ θ, (72 * (R - R') ^ 2 + 392 * ‖blk a e I θ‖ ^ 4) ∂haar :=
    integral_mono iS2 iW fun θ => by
      nlinarith [sq_nonneg (6 * (R - R') - 14 * ‖blk a e I θ‖ ^ 2)]
  have hT2 := pow_le_pow_left₀ (abs_nonneg _) hT 2
  rw [sq_abs] at hT2
  generalize mass a I x A R' e = m at *
  generalize ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar = Φ at *
  generalize ∫ θ in A,
    ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * blk a e I θ).re ∂haar = l at *
  nlinarith [sq_nonneg (m - Φ + 8 * l)]

/-- The mean square change of the weight over a block. -/
private lemma Signs.mass_sq_dev (h : Signs ε) (hx : Measurable x) (hA : MeasurableSet A)
    (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR1 : R ≤ 1) (hle : R' ≤ R)
    (hdrop : R - R' ≤ ∑ n ∈ I, a n ^ 2) (hB : ∑ n ∈ I, |a n| ≤ 1)
    (hV1 : ∑ n ∈ I, a n ^ 2 ≤ 1) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ n ∈ I, a n ^ 2 ≤ μ) :
    ∫ ω, (mass a I x A R' (fun n => ε n ω) - ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar) ^ 2 ≤
      32 * μ + 9552 * (∑ n ∈ I, a n ^ 2) ^ 2 := by
  have hY : ∀ ω θ, ‖blk a (fun n => ε n ω) I θ‖ ≤ 1 := fun ω θ =>
    (norm_blk_le I (fun n => h.sign_abs n ω) θ).trans hB
  have d0 : 0 ≤ R - R' := sub_nonneg.2 hle
  set c : ℕ → ℝ := fun n => ∫ θ in A,
    ((((R - ‖x θ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x θ)) * fourier (n : ℤ) θ).re ∂haar with hc
  have hc2 : ∑ n ∈ I, c n ^ 2 ≤ 1 :=
    bessel_re (φ := fun n => (n : ℤ)) (meas_grad hx) (fun θ => norm_grad_le (hxR θ) hR1) hA
      Nat.cast_injective I
  have mK : Measurable (fun p : Ω × UnitAddCircle =>
      72 * (R - R') ^ 2 + 392 * ‖blk a (fun n => ε n p.1) I p.2‖ ^ 4) := by
    have h1 : Measurable (fun p : Ω × UnitAddCircle => ((fun n => ε n p.1 : ℕ → ℝ), p.2)) :=
      (h.meas_seq.comp measurable_fst).prodMk measurable_snd
    have h2 := (meas_blk a I).comp h1
    exact measurable_const.add ((h2.norm.pow_const 4).const_mul 392)
  have bK : ∀ p : Ω × UnitAddCircle,
      |72 * (R - R') ^ 2 + 392 * ‖blk a (fun n => ε n p.1) I p.2‖ ^ 4| ≤ 464 := fun p => by
    have h1 : ‖blk a (fun n => ε n p.1) I p.2‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hY _ _)
    have h2 : (R - R') ^ 2 ≤ 1 := pow_le_one₀ d0 (hdrop.trans hV1)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have iK := integrable_of_bdd (ν := (volume : Measure Ω).prod haar) mK bK
  have iΛ := (h.int_pow (fun n => a n * c n) I 2).const_mul 32
  have iW := iK.integral_prod_left.const_mul 2
  have im : Integrable (fun ω => (mass a I x A R' (fun n => ε n ω) -
      ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar) ^ 2) := by
    have h1 := (((meas_mass (a := a) (I := I) (A := A) hx R').comp h.meas_seq).sub_const
      (∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar)).pow_const 2
    refine integrable_of_bdd h1 (C := (1 + |∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar|) ^ 2) fun ω => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left ?_ _)) 2
    change |mass a I x A R' (fun n => ε n ω)| ≤ 1
    rw [abs_of_nonneg (mass_nonneg _ _ _ _ _ _)]
    exact mass_le_one hx (hle.trans hR1) _
  refine (integral_mono im (iΛ.fun_add iW) fun ω =>
    mass_dev_le hx hxR hR1 hle (hdrop.trans hV1) (fun n => ε n ω) (hY ω)).trans ?_
  rw [integral_add iΛ iW, integral_const_mul, integral_const_mul, (h.moments _ I).1]
  have h1 : ∑ n ∈ I, (a n * c n) ^ 2 ≤ μ := by
    calc ∑ n ∈ I, (a n * c n) ^ 2 ≤ ∑ n ∈ I, μ * c n ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hμ n hn) (sq_nonneg _)
      _ = μ * ∑ n ∈ I, c n ^ 2 := by rw [Finset.mul_sum]
      _ ≤ μ := mul_le_of_le_one_right hμ0 hc2
  have h2 := swap_avg mK bK Set.univ
  simp only [Measure.restrict_univ] at h2
  have h3 : ∫ θ, (∫ ω, (72 * (R - R') ^ 2 + 392 * ‖blk a (fun n => ε n ω) I θ‖ ^ 4)) ∂haar ≤
      ∫ _, 4776 * (∑ n ∈ I, a n ^ 2) ^ 2 ∂haar := by
    refine integral_mono iK.integral_prod_right (integrable_const _) fun θ => ?_
    change ∫ ω, (72 * (R - R') ^ 2 + 392 * ‖blk a (fun n => ε n ω) I θ‖ ^ 4) ≤
      4776 * (∑ n ∈ I, a n ^ 2) ^ 2
    rw [integral_add (integrable_const _) ((h.int_norm_four a I θ).const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have h4 := h.mean_norm_four a I θ
    have h5 := pow_le_pow_left₀ d0 hdrop 2
    linarith
  rw [integral_const, probReal_univ, one_smul] at h3
  rw [h2]
  linarith

/-- One block increases the mean potential `((1 - U Φ)₊)²` by at most a small error. -/
private lemma Signs.step (h : Signs ε) (hx : Measurable x) (hA : MeasurableSet A)
    (hxR : ∀ θ, ‖x θ‖ ^ 2 ≤ R) (hR0 : 0 < R) (hR1 : R ≤ 1) (hle : R' ≤ R)
    (hdrop : R - R' ≤ ∑ n ∈ I, a n ^ 2) (hB : ∑ n ∈ I, |a n| ≤ 1)
    (hV : 156 * ∑ n ∈ I, a n ^ 2 ≤ R) {ρ κ μ : ℝ} (hρ : 81 * ∑ n ∈ I, a n ^ 2 ≤ 4 * ρ * R)
    (hκ : 0 ≤ κ) (hκ4 : ∑ n ∈ I, a n ^ 4 ≤ 4 * κ ^ 2) (hμ0 : 0 ≤ μ)
    (hμ : ∀ n ∈ I, a n ^ 2 ≤ μ) {U U' : ℝ} (hU : 0 ≤ U) (hU' : 0 ≤ U')
    (hUU : U ≤ (1 - ρ) * U') :
    ∫ ω, max (1 - U' * mass a I x A R' (fun n => ε n ω)) 0 ^ 2 ≤
      max (1 - U * ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar) 0 ^ 2 + (2 * U' * κ +
        2 * U' ^ 2 * (32 * μ + 9552 * (∑ n ∈ I, a n ^ 2) ^ 2) + 2 * (U' - U) ^ 2) := by
  have hV0 : 0 ≤ ∑ n ∈ I, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have b1 := h.mean_mass_ge hx hA hxR hR0 hR1 hle hdrop hB hV hρ hκ hκ4
  have b2 := h.mass_sq_dev hx hA hxR hR1 hle hdrop hB (by linarith) hμ0 hμ
  have hR'1 := hle.trans hR1
  have im := int_mass (a := a) (I := I) (A := A) hx hR'1 h.meas_seq
  have mm := (meas_mass (a := a) (I := I) (A := A) hx R').comp h.meas_seq
  have hm0 : ∀ ω, 0 ≤ mass a I x A R' (fun n => ε n ω) := fun ω => mass_nonneg _ _ _ _ _ _
  have hm1 : ∀ ω, mass a I x A R' (fun n => ε n ω) ≤ 1 := fun ω => mass_le_one hx hR'1 _
  have hΦ0 : 0 ≤ ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar := integral_nonneg fun θ => sq_nonneg _
  have hΦ1 : ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar ≤ 1 := by
    have h1 := integral_mono (int_quad (A := A) hx hxR hR1) (integrable_const (1 : ℝ))
      fun θ => pow_le_one₀ (sub_nonneg.2 (hxR θ)) (by nlinarith [sq_nonneg ‖x θ‖])
    refine h1.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_le_one
  generalize ∫ θ in A, (R - ‖x θ‖ ^ 2) ^ 2 ∂haar = Φ at *
  have im2 : Integrable (fun ω => (mass a I x A R' (fun n => ε n ω) - Φ) ^ 2) := by
    refine integrable_of_bdd ((mm.sub_const Φ).pow_const 2) (C := 1) fun ω => ?_
    rw [abs_pow]
    refine pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hm0 ω, hm1 ω]
  set M : ℝ := max (1 - U * Φ) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM1 : M ≤ 1 := max_le (by nlinarith) zero_le_one
  have hpt : ∀ ω, max (1 - U' * mass a I x A R' (fun n => ε n ω)) 0 ^ 2 ≤
      (M ^ 2 + 2 * M * (U * Φ) + 2 * (U' - U) ^ 2) +
        (2 * U' ^ 2 * (mass a I x A R' (fun n => ε n ω) - Φ) ^ 2 -
          2 * M * U' * mass a I x A R' (fun n => ε n ω)) := by
    intro ω
    have h1 := pos_sq_upper (1 - U * Φ) (1 - U' * mass a I x A R' (fun n => ε n ω))
    rw [← hM] at h1
    generalize mass a I x A R' (fun n => ε n ω) = m at *
    have h2 : (1 - U' * m - (1 - U * Φ)) ^ 2 ≤
        2 * U' ^ 2 * (m - Φ) ^ 2 + 2 * (U' - U) ^ 2 * Φ ^ 2 := by
      nlinarith [sq_nonneg (U' * (m - Φ) - (U' - U) * Φ)]
    have h3 : (U' - U) ^ 2 * Φ ^ 2 ≤ (U' - U) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hΦ0 hΦ1)
    nlinarith
  have il : Integrable (fun ω => max (1 - U' * mass a I x A R' (fun n => ε n ω)) 0 ^ 2) := by
    refine integrable_of_bdd (((measurable_const.sub (mm.const_mul U')).max
      measurable_const).pow_const 2) (C := 1) fun ω => ?_
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith [hm0 ω]) zero_le_one)
  have i1 := im2.const_mul (2 * U' ^ 2)
  have i2 := im.const_mul (2 * M * U')
  refine (integral_mono il ((integrable_const _).fun_add (i1.sub' i2)) hpt).trans ?_
  rw [integral_add (integrable_const _) (i1.sub' i2), integral_sub i1 i2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  generalize ∫ ω, mass a I x A R' (fun n => ε n ω) = E1 at *
  generalize ∫ ω, (mass a I x A R' (fun n => ε n ω) - Φ) ^ 2 = E2 at *
  have k1 : 2 * U' ^ 2 * E2 ≤ 2 * U' ^ 2 * (32 * μ + 9552 * (∑ n ∈ I, a n ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left b2 (by positivity)
  have k2 : U * Φ ≤ U' * E1 + U' * κ := by
    have h1 := mul_le_mul_of_nonneg_left b1 hU'
    have h2 := mul_le_mul_of_nonneg_right hUU hΦ0
    nlinarith
  have k3 : M * (U * Φ) ≤ M * (U' * E1 + U' * κ) := mul_le_mul_of_nonneg_left k2 hM0
  have k4 : M * (U' * κ) ≤ U' * κ := mul_le_of_le_one_left (mul_nonneg hU' hκ) hM1
  nlinarith

end Step

/-- The integers `n` with `s² ≤ n < (s + 1)²`. -/
private def sqBlock (s : ℕ) : Finset ℕ := Finset.Ico (s ^ 2) ((s + 1) ^ 2)

/-- The partial sum over `s₀² ≤ n < s²`. -/
private noncomputable def walk (a : ℕ → ℝ) (s₀ s : ℕ) (e : ℕ → ℝ) (θ : UnitAddCircle) : ℂ :=
  blk a e (Finset.Ico (s₀ ^ 2) (s ^ 2)) θ

/-- The angles whose walk has stayed in the discs of squared radius `R i` up to time `s`. -/
private def alive (a R : ℕ → ℝ) (s₀ s : ℕ) (e : ℕ → ℝ) : Set UnitAddCircle :=
  {θ | ∀ i ∈ Finset.Icc s₀ s, ‖walk a s₀ i e θ‖ ^ 2 ≤ R i}

/-- The weight of the surviving angles at time `s`. -/
private noncomputable def weight (a R : ℕ → ℝ) (s₀ s : ℕ) (e : ℕ → ℝ) : ℝ :=
  ∫ θ in alive a R s₀ s e, (R s - ‖walk a s₀ s e θ‖ ^ 2) ^ 2 ∂haar

section Walk

variable {a R : ℕ → ℝ} {s₀ s : ℕ}

private lemma continuous_blk (a e : ℕ → ℝ) (I : Finset ℕ) : Continuous (blk a e I) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (fourier (n : ℤ)).continuous

private lemma blk_congr {e e' : ℕ → ℝ} {I : Finset ℕ} (h : ∀ n ∈ I, e n = e' n)
    (θ : UnitAddCircle) : blk a e I θ = blk a e' I θ :=
  Finset.sum_congr rfl fun n hn => by rw [h n hn]

private lemma walk_succ (hs : s₀ ≤ s) (e : ℕ → ℝ) (θ : UnitAddCircle) :
    walk a s₀ (s + 1) e θ = walk a s₀ s e θ + blk a e (sqBlock s) θ :=
  (Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_left hs 2)
    (Nat.pow_le_pow_left (Nat.le_succ s) 2)).symm

private lemma isClosed_alive (a R : ℕ → ℝ) (s₀ s : ℕ) (e : ℕ → ℝ) :
    IsClosed (alive a R s₀ s e) := by
  have h1 : alive a R s₀ s e = ⋂ i ∈ Finset.Icc s₀ s, {θ | ‖walk a s₀ i e θ‖ ^ 2 ≤ R i} := by
    ext θ
    simp [alive]
  rw [h1]
  exact isClosed_biInter fun i _ =>
    isClosed_le ((continuous_blk a e _).norm.pow 2) continuous_const

private lemma alive_succ (hs : s₀ ≤ s) (e : ℕ → ℝ) : alive a R s₀ (s + 1) e =
    alive a R s₀ s e ∩ {θ | ‖walk a s₀ (s + 1) e θ‖ ^ 2 ≤ R (s + 1)} := by
  ext θ
  simp only [alive, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
  constructor
  · exact fun h => ⟨fun i hi => h i ⟨hi.1, by omega⟩, h (s + 1) ⟨by omega, le_rfl⟩⟩
  · rintro ⟨h1, h2⟩ i ⟨hi1, hi2⟩
    rcases Nat.lt_or_ge i (s + 1) with h3 | h3
    · exact h1 i ⟨hi1, by omega⟩
    · obtain rfl : i = s + 1 := by omega
      exact h2

private lemma measurable_weight (a R : ℕ → ℝ) (s₀ s : ℕ) : Measurable (weight a R s₀ s) := by
  have hw : ∀ i, Measurable (fun p : (ℕ → ℝ) × UnitAddCircle => walk a s₀ i p.1 p.2) :=
    fun i => meas_blk a _
  have hS : MeasurableSet {p : (ℕ → ℝ) × UnitAddCircle | p.2 ∈ alive a R s₀ s p.1} := by
    have h1 : {p : (ℕ → ℝ) × UnitAddCircle | p.2 ∈ alive a R s₀ s p.1} =
        ⋂ i ∈ Finset.Icc s₀ s, {p | ‖walk a s₀ i p.1 p.2‖ ^ 2 ≤ R i} := by
      ext p
      simp [alive]
    rw [h1]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le ((hw i).norm.pow_const 2) measurable_const
  have hF : Measurable (fun p : (ℕ → ℝ) × UnitAddCircle =>
      (R s - ‖walk a s₀ s p.1 p.2‖ ^ 2) ^ 2) :=
    (measurable_const.sub ((hw s).norm.pow_const 2)).pow_const 2
  have h2 := ((hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := haar)).measurable
  convert h2 using 1
  funext e
  rw [weight, ← integral_indicator (isClosed_alive a R s₀ s e).measurableSet]
  rfl

private lemma weight_nonneg (a R : ℕ → ℝ) (s₀ s : ℕ) (e : ℕ → ℝ) : 0 ≤ weight a R s₀ s e :=
  integral_nonneg fun _ => sq_nonneg _

/-- After resampling the block `s`, the new weight is the one-block weight started from the
surviving angles at time `s`. -/
private lemma weight_splice (hs : s₀ ≤ s) (e e' : ℕ → ℝ) :
    weight a R s₀ (s + 1) (splice (s ^ 2) e e') = mass a (sqBlock s)
      ((alive a R s₀ s e).indicator (walk a s₀ s e)) (alive a R s₀ s e) (R (s + 1)) e' := by
  have h1 : ∀ i ≤ s, walk a s₀ i (splice (s ^ 2) e e') = walk a s₀ i e := by
    intro i hi
    funext θ
    refine blk_congr (fun n hn => ?_) θ
    have h2 : n < s ^ 2 := (Finset.mem_Ico.1 hn).2.trans_le (Nat.pow_le_pow_left hi 2)
    simp [splice, h2]
  have h3 : ∀ θ, blk a (splice (s ^ 2) e e') (sqBlock s) θ = blk a e' (sqBlock s) θ := by
    refine fun θ => blk_congr (fun n hn => ?_) θ
    have h4 : ¬ n < s ^ 2 := not_lt.2 (Finset.mem_Ico.1 hn).1
    simp [splice, h4]
  have h5 : alive a R s₀ s (splice (s ^ 2) e e') = alive a R s₀ s e := by
    ext θ
    simp only [alive, Set.mem_ofPred_eq]
    refine forall₂_congr fun i hi => ?_
    rw [h1 i (Finset.mem_Icc.1 hi).2]
  have h6 : ∀ θ, walk a s₀ (s + 1) (splice (s ^ 2) e e') θ =
      walk a s₀ s e θ + blk a e' (sqBlock s) θ := fun θ => by
    rw [walk_succ hs, h1 s le_rfl, h3]
  have hA := (isClosed_alive a R s₀ s e).measurableSet
  rw [weight, mass]
  have h7 : ∫ θ in alive a R s₀ s e, max (R (s + 1) -
      ‖(alive a R s₀ s e).indicator (walk a s₀ s e) θ + blk a e' (sqBlock s) θ‖ ^ 2) 0 ^ 2 ∂haar =
      ∫ θ in alive a R s₀ s e, max (R (s + 1) -
        ‖walk a s₀ (s + 1) (splice (s ^ 2) e e') θ‖ ^ 2) 0 ^ 2 ∂haar := by
    refine setIntegral_congr_fun hA fun θ hθ => ?_
    rw [Set.indicator_of_mem hθ, h6]
  rw [h7]
  have hsub : alive a R s₀ (s + 1) (splice (s ^ 2) e e') ⊆ alive a R s₀ s e := by
    rw [alive_succ hs, h5]
    exact Set.inter_subset_left
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA hsub]
  · refine setIntegral_congr_fun (isClosed_alive _ _ _ _ _).measurableSet fun θ hθ => ?_
    rw [alive_succ hs] at hθ
    have h8 : 0 ≤ R (s + 1) - ‖walk a s₀ (s + 1) (splice (s ^ 2) e e') θ‖ ^ 2 :=
      sub_nonneg.2 hθ.2
    change _ = max _ 0 ^ 2
    rw [max_eq_left h8]
  · rintro θ ⟨hθ1, hθ2⟩
    have h8 : R (s + 1) - ‖walk a s₀ (s + 1) (splice (s ^ 2) e e') θ‖ ^ 2 ≤ 0 := by
      by_contra h9
      refine hθ2 ?_
      rw [alive_succ hs, h5]
      exact ⟨hθ1, by
        rw [Set.mem_ofPred_eq]
        linarith⟩
    rw [max_eq_right h8]
    simp

/-- Everything the one-block inequality needs to know about the block `s`. -/
private structure BlockBound (a R U t : ℕ → ℝ) (s : ℕ) (ρ κ μ : ℝ) : Prop where
  pos : 0 < R s
  le_one : R s ≤ 1
  anti : R (s + 1) ≤ R s
  drop : R s - R (s + 1) ≤ ∑ n ∈ sqBlock s, a n ^ 2
  abs_sum : ∑ n ∈ sqBlock s, |a n| ≤ 1
  var : 156 * ∑ n ∈ sqBlock s, a n ^ 2 ≤ R s
  rate : 81 * ∑ n ∈ sqBlock s, a n ^ 2 ≤ 4 * ρ * R s
  osc_nonneg : 0 ≤ κ
  osc : ∑ n ∈ sqBlock s, a n ^ 4 ≤ 4 * κ ^ 2
  coef_nonneg : 0 ≤ μ
  coef : ∀ n ∈ sqBlock s, a n ^ 2 ≤ μ
  scale_nonneg : 0 ≤ U s
  scale_nonneg' : 0 ≤ U (s + 1)
  scale : U s ≤ (1 - ρ) * U (s + 1)
  err : 2 * U (s + 1) * κ + 2 * U (s + 1) ^ 2 * (32 * μ +
    9552 * (∑ n ∈ sqBlock s, a n ^ 2) ^ 2) + 2 * (U (s + 1) - U s) ^ 2 ≤ t s

private lemma measurable_potential (a R : ℕ → ℝ) (s₀ s : ℕ) (u : ℝ) :
    Measurable (fun e => max (1 - u * weight a R s₀ s e) 0 ^ 2) :=
  ((measurable_const.sub ((measurable_weight a R s₀ s).const_mul u)).max
    measurable_const).pow_const 2

private lemma potential_le_one {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    |max (1 - u * w) 0 ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith [mul_nonneg hu hw]) zero_le_one)

/-- One step of the induction for the mean potential. -/
private lemma Signs.potential_succ (h : Signs ε) {U t : ℕ → ℝ} (hs : s₀ ≤ s) {ρ κ μ : ℝ}
    (hb : BlockBound a R U t s ρ κ μ) :
    ∫ ω, max (1 - U (s + 1) * weight a R s₀ (s + 1) (fun n => ε n ω)) 0 ^ 2 ≤
      (∫ ω, max (1 - U s * weight a R s₀ s (fun n => ε n ω)) 0 ^ 2) + t s := by
  have hm := measurable_potential a R s₀ (s + 1) (U (s + 1))
  have hdep : ∀ e e' : ℕ → ℝ, (∀ n < (s + 1) ^ 2, e n = e' n) →
      max (1 - U (s + 1) * weight a R s₀ (s + 1) e) 0 ^ 2 =
        max (1 - U (s + 1) * weight a R s₀ (s + 1) e') 0 ^ 2 := by
    intro e e' hee
    have h1 : ∀ i ≤ s + 1, walk a s₀ i e = walk a s₀ i e' := by
      intro i hi
      funext θ
      exact blk_congr (fun n hn => hee n
        ((Finset.mem_Ico.1 hn).2.trans_le (Nat.pow_le_pow_left hi 2))) θ
    have h2 : alive a R s₀ (s + 1) e = alive a R s₀ (s + 1) e' := by
      ext θ
      simp only [alive, Set.mem_ofPred_eq]
      refine forall₂_congr fun i hi => ?_
      rw [h1 i (Finset.mem_Icc.1 hi).2]
    rw [weight, weight, h2, h1 (s + 1) le_rfl]
  rw [h.integral_splice (s ^ 2) ((s + 1) ^ 2) hm
    (fun e => potential_le_one hb.scale_nonneg' (weight_nonneg _ _ _ _ _)) hdep]
  have i1 : Integrable (fun ω => max (1 - U s * weight a R s₀ s (fun n => ε n ω)) 0 ^ 2) :=
    integrable_of_bdd ((measurable_potential a R s₀ s (U s)).comp h.meas_seq) (C := 1)
      fun ω => potential_le_one hb.scale_nonneg (weight_nonneg _ _ _ _ _)
  have h2 : ∀ ω, (∫ ω', max (1 - U (s + 1) * weight a R s₀ (s + 1)
      (splice (s ^ 2) (fun n => ε n ω) (fun n => ε n ω'))) 0 ^ 2) ≤
        max (1 - U s * weight a R s₀ s (fun n => ε n ω)) 0 ^ 2 + t s := by
    intro ω
    simp_rw [weight_splice hs]
    set A := alive a R s₀ s (fun n => ε n ω) with hAdef
    have hA : MeasurableSet A := (isClosed_alive _ _ _ _ _).measurableSet
    have hx : Measurable (A.indicator (walk a s₀ s (fun n => ε n ω))) :=
      (continuous_blk a _ _).measurable.indicator hA
    have hxR : ∀ θ, ‖A.indicator (walk a s₀ s (fun n => ε n ω)) θ‖ ^ 2 ≤ R s := by
      intro θ
      by_cases hθ : θ ∈ A
      · rw [Set.indicator_of_mem hθ]
        exact hθ s (Finset.mem_Icc.2 ⟨hs, le_rfl⟩)
      · rw [Set.indicator_of_notMem hθ]
        simpa using hb.pos.le
    have h3 := h.step hx hA hxR hb.pos hb.le_one hb.anti hb.drop hb.abs_sum hb.var hb.rate
      hb.osc_nonneg hb.osc hb.coef_nonneg hb.coef hb.scale_nonneg hb.scale_nonneg' hb.scale
    have h4 : ∫ θ in A, (R s - ‖A.indicator (walk a s₀ s (fun n => ε n ω)) θ‖ ^ 2) ^ 2 ∂haar =
        weight a R s₀ s (fun n => ε n ω) := by
      refine setIntegral_congr_fun hA fun θ hθ => ?_
      rw [Set.indicator_of_mem hθ]
    rw [h4] at h3
    exact h3.trans (add_le_add_right hb.err _)
  have h5 := integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun ω' => by positivity)
    (i1.fun_add (integrable_const (t s))) (.of_forall h2)
  rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul] at h5
  exact h5

end Walk

section Sequences

open Filter Topology

/-- A real sequence tending to zero lies below a positive antitone sequence tending to zero. -/
private lemma exists_envelope {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) :
    ∃ M : ℕ → ℝ, Antitone M ∧ (∀ n, 0 < M n) ∧ Tendsto M atTop (𝓝 0) ∧ ∀ n, g n ≤ M n := by
  have hbdd : ∀ n, BddAbove (Set.range fun k => |g (n + k)|) := by
    intro n
    obtain ⟨C, hC⟩ := hg.abs.bddAbove_range
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hC ⟨n + k, rfl⟩
  have hS0 : ∀ n, 0 ≤ ⨆ k, |g (n + k)| := fun n => Real.iSup_nonneg fun k => abs_nonneg _
  have hSt : Tendsto (fun n => ⨆ k, |g (n + k)|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hg) (δ / 2) (half_pos hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS0 n)]
    refine lt_of_le_of_lt (ciSup_le fun k => ?_) (half_lt_self hδ)
    have h1 := hN (n + k) (by omega)
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le
  refine ⟨fun n => (⨆ k, |g (n + k)|) + 1 / ((n : ℝ) + 1), ?_, ?_, ?_, ?_⟩
  · refine Antitone.add (fun m n hmn => ciSup_le fun k => ?_) fun m n hmn => ?_
    · have h1 := le_ciSup (hbdd m) (n - m + k)
      have h2 : m + (n - m + k) = n + k := by omega
      rw [h2] at h1
      exact h1
    · have h1 : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact fun n => add_pos_of_nonneg_of_pos (hS0 n) (by positivity)
  · simpa using hSt.add tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    have h1 := le_ciSup (hbdd n) 0
    have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h3 := le_abs_self (g n)
    simp only [add_zero] at h1
    linarith

/-- Squared radii that start at one, stay above `M`, decrease by at most `V` and tend to zero. -/
private lemma exists_radii {V M : ℕ → ℝ} (hV0 : ∀ s, 0 ≤ V s) (hV : ¬ Summable V)
    (hM : Antitone M) (hM0 : ∀ s, 0 < M s) (hMt : Tendsto M atTop (𝓝 0)) {s₀ : ℕ}
    (hs₀ : M s₀ ≤ 1) : ∃ R : ℕ → ℝ, R s₀ = 1 ∧ Tendsto R atTop (𝓝 0) ∧
      ∀ s, s₀ ≤ s → M s ≤ R s ∧ R s ≤ 1 ∧ R (s + 1) ≤ R s ∧ R s - R (s + 1) ≤ V s := by
  let r : ℕ → ℝ := fun k => Nat.rec 1 (fun k r => max (r - V (s₀ + k)) (M (s₀ + (k + 1)))) k
  have r0 : r 0 = 1 := rfl
  have r1 : ∀ k, r (k + 1) = max (r k - V (s₀ + k)) (M (s₀ + (k + 1))) := fun k => rfl
  have rM : ∀ k, M (s₀ + k) ≤ r k := by
    intro k
    cases k with
    | zero => exact hs₀
    | succ k =>
      rw [r1]
      exact le_max_right _ _
  have rs : ∀ k, r (k + 1) ≤ r k := by
    intro k
    rw [r1]
    exact max_le (sub_le_self _ (hV0 _)) ((hM (by omega)).trans (rM k))
  have ra : Antitone r := antitone_nat_of_succ_le rs
  have rp : ∀ k, 0 < r k := fun k => (hM0 _).trans_le (rM k)
  have rb : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (rp k).le⟩
  have rt := tendsto_atTop_ciInf ra rb
  have hL : ⨅ k, r k = 0 := by
    refine le_antisymm (not_lt.1 fun hL => hV ?_) (le_ciInf fun k => (rp k).le)
    obtain ⟨K, hK⟩ := (hMt.eventually (gt_mem_nhds hL)).exists_forall_of_atTop
    rw [← summable_nat_add_iff (s₀ + K)]
    refine summable_of_sum_range_le (c := r K) (fun k => hV0 _) fun n => ?_
    have h1 : ∀ k, V (k + (s₀ + K)) = r (K + k) - r (K + (k + 1)) := by
      intro k
      have h2 : M (s₀ + (K + k + 1)) < r (K + k + 1) :=
        (hK _ (by omega)).trans_le (ciInf_le rb (K + k + 1))
      have h3 : r (K + k + 1) = r (K + k) - V (s₀ + (K + k)) := by
        rw [r1] at h2 ⊢
        exact max_eq_left (not_lt.1 fun h4 => by
          rw [max_eq_right h4.le] at h2
          exact lt_irrefl _ h2)
      have h4 : k + (s₀ + K) = s₀ + (K + k) := by omega
      have h5 : K + (k + 1) = K + k + 1 := by omega
      rw [h4, h5, h3]
      ring
    simp_rw [h1]
    rw [Finset.sum_range_sub' (fun k => r (K + k))]
    simpa using (rp (K + n)).le
  rw [hL] at rt
  refine ⟨fun s => r (s - s₀), by simp [r0], rt.comp (tendsto_sub_atTop_nat s₀), ?_⟩
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h1 : s₀ + k - s₀ = k := by omega
  have h2 : s₀ + k + 1 - s₀ = k + 1 := by omega
  simp only [h1, h2]
  refine ⟨rM k, (ra (Nat.zero_le k)).trans r0.le, rs k, ?_⟩
  have h3 : r k - V (s₀ + k) ≤ r (k + 1) := by
    rw [r1]
    exact le_max_left _ _
  linarith

/-- The hypothesis `aₙ = o(1/√n)` says that `n aₙ²` tends to zero. -/
private lemma tendsto_index_mul_sq {a : ℕ → ℝ}
    (ha : (fun n : ℕ => a n) =o[atTop] (fun n : ℕ => 1 / √(n : ℝ))) :
    Tendsto (fun n : ℕ => 486 * ((n : ℝ) * a n ^ 2)) atTop (𝓝 0) := by
  have h1 := (ha.tendsto_div_nhds_zero.pow 2).const_mul 486
  have h2 : (486 : ℝ) * 0 ^ 2 = 0 := by norm_num
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm (a n ^ 2)]

/-- The variances of the square blocks have divergent sum. -/
private lemma not_summable_block {a : ℕ → ℝ} (ha : ¬ Summable fun n => a n ^ 2) :
    ¬ Summable fun s => ∑ n ∈ sqBlock s, a n ^ 2 := by
  intro h
  refine ha (summable_of_sum_range_le (c := ∑' s, ∑ n ∈ sqBlock s, a n ^ 2)
    (fun n => sq_nonneg _) fun n => ?_)
  have h1 : ∀ S : ℕ, ∑ n ∈ Finset.range (S ^ 2), a n ^ 2 =
      ∑ s ∈ Finset.range S, ∑ n ∈ sqBlock s, a n ^ 2 := by
    intro S
    induction S with
    | zero => simp
    | succ S ih =>
      rw [Finset.sum_range_succ, ← ih, sqBlock]
      exact (Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_left (Nat.le_succ S) 2)).symm
  calc ∑ i ∈ Finset.range n, a i ^ 2 ≤ ∑ i ∈ Finset.range (n ^ 2), a i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_self_pow two_ne_zero n)) fun i _ _ => sq_nonneg _
    _ = ∑ s ∈ Finset.range n, ∑ n ∈ sqBlock s, a n ^ 2 := h1 n
    _ ≤ _ := h.sum_le_tsum _ fun s _ => Finset.sum_nonneg fun n _ => sq_nonneg _

end Sequences

section Blocks

/-- Size estimates for the block `s` when `486 n aₙ² ≤ m` on it. -/
private lemma block_facts {a : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ n ∈ sqBlock s, 486 * ((n : ℝ) * a n ^ 2) ≤ m) :
    (∀ n ∈ sqBlock s, a n ^ 2 ≤ m / (486 * (s : ℝ) ^ 2)) ∧ ∑ n ∈ sqBlock s, |a n| ≤ √m ∧
      162 * ((s : ℝ) * ∑ n ∈ sqBlock s, a n ^ 2) ≤ m ∧
        (s : ℝ) ^ 3 * ∑ n ∈ sqBlock s, a n ^ 4 ≤ m ^ 2 := by
  have s1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have s0 : (0 : ℝ) < s := by linarith
  have hc : ((sqBlock s).card : ℝ) ≤ 3 * s := by
    have h1 : (sqBlock s).card = 2 * s + 1 := by
      have h2 : (s + 1) ^ 2 = s ^ 2 + (2 * s + 1) := by ring
      rw [sqBlock, Nat.card_Ico]
      omega
    rw [h1]
    push_cast
    linarith
  have hsum : ∀ (f : ℕ → ℝ) (c : ℝ), 0 ≤ c → (∀ n ∈ sqBlock s, f n ≤ c) →
      ∑ n ∈ sqBlock s, f n ≤ 3 * s * c := by
    intro f c hc0 hf
    have h1 := Finset.sum_le_card_nsmul _ f c hf
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc hc0)
  have k1 : ∀ n ∈ sqBlock s, a n ^ 2 ≤ m / (486 * (s : ℝ) ^ 2) := by
    intro n hn
    rw [le_div_iff₀ (by positivity)]
    have h1 : (s : ℝ) ^ 2 ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (a n))
    linarith [h n hn]
  refine ⟨k1, ?_, ?_, ?_⟩
  · have h1 : ∀ n ∈ sqBlock s, |a n| ≤ √m / (3 * s) := by
      intro n hn
      refine abs_le_of_sq_le_sq ((k1 n hn).trans ?_) (by positivity)
      rw [div_pow, Real.sq_sqrt hm]
      exact div_le_div_of_nonneg_left hm (by positivity) (by nlinarith [sq_nonneg (s : ℝ)])
    refine (hsum _ _ (by positivity) h1).trans (le_of_eq ?_)
    field_simp
  · have h1 := hsum _ _ (by positivity) k1
    have h2 : 162 * ((s : ℝ) * (3 * s * (m / (486 * (s : ℝ) ^ 2)))) = m := by
      field_simp
      ring
    rw [← h2]
    gcongr
  · have h1 : ∀ n ∈ sqBlock s, a n ^ 4 ≤ (m / (486 * (s : ℝ) ^ 2)) ^ 2 := by
      intro n hn
      have h2 : a n ^ 4 = (a n ^ 2) ^ 2 := by ring
      rw [h2]
      exact pow_le_pow_left₀ (sq_nonneg _) (k1 n hn) 2
    have h2 := mul_le_mul_of_nonneg_left (hsum _ _ (by positivity) h1)
      (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 3)
    refine h2.trans ?_
    have h3 : (s : ℝ) ^ 3 * (3 * s * (m / (486 * (s : ℝ) ^ 2)) ^ 2) = m ^ 2 / 78732 := by
      field_simp
      ring
    rw [h3]
    exact div_le_self (sq_nonneg _) (by norm_num)

/-- The scale `s ^ (1/4)`. -/
private noncomputable def scl (s : ℕ) : ℝ := (s : ℝ) ^ (1 / 4 : ℝ)

/-- The error `76678 s ^ (-5/4)` allowed at the block `s`. -/
private noncomputable def err (s : ℕ) : ℝ := 76678 * (1 / (s : ℝ) ^ (5 / 4 : ℝ))

private lemma summable_err : Summable err :=
  (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _

private lemma err_nonneg (s : ℕ) : 0 ≤ err s := by
  rw [err]
  positivity

private lemma one_le_scl {s : ℕ} (hs : 1 ≤ s) : 1 ≤ scl s :=
  Real.one_le_rpow (Nat.one_le_cast.2 hs) (by norm_num)

private lemma scl_pow_four (s : ℕ) : scl s ^ 4 = s := by
  rw [scl, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s)]
  norm_num

private lemma scl_pow_five (s : ℕ) : scl s ^ 5 = (s : ℝ) ^ (5 / 4 : ℝ) := by
  rw [scl, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s)]
  norm_num

/-- Growth of the scale over one block. -/
private lemma scl_step {s : ℕ} (hs : 1 ≤ s) : scl s ≤ scl (s + 1) ∧ scl (s + 1) ≤ 2 * scl s ∧
    (scl (s + 1) - scl s) * scl s ^ 3 ≤ 1 ∧ scl s ≤ (1 - 1 / (8 * (s : ℝ))) * scl (s + 1) := by
  have s1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have u1 := one_le_scl hs
  have v1 := one_le_scl (hs.trans (Nat.le_succ s))
  have u4 := scl_pow_four s
  have v4 := scl_pow_four (s + 1)
  push_cast at v4
  generalize scl s = u at *
  generalize scl (s + 1) = v at *
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  have huv : u ≤ v := (pow_le_pow_iff_left₀ u0 v0 four_ne_zero).1 (by linarith)
  refine ⟨huv, ?_, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ v0 (by positivity) four_ne_zero).1 ?_
    rw [mul_pow, u4, v4]
    linarith
  · have h1 : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = 1 := by
      linear_combination v4 - u4
    have h2 : u ^ 3 ≤ v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 := by
      have : 0 ≤ v ^ 3 + v ^ 2 * u + v * u ^ 2 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 huv)).trans h1.le
  · have x1 : 1 / (8 * (s : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have xs : 1 / (8 * (s : ℝ)) * s = 1 / 8 := by field_simp
    refine (pow_le_pow_iff_left₀ u0 (mul_nonneg (by linarith) v0) four_ne_zero).1 ?_
    rw [mul_pow, u4, v4]
    have h1 := one_add_mul_le_pow (a := -(1 / (8 * (s : ℝ)))) (by linarith) 4
    rw [← sub_eq_add_neg] at h1
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1)
    nlinarith

/-- The hypotheses of the one-block inequality hold for the scale `s ^ (1/4)`. -/
private lemma blockBound_of {a R : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (h : ∀ n ∈ sqBlock s, 486 * ((n : ℝ) * a n ^ 2) ≤ m) (hR : m ≤ R s) (hR1 : R s ≤ 1)
    (hanti : R (s + 1) ≤ R s) (hdrop : R s - R (s + 1) ≤ ∑ n ∈ sqBlock s, a n ^ 2) :
    BlockBound a R scl err s (1 / (8 * (s : ℝ))) ((1 / scl s) ^ 6) ((1 / scl s) ^ 8) := by
  obtain ⟨f1, f2, f3, f4⟩ := block_facts hs hm.le h
  obtain ⟨g1, g2, g3, g4⟩ := scl_step hs
  have s1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have u1 := one_le_scl hs
  have v1 := one_le_scl (hs.trans (Nat.le_succ s))
  have u4 := scl_pow_four s
  have V0 : 0 ≤ ∑ n ∈ sqBlock s, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have Vs : ∑ n ∈ sqBlock s, a n ^ 2 ≤ (s : ℝ) * ∑ n ∈ sqBlock s, a n ^ 2 :=
    le_mul_of_one_le_left V0 s1
  have R0 : 0 < R s := hm.trans_le hR
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / scl s := ⟨_, rfl⟩
  have uw : scl s * w = 1 := by
    rw [hw]
    field_simp
  have w0 : 0 < w := by
    rw [hw]
    positivity
  have w1 : w ≤ 1 := by
    rw [hw]
    exact (div_le_one (by linarith)).2 u1
  have sw : (s : ℝ) * w ^ 4 = 1 := by
    rw [← u4, ← mul_pow, uw, one_pow]
  have ew : err s = 76678 * w ^ 5 := by
    rw [err, ← scl_pow_five, hw, one_div_pow]
  have Vw : ∑ n ∈ sqBlock s, a n ^ 2 ≤ w ^ 4 := by
    have h1 : (s : ℝ) * ∑ n ∈ sqBlock s, a n ^ 2 ≤ 1 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ s) V0
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ w ^ 4)
    have h3 : (s : ℝ) * (∑ n ∈ sqBlock s, a n ^ 2) * w ^ 4 =
        (s : ℝ) * w ^ 4 * ∑ n ∈ sqBlock s, a n ^ 2 := by ring
    rw [h3, sw, one_mul, one_mul] at h2
    exact h2
  rw [← hw]
  refine ⟨R0, hR1, hanti, hdrop, f2.trans (Real.sqrt_le_one.2 hm1), ?_, ?_, by positivity, ?_,
    by positivity, ?_, by linarith, by linarith, g4, ?_⟩
  · linarith
  · have h1 : 4 * (1 / (8 * (s : ℝ))) * R s = R s / (2 * s) := by
      field_simp
      norm_num
    rw [h1, le_div_iff₀ (by linarith)]
    linarith
  · have h1 : (s : ℝ) ^ 3 * ∑ n ∈ sqBlock s, a n ^ 4 ≤ 1 :=
      f4.trans (pow_le_one₀ hm.le hm1)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (w ^ 4) ^ 3)
    have h3 : (s : ℝ) ^ 3 * (∑ n ∈ sqBlock s, a n ^ 4) * (w ^ 4) ^ 3 =
        ((s : ℝ) * w ^ 4) ^ 3 * ∑ n ∈ sqBlock s, a n ^ 4 := by ring
    rw [h3, sw, one_pow, one_mul, one_mul] at h2
    refine h2.trans ?_
    have h4 : 0 ≤ w ^ 12 := by positivity
    nlinarith
  · intro n hn
    refine (f1 n hn).trans ?_
    have h1 : w ^ 8 = 1 / (s : ℝ) ^ 2 := by
      rw [eq_div_iff (by positivity)]
      have h2 : w ^ 8 * (s : ℝ) ^ 2 = ((s : ℝ) * w ^ 4) ^ 2 := by ring
      rw [h2, sw, one_pow]
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (s : ℝ)]
  · rw [ew]
    generalize scl s = u at *
    generalize scl (s + 1) = v at *
    have vw : v * w ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_right g2 w0.le
      have h2 : 2 * u * w = 2 * (u * w) := by ring
      rw [h2, uw] at h1
      linarith
    have vw0 : 0 ≤ v * w := mul_nonneg (by linarith) w0.le
    have w5 : 0 ≤ w ^ 5 := by positivity
    have w65 : w ^ 6 ≤ w ^ 5 := pow_le_pow_of_le_one w0.le w1 (by norm_num)
    have e1 : 2 * v * w ^ 6 ≤ 4 * w ^ 5 := by
      have h1 := mul_le_mul_of_nonneg_right vw w5
      have h2 : 2 * v * w ^ 6 = 2 * (v * w * w ^ 5) := by ring
      linarith
    have e2 : v ^ 2 * w ^ 8 ≤ 4 * w ^ 5 := by
      have h1 := pow_le_pow_left₀ vw0 vw 2
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ w ^ 6)
      have h3 : v ^ 2 * w ^ 8 = (v * w) ^ 2 * w ^ 6 := by ring
      linarith
    have e3 : (v - u) ^ 2 ≤ w ^ 5 := by
      have h1 : v - u ≤ w ^ 3 := by
        have h2 := mul_le_mul_of_nonneg_right g3 (by positivity : 0 ≤ w ^ 3)
        have h3 : (v - u) * u ^ 3 * w ^ 3 = (v - u) * (u * w) ^ 3 := by ring
        rw [h3, uw, one_pow, mul_one, one_mul] at h2
        exact h2
      have h2 := pow_le_pow_left₀ (sub_nonneg.2 g1) h1 2
      have h3 : (w ^ 3) ^ 2 = w ^ 6 := by ring
      linarith
    have e4 : 2 * v ^ 2 * (32 * w ^ 8 + 9552 * (∑ n ∈ sqBlock s, a n ^ 2) ^ 2) ≤
        76672 * w ^ 5 := by
      have h1 := pow_le_pow_left₀ V0 Vw 2
      have h2 : (w ^ 4) ^ 2 = w ^ 8 := by ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 19104 * v ^ 2)
      linarith
    linarith

end Blocks

section Survival

open Filter Topology

variable {a R U t : ℕ → ℝ} {s₀ : ℕ}

private lemma walk_start (e : ℕ → ℝ) (θ : UnitAddCircle) : walk a s₀ s₀ e θ = 0 := by
  simp [walk, blk]

private lemma alive_anti (e : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    alive a R s₀ j e ⊆ alive a R s₀ i e := by
  intro θ hθ k hk
  rw [Finset.mem_Icc] at hk
  exact hθ k (Finset.mem_Icc.2 ⟨hk.1, hk.2.trans hij⟩)

/-- The mean potential at time `S` is at most the sum of the errors before `S`. -/
private lemma Signs.potential_le (h : Signs ε)
    (hb : ∀ s, s₀ ≤ s → ∃ ρ κ μ, BlockBound a R U t s ρ κ μ) (hR : R s₀ = 1) (hU : 1 ≤ U s₀)
    {S : ℕ} (hS : s₀ ≤ S) :
    ∫ ω, max (1 - U S * weight a R s₀ S (fun n => ε n ω)) 0 ^ 2 ≤ ∑ s ∈ Finset.Ico s₀ S, t s := by
  induction S, hS using Nat.le_induction with
  | base =>
    have h1 : ∀ e, weight a R s₀ s₀ e = 1 := by
      intro e
      have h2 : alive a R s₀ s₀ e = Set.univ := by
        ext θ
        simp [alive, walk_start, hR]
      rw [weight, h2]
      simp [walk_start, hR]
    have h3 : max (1 - U s₀) 0 = 0 := max_eq_right (by linarith)
    simp [h1, h3]
  | succ S hS ih =>
    obtain ⟨ρ, κ, μ, h1⟩ := hb S hS
    rw [Finset.sum_Ico_succ_top hS]
    linarith [h.potential_succ hS h1]

/-- With small probability no angle survives until time `S`. -/
private lemma Signs.meas_dead_le (h : Signs ε)
    (hb : ∀ s, s₀ ≤ s → ∃ ρ κ μ, BlockBound a R U t s ρ κ μ) (hR : R s₀ = 1) (hU : 1 ≤ U s₀)
    {S : ℕ} (hS : s₀ ≤ S) : volume {ω | alive a R s₀ S (fun n => ε n ω) = ∅} ≤
      ENNReal.ofReal (∑ s ∈ Finset.Ico s₀ S, t s) := by
  obtain ⟨ρ, κ, μ, h1⟩ := hb S hS
  have h2 : Integrable (fun ω => max (1 - U S * weight a R s₀ S (fun n => ε n ω)) 0 ^ 2) :=
    integrable_of_bdd ((measurable_potential a R s₀ S (U S)).comp h.meas_seq) (C := 1)
      fun ω => potential_le_one h1.scale_nonneg (weight_nonneg _ _ _ _ _)
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => by positivity) h2 1
  rw [one_mul] at h3
  have h4 := h3.trans (h.potential_le hb hR hU hS)
  have h5 : volume {ω | 1 ≤ max (1 - U S * weight a R s₀ S (fun n => ε n ω)) 0 ^ 2} ≤
      ENNReal.ofReal (∑ s ∈ Finset.Ico s₀ S, t s) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top volume _)]
    exact ENNReal.ofReal_le_ofReal h4
  refine (measure_mono fun ω hω => ?_).trans h5
  have h6 : alive a R s₀ S (fun n => ε n ω) = ∅ := hω
  simp [weight, h6]

/-- With small probability no angle survives forever. -/
private lemma Signs.meas_extinct_le (h : Signs ε)
    (hb : ∀ s, s₀ ≤ s → ∃ ρ κ μ, BlockBound a R U t s ρ κ μ) (hR : R s₀ = 1) (hU : 1 ≤ U s₀)
    (ht0 : ∀ s, 0 ≤ t s) (ht : Summable t) :
    volume {ω | ¬ ∃ θ, ∀ i, s₀ ≤ i → ‖walk a s₀ i (fun n => ε n ω) θ‖ ^ 2 ≤ R i} ≤
      ENNReal.ofReal (∑' k, t (k + s₀)) := by
  have hsub : {ω | ¬ ∃ θ, ∀ i, s₀ ≤ i → ‖walk a s₀ i (fun n => ε n ω) θ‖ ^ 2 ≤ R i} ⊆
      ⋃ k : ℕ, {ω | alive a R s₀ (s₀ + k) (fun n => ε n ω) = ∅} := by
    intro ω hω
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, ← ne_eq,
      ← Set.nonempty_iff_ne_empty] at hne
    obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => alive a R s₀ (s₀ + k) (fun n => ε n ω)) (fun k => alive_anti _ (by omega)) hne
      (isClosed_alive _ _ _ _ _).isCompact fun k => isClosed_alive _ _ _ _ _
    refine hω ⟨θ, fun i hi => ?_⟩
    have h1 := Set.mem_iInter.1 hθ (i - s₀)
    exact h1 i (Finset.mem_Icc.2 ⟨hi, by omega⟩)
  refine (measure_mono hsub).trans ?_
  have hmono : Monotone fun k : ℕ => {ω | alive a R s₀ (s₀ + k) (fun n => ε n ω) = ∅} := by
    intro i j hij ω hω
    have h1 : alive a R s₀ (s₀ + i) (fun n => ε n ω) = ∅ := hω
    exact Set.subset_empty_iff.1 (h1 ▸ alive_anti _ (by omega))
  rw [hmono.measure_iUnion]
  refine iSup_le fun k => (h.meas_dead_le hb hR hU (Nat.le_add_right _ _)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : s₀ + k - s₀ = k := by omega
  rw [h1]
  simp_rw [add_comm s₀]
  exact ((summable_nat_add_iff s₀).2 ht).sum_le_tsum _ fun k _ => ht0 _

end Survival

section Convergence

open Filter Topology

variable {a R e : ℕ → ℝ} {s₀ : ℕ} {θ : UnitAddCircle}

private lemma wave_pow (n : ℕ) (θ : UnitAddCircle) :
    (fourier (n : ℤ) θ : ℂ) = (fourier 1 θ : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- At a surviving angle the full series converges. -/
private lemma tendsto_of_survivor (he : ∀ n, |e n| = 1) (hR : Tendsto R atTop (𝓝 0))
    (hB : ∀ s, s₀ ≤ s → ∑ n ∈ sqBlock s, |a n| ≤ √(R s))
    (hθ : ∀ i, s₀ ≤ i → ‖walk a s₀ i e θ‖ ^ 2 ≤ R i) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, ((e n * a n : ℝ) : ℂ) * (fourier 1 θ : ℂ) ^ n) atTop
      (𝓝 (blk a e (Finset.range (s₀ ^ 2)) θ)) := by
  have hsq : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b ^ 2)).mono fun n hn => Nat.le_sqrt'.2 hn
  have h1 : Tendsto (fun N : ℕ => 2 * √(R (Nat.sqrt N))) atTop (𝓝 0) := by
    simpa using ((hR.comp hsq).sqrt).const_mul 2
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ((eventually_ge_atTop (s₀ ^ 2)).mono fun N hN => ?_) h1
  set s := Nat.sqrt N with hs
  have hs₀ : s₀ ≤ s := Nat.le_sqrt'.2 hN
  have hsN : s ^ 2 ≤ N := Nat.sqrt_le' N
  have hNs : N < (s + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have h2 : ∑ n ∈ Finset.range N, ((e n * a n : ℝ) : ℂ) * (fourier 1 θ : ℂ) ^ n -
      blk a e (Finset.range (s₀ ^ 2)) θ = walk a s₀ s e θ + blk a e (Finset.Ico (s ^ 2) N) θ := by
    simp_rw [← wave_pow]
    rw [walk, blk, blk, blk, Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_left hs₀ 2) hsN,
      ← Finset.sum_range_add_sum_Ico _ hN]
    ring
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖walk a s₀ s e θ‖ ≤ √(R s) := Real.le_sqrt_of_sq_le (hθ s hs₀)
  have h4 : ‖blk a e (Finset.Ico (s ^ 2) N) θ‖ ≤ √(R s) :=
    ((norm_blk_le _ he θ).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right hNs.le) fun n _ _ => abs_nonneg _)).trans (hB s hs₀)
  linarith

end Convergence

section Main

open Filter Topology

/-- The theorem for signs that take the values `±1` everywhere. -/
private lemma Signs.ae_exists (h : Signs ε) {a : ℕ → ℝ} (ha : ¬ Summable fun n => a n ^ 2)
    (ho : (fun n : ℕ => a n) =o[atTop] (fun n : ℕ => 1 / √(n : ℝ))) :
    ∀ᵐ ω, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ L : ℂ, Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, ((ε n ω * a n : ℝ) : ℂ) * z ^ n) atTop (𝓝 L) := by
  obtain ⟨M₁, hM₁, hM₁0, hM₁t, hgM⟩ := exists_envelope (tendsto_index_mul_sq ho)
  have hsq : Tendsto (fun s : ℕ => s ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hMt : Tendsto (fun s => M₁ (s ^ 2)) atTop (𝓝 0) := hM₁t.comp hsq
  have hM : Antitone fun s => M₁ (s ^ 2) := fun i j hij => hM₁ (Nat.pow_le_pow_left hij 2)
  have hblock : ∀ s, ∀ n ∈ sqBlock s, 486 * ((n : ℝ) * a n ^ 2) ≤ M₁ (s ^ 2) :=
    fun s n hn => (hgM n).trans (hM₁ (Finset.mem_Ico.1 hn).1)
  have hev : ∀ᶠ s₀ : ℕ in atTop, volume {ω | ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ L : ℂ, Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, ((ε n ω * a n : ℝ) : ℂ) * z ^ n) atTop (𝓝 L)} ≤
        ENNReal.ofReal (∑' k, err (k + s₀)) := by
    filter_upwards [hMt.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with s₀ h1 h2
    obtain ⟨R, R1, Rt, hR⟩ := exists_radii
      (fun s => Finset.sum_nonneg fun n _ => sq_nonneg (a n)) (not_summable_block ha) hM
      (fun s => hM₁0 _) hMt h1
    have hb : ∀ s, s₀ ≤ s → ∃ ρ κ μ, BlockBound a R scl err s ρ κ μ := by
      intro s hs
      obtain ⟨r1, r2, r3, r4⟩ := hR s hs
      exact ⟨_, _, _, blockBound_of (h2.trans hs) (hM₁0 _) ((hM hs).trans h1) (hblock s) r1 r2
        r3 r4⟩
    refine (measure_mono fun ω hω => ?_).trans
      (h.meas_extinct_le hb R1 (one_le_scl h2) err_nonneg summable_err)
    rintro ⟨θ, hθ⟩
    refine hω ⟨fourier 1 θ, norm_wave 1 θ, _, tendsto_of_survivor (fun n => h.sign_abs n ω) Rt
      (fun s hs => ?_) hθ⟩
    exact (block_facts (h2.trans hs) (hM₁0 _).le (hblock s)).2.1.trans
      (Real.sqrt_le_sqrt (hR s hs).1)
  have hlim : Tendsto (fun s₀ : ℕ => ENNReal.ofReal (∑' k, err (k + s₀))) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_sum_nat_add err)
    rwa [ENNReal.ofReal_zero] at h1
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim hev)

end Main

end Proof

/--
Resolved true: Michelen and Sawhney proved that for complex `aₙ = o(1/√n)` the set of `|z| = 1`
where the series converges almost surely has Hausdorff dimension `1`, in particular is nonempty;
Dvoretzky and Erdős showed `|aₙ| ≫ 1/√n` gives divergence everywhere. Source: T. F. Bloom, Erdős
Problems, Problem #527, https://www.erdosproblems.com/527 (status PROVED); resolution: M. Michelen
and M. Sawhney, Convergent points for random power series on the unit circle, arXiv:2509.02729
(2025), abstract and erdosproblems.com/527: if a_n = o(1/√n) the set of convergent points on |z| = 1
almost surely has Hausdorff dimension 1, https://arxiv.org/abs/2509.02729.
-/
public theorem randomSeriesHasConvergentPoint_holds : randomSeriesHasConvergentPoint := by
  intro a ha ho Ω _ _ ε hε
  obtain ⟨h1, h2, h3, h4⟩ := hε
  let φ : ℝ → ℝ := fun t => if t = 1 then 1 else -1
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have h : Signs fun n ω => φ (ε n ω) := by
    refine ⟨fun n => hφ.comp (h1 n), h2.comp (fun _ => φ) fun _ => hφ, fun n ω => ?_, fun n => ?_⟩
    · by_cases h5 : ε n ω = 1 <;> simp [φ, h5]
    · have h5 : ∀ ω, φ (ε n ω) = 1 ↔ ε n ω = 1 := by
        intro ω
        by_cases h6 : ε n ω = 1
        · simp [φ, h6]
        · have h7 : ¬ (-1 : ℝ) = 1 := by norm_num
          simp [φ, h6, h7]
      simp_rw [h5]
      exact h4 n
  filter_upwards [h.ae_exists ha ho, ae_all_iff.2 h3] with ω hω hs
  have h5 : ∀ n, φ (ε n ω) = ε n ω := by
    intro n
    rcases hs n with h6 | h6
    · simp [φ, h6]
    · have h7 : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [φ, h6, h7]
  simpa only [h5] using hω

end MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527Wanted
