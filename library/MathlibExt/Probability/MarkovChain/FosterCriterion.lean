/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FosterRecurrence
public import Mathlib.Probability.Kernel.Irreducible
import MathlibExt.Probability.CanonicalMarkovChain
import MathlibExt.Probability.MarkovPropertyChain
import MathlibExt.Probability.MarkovChainChapmanKolmogorov
import Mathlib.Probability.HasLaw

/-! # Recurrence from a nonpositive drift off a finite set -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal NNReal

namespace MarkovChainRecurrence

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable {κ : Kernel S S} [IsMarkovKernel κ]

-- An irreducible chain has no proper, nonempty set closed under one-step transitions.
omit [IsMarkovKernel κ] in
private lemma closed_eq_univ (hi : Kernel.IsIrreducible Measure.count κ) {T : Set S}
    (u : S) (hu : u ∈ T) (h : ∀ x ∈ T, ∀ᵐ y ∂κ x, y ∈ T) (y : S) : y ∈ T := by
  have hp (n : ℕ) : ∀ x ∈ T, ∀ᵐ z ∂(κ ^ n) x, z ∈ T := by
    induction n with
    | zero =>
      intro x hx; rw [pow_zero]; change ∀ᵐ z ∂Measure.dirac x, z ∈ T
      exact (ae_dirac_iff .of_discrete).mpr hx
    | succ n ih =>
      intro x hx; rw [Kernel.pow_add, pow_one]
      exact Kernel.ae_comp_of_ae_ae (.of_discrete) ((h x hx).mono fun z hz ↦ ih z hz)
  obtain ⟨n, hn⟩ := hi.irreducible (measurableSet_singleton y) (by simp) u
  exact ae_iff_of_countable.mp (hp n u hu) y hn.ne'

-- At a global maximum a sub-mean inequality forces equality after almost every step.
omit [Countable S] [MeasurableSingletonClass S] in
private lemma maximum_closed {v : S → ℝ} {M : ℝ} (hv : ∀ y, v y ≤ M) {x : S}
    (hi : Integrable v (κ x)) (hm : M ≤ ∫ y, v y ∂κ x) : ∀ᵐ y ∂κ x, v y = M := by
  apply (integral_eq_iff_of_ae_le hi (integrable_const M) (ae_of_all _ hv)).mp
  exact le_antisymm (integral_mono hi (integrable_const M) hv) (by simpa using hm)

-- The escape probability vanishes at the target and is harmonic everywhere else.
-- Penalizing it by an arbitrarily small multiple of the drift function makes a positive
-- maximum outside the exceptional set impossible, without any moment assumption inside it.
private lemma escape_eq_zero (hi : Kernel.IsIrreducible Measure.count κ) (o : S)
    (E : Finset S) (f : S → ℝ≥0) (hd : ∀ x ∉ E, stepMean κ f x ≤ (f x : ℝ≥0∞))
    (hs : ∀ r : ℝ≥0, 0 < r → {x : S | f x ≤ r}.Finite)
    (g : S → ℝ) (hg : ∀ x, g x ∈ Icc 0 1) (ho : g o = 0)
    (harm : ∀ x ≠ o, g x = ∫ y, g y ∂κ x) (y : S) : g y = 0 := by
  classical
  have ig (x : S) : Integrable g (κ x) := Integrable.of_bound
    (measurable_of_countable g).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hg z).1] using (hg z).2)
  obtain ⟨p, _, hp⟩ := (insert o E).exists_max_image g (Finset.insert_nonempty o E)
  have global (x : S) : g x ≤ g p := by
    by_contra! hx
    let ε := (g x - g p) / (2 * ((f x : ℝ) + 1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hx) (by positivity)
    let v := fun z ↦ g z - ε * (f z : ℝ)
    have hvx : g p < v x := by
      have he : ε * (2 * ((f x : ℝ) + 1)) = g x - g p :=
        div_mul_cancel₀ _ (by positivity)
      dsimp only [v]; nlinarith [mul_nonneg hε.le (f x).coe_nonneg]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn0 : 0 < n := by exact_mod_cast (lt_trans (by positivity : 0 < 1 / ε) hn)
    let D := (hs (n : ℝ≥0) (by exact_mod_cast hn0)).toFinset
    have inD (z : S) (hz : g p < v z) : z ∈ D := by
      have h₁ : ε * (f z : ℝ) ≤ 1 := by dsimp only [v] at hz; linarith [(hg z).2, (hg p).1]
      have h₂ := (div_lt_iff₀ hε).mp hn
      have h₃ : (f z : ℝ) ≤ n := by nlinarith [h₁, h₂, hε]
      simp only [D, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact_mod_cast h₃
    obtain ⟨q, _, hq⟩ := D.exists_max_image v ⟨x, inD x hvx⟩
    have hq' := hvx.trans_le (hq x (inD x hvx))
    have hmax (z : S) : v z ≤ v q := by
      by_cases h : g p < v z
      · exact hq z (inD z h)
      · linarith
    have hout (z : S) (hz : v z = v q) : z ∉ insert o E := by
      intro hm; have h := hp z hm
      have hv : v z ≤ g z := sub_le_self _ (mul_nonneg hε.le (f z).coe_nonneg)
      linarith
    have cl (z : S) (hz : v z = v q) : ∀ᵐ t ∂κ z, v t = v q := by
      have he := hout z hz
      have hne : z ≠ o := fun e ↦ he (e ▸ Finset.mem_insert_self ..)
      have hstep := hd z fun h ↦ he (Finset.mem_insert_of_mem h)
      have hdr : ∫⁻ t, (f t : ℝ≥0∞) ∂κ z ≤ (f z : ℝ≥0∞) := by
        simpa only [stepMean_eq_tsum, lintegral_countable', mul_comm] using hstep
      have fint : Integrable (fun t ↦ (f t : ℝ)) (κ z) :=
        integrable_toReal_of_lintegral_ne_top (f := fun t ↦ (f t : ℝ≥0∞))
          (measurable_of_countable _).aemeasurable (hdr.trans_lt ENNReal.coe_lt_top).ne
      have hav := (lintegral_coe_le_coe_iff_integral_le fint).mp hdr
      apply maximum_closed hmax ((ig z).sub (fint.const_mul ε))
      rw [← hz]; dsimp only [v]; rw [integral_sub (ig z) (fint.const_mul ε), integral_const_mul,
        ← harm z hne]; nlinarith [mul_le_mul_of_nonneg_left hav hε.le]
    exact hout o (closed_eq_univ hi (T := {t | v t = v q}) q rfl cl o) (Finset.mem_insert_self ..)
  by_contra h
  have hpos : 0 < g p := (lt_of_le_of_ne (hg y).1 (Ne.symm h)).trans_le (global y)
  have cl (z : S) (hz : g z = g p) : ∀ᵐ t ∂κ z, g t = g p := by
    have hne : z ≠ o := by rintro rfl; linarith
    exact maximum_closed global (ig z) (by rw [← harm z hne, hz])
  have heq : g o = g p := closed_eq_univ hi (T := {t | g t = g p}) p rfl cl o
  linarith

open MathlibExt.Probability.MarkovChainPath MathlibExt.Probability.MarkovPropertyChain
open MathlibExt.Probability.MarkovChainChapmanKolmogorov.IsMarkovChain

/-- **Foster's recurrence criterion.** An irreducible Markov chain on a countable state space
with measurable singletons is recurrent if a nonnegative function has finite sublevel sets at
all positive levels and its one-step expectation is at most its present value outside a finite
set. No drift inequality is required at states in the exceptional set. Recurrence means that
from each initial state the chain returns there at a strictly positive time almost surely.

Source: P. J. Fitzsimmons, *Foster–Liapunov Criterion*, Math 280C (2012),
[Theorem 1, pp. 2–3](https://mathweb.ucsd.edu/~pfitz/downloads/courses/spring12/math280c/foster.pdf#page=2). -/
theorem foster_recurrent {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (irreducible : Kernel.IsIrreducible Measure.count κ) (exceptional : Finset S) (f : S → ℝ≥0)
    (drift : ∀ x ∉ exceptional, stepMean κ f x ≤ (f x : ℝ≥0∞))
    (finite_sublevels : ∀ r : ℝ≥0, 0 < r → {x : S | f x ≤ r}.Finite) : IsRecurrent κ := by
  classical
  rw [isRecurrent_iff]; intro o
  let _ : Nonempty S := ⟨o⟩
  let P := fun x ↦ markovChainMeasure κ (Measure.dirac x)
  let U : Set (ℕ → S) := {ω | ∀ n, ω n ≠ o}
  let Y : (ℕ → S) → ℝ := U.indicator 1
  let g := fun x ↦ (P x).real U
  have hU : MeasurableSet U := by
    change MeasurableSet {ω : ℕ → S | ∀ n, ω n ≠ o}
    simp only [Set.ofPred_forall]; exact MeasurableSet.iInter fun n : ℕ ↦
      (measurableSet_eq_fun (measurable_pi_apply n : Measurable (fun ω : ℕ → S ↦ ω n))
        (measurable_const (a := o))).compl
  have hY : Measurable Y := measurable_const.indicator hU
  have hYb : ∀ ω, |Y ω| ≤ 1 := by intro ω; by_cases h : ω ∈ U <;> simp [Y, h]
  have hg (x : S) : g x ∈ Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have tail (ω : ℕ → S) : shiftPath 1 ω ∈ U ↔ ω ∉ returnPaths o := by
    change (∀ n : ℕ, ω (1 + n) ≠ o) ↔ _
    simp [mem_returnPaths, Nat.add_comm]
  have first (x : S) : (P x).real (returnPaths o)ᶜ = ∫ z, g z ∂κ x := by
    have h := markov_setIntegral_shift S (Measure.dirac x) κ Y hY ⟨1, hYb⟩ 1 univ .univ
    simp only [setIntegral_univ] at h
    have hL : (Y ∘ shiftPath 1) = (returnPaths o)ᶜ.indicator (1 : (ℕ → S) → ℝ) := by
      funext ω; by_cases hω : ω ∈ returnPaths o <;> simp [Y, Set.indicator, tail, hω]
    have hR (z : S) : markovExpectation S κ Y z = g z := integral_indicator_one hU
    have hlaw : HasLaw (fun ω : ℕ → S ↦ ω 1) (κ x) (P x) := by
      refine ⟨(measurable_pi_apply 1).aemeasurable, ?_⟩
      simpa only [Nat.zero_add, markovChainMeasure_initial_distribution, pow_one,
        Measure.dirac_bind κ.measurable] using
        (isMarkovChain_markovChainMeasure κ (Measure.dirac x)).map_eq_bind_pow 0 1
    rw [hL, integral_indicator_one (measurableSet_returnPaths o).compl] at h
    simp only [hR] at h
    exact h.trans (hlaw.integral_comp (measurable_of_countable g).aestronglyMeasurable)
  have h0 : g o = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top (P o) U)).mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_eval_zero_markovChainMeasure_dirac κ o] with ω hω
    exact fun h ↦ h 0 hω
  have harm (x : S) (hx : x ≠ o) : g x = ∫ z, g z ∂κ x := by
    rw [← first x]; apply congrArg ENNReal.toReal; apply measure_congr
    filter_upwards [ae_eval_zero_markovChainMeasure_dirac κ x] with ω hω
    change (∀ n, ω n ≠ o) ↔ ω ∉ returnPaths o
    rw [mem_returnPaths, not_exists]; exact ⟨fun h n ↦ h _, fun h n ↦ by cases n <;> simp_all⟩
  have hz := escape_eq_zero irreducible o exceptional f drift finite_sublevels g hg h0 harm
  apply (prob_compl_eq_zero_iff (measurableSet_returnPaths o)).mp
  apply (measureReal_eq_zero_iff (measure_ne_top (P o) _)).mp
  rw [first, show g = 0 by funext z; exact hz z]; simp

end MarkovChainRecurrence
