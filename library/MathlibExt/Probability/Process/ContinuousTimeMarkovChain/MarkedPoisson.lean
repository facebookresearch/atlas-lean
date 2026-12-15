/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import MathlibExt.Probability.Process.IteratedRandomMap
public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Uniformization of iterated random maps

An independent Poisson clock changes the time of an iterated random map. Its finite-dimensional
probabilities are those of the matrix-exponential semigroup with generator `r • (P - 1)`.
The proof first fixes the numbers of marks in each observation interval, then averages against
the independent Poisson increment laws. Empty intervals are allowed.
-/

public section

open MeasureTheory Finset Set Function
open scoped NNReal ENNReal

namespace ProbabilityTheory.IteratedRandomMap

variable {S D : Type*} [MeasurableSpace D]

/-- **One-mark transition matrix.** The entry at `(x, y)` is `μ.real` of the set of marks for which
the update from `x` returns `y`. For a probability measure `μ` and a measurable update into finitely
many discrete states, row `x` is the law of the state after applying a fresh mark at `x`.

Source: introduced here for finite-state iterated random maps. -/
noncomputable def markTransition (μ : Measure D) (f : S → D → S) : Matrix S S ℝ :=
  fun x y ↦ μ.real {d | f x d = y}

/-- **Entries of the one-mark transition matrix.** The entry at `(x, y)` is `μ.real` of the set of
marks for which the update from `x` returns `y`. For a probability measure `μ` and a measurable
update into a space with measurable singletons, this is the probability that the update from `x`
returns `y`.

Source: derived here from `markTransition`. -/
theorem markTransition_apply (μ : Measure D) (f : S → D → S) (x y : S) :
    markTransition μ f x y = μ.real {d | f x d = y} := by
  simp only [markTransition]

/-- **Rate matrix of a Poisson-clocked random map.** Subtracting the identity from the one-mark
transition and scaling by the clock rate gives a rate matrix. The diagonal includes the possibility
that an event leaves the state unchanged.

Source: derived here from finite additivity of the mark law. -/
theorem isRateMatrix_smul_markTransition_sub_one [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Fintype S] [DecidableEq S] (μ : Measure D) [IsProbabilityMeasure μ]
    {f : S → D → S} (hf : Measurable (fun p : S × D ↦ f p.1 p.2)) (r : ℝ≥0) :
    IsRateMatrix ((r : ℝ) • (markTransition μ f - 1)) := by
  constructor
  · intro x y hxy
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply_ne hxy,
      sub_zero, markTransition_apply]
    exact mul_nonneg r.coe_nonneg ENNReal.toReal_nonneg
  · intro x
    have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
    have hrow : ∑ y, markTransition μ f x y = 1 := by
      calc
        _ = μ.real (f x ⁻¹' (↑(Finset.univ : Finset S) : Set S)) :=
          sum_measureReal_preimage_singleton (μ := μ) Finset.univ
            (fun y _ ↦ hfx (measurableSet_singleton y))
        _ = 1 := by simp [measureReal_def]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, Matrix.sub_apply,
      Finset.sum_sub_distrib, Matrix.one_apply, Fintype.sum_ite_eq, hrow, sub_self, mul_zero]

private def cumulative : {n : ℕ} → (Fin n → ℕ) → Fin (n + 1) → ℕ
  | 0, _ => fun _ ↦ 0
  | _ + 1, d => Fin.cons 0 fun k ↦ d 0 + cumulative (fun j ↦ d j.succ) k

private lemma cumulative_zero {n : ℕ} (d : Fin n → ℕ) : cumulative d 0 = 0 := by
  cases n <;> rfl

private lemma cumulative_step {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
    cumulative d k.succ = cumulative d k.castSucc + d k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · change d 0 + cumulative (fun j ↦ d j.succ) 0 = 0 + d 0
      rw [cumulative_zero, add_zero, zero_add]
    · change d 0 + cumulative (fun j ↦ d j.succ) l.succ =
        (d 0 + cumulative (fun j ↦ d j.succ) l.castSucc) + d l.succ
      rw [ih, add_assoc]

omit [MeasurableSpace D] in
private lemma run_add (f : S → D → S) (x : S) (w : ℕ → D) (a b : ℕ) :
    run f x w (a + b) = run f (run f x w a) (fun k ↦ w (a + k)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, run_succ, run_succ, ih]

section Marks

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype S] [DecidableEq S]
  (μ : Measure D) [IsProbabilityMeasure μ] {f : S → D → S}
  (hf : Measurable (fun p : S × D ↦ f p.1 p.2))

include hf in
private lemma measureReal_run_eq_pow (x y : S) (n : ℕ) :
    (pathMeasure μ).real {w | run f x w n = y} = (markTransition μ f ^ n) x y := by
  classical
  induction n generalizing y with
  | zero =>
    by_cases h : x = y <;> simp [h]
  | succ n ih =>
    let V : S → ℝ≥0∞ := ({y} : Set S).indicator (fun _ ↦ 1)
    have hV : Measurable V := measurable_const.indicator (measurableSet_singleton y)
    let G : S → ℝ≥0∞ := fun s ↦ μ {d | f s d = y}
    have hG : Measurable G := measurable_of_countable G
    have hstep (s : S) : (∫⁻ d, V (f s d) ∂μ) = G s := by
      have hfs : Measurable (f s) := hf.comp (measurable_const.prodMk measurable_id)
      have hpre : f s ⁻¹' {y} = {d | f s d = y} := by ext d; simp
      change (∫⁻ d, ({y} : Set S).indicator (fun _ ↦ 1) (f s d) ∂μ) = μ {d | f s d = y}
      rw [lintegral_indicator_const_comp hfs (measurableSet_singleton y), one_mul, hpre]
    have hnext : (∫⁻ w, V (run f x w (n + 1)) ∂pathMeasure μ) =
        pathMeasure μ {w | run f x w (n + 1) = y} := by
      have hpre : (fun w ↦ run f x w (n + 1)) ⁻¹' {y} =
          {w | run f x w (n + 1) = y} := by ext w; simp
      change (∫⁻ w, ({y} : Set S).indicator (fun _ ↦ 1) (run f x w (n + 1)) ∂pathMeasure μ) = _
      rw [lintegral_indicator_const_comp (measurable_run hf x (n + 1))
        (measurableSet_singleton y), one_mul, hpre]
    rw [measureReal_def, ← hnext, lintegral_run_succ μ hf x hV]
    simp_rw [hstep]
    rw [← lintegral_map hG (measurable_run hf x n), lintegral_fintype,
      ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (measure_ne_top μ _)
        (measure_ne_top ((pathMeasure μ).map (fun w ↦ run f x w n)) _)),
      pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, Measure.map_apply (measurable_run hf x n) (measurableSet_singleton s)]
    change markTransition μ f s y * (pathMeasure μ).real {w | run f x w n = s} = _
    rw [ih s, mul_comm]

omit [DiscreteMeasurableSpace S] [Fintype S] [DecidableEq S] in
include hf in
private lemma indep_run_tail (x : S) (a : ℕ) :
    IndepFun (fun w : ℕ → D ↦ run f x w a) (fun (w : ℕ → D) k ↦ w (a + k))
      (pathMeasure μ) := by
  classical
  obtain ⟨d₀⟩ := nonempty_of_isProbabilityMeasure μ
  let finish (v : Set.Iio a → D) : ℕ → D := fun i ↦ if hi : i < a then v ⟨i, hi⟩ else d₀
  have hfinish : Measurable finish := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < a
    · simpa only [finish, dite_eq_left hi] using
        (measurable_pi_apply (⟨i, hi⟩ : Set.Iio a) :
          Measurable (fun v : Set.Iio a → D ↦ v ⟨i, hi⟩))
    · simpa only [finish, dite_eq_right hi] using
        (measurable_const : Measurable (fun _ : Set.Iio a → D ↦ d₀))
  let tail (v : Set.Ici a → D) : ℕ → D := fun k ↦ v ⟨a + k, Nat.le_add_right a k⟩
  have htail : Measurable tail := Measurable.of_eval fun k ↦ measurable_pi_apply _
  have h := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ d ↦ d)
    (fun _ ↦ measurable_id)
  have hsep : Disjoint (Set.Iio a) (Set.Ici a) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le_of_gt (Set.mem_Iio.mp h₁)) (Set.mem_Ici.mp h₂)
  have hblocks := h.indepFun_set _ _ hsep (fun k ↦ measurable_pi_apply k)
  have heq : (fun w : ℕ → D ↦ run f x w a) =
      (fun v ↦ run f x (finish v) a) ∘ (fun w (i : Set.Iio a) ↦ w i) := by
    funext w
    exact run_congr f x a fun i hi ↦ by simp only [finish, dite_eq_left hi]
  rw [heq]
  exact hblocks.comp ((measurable_run hf x a).comp hfinish) htail

private def markCylinder {n : ℕ} (f : S → D → S) (d : Fin n → ℕ) (j : Fin (n + 1) → S) :
    Set (ℕ → D) := {w | ∀ k : Fin n, run f (j 0) w (cumulative d k.succ) = j k.succ}

omit [Fintype S] [DecidableEq S] in
include hf in
private lemma measurableSet_markCylinder {n : ℕ} (d : Fin n → ℕ) (j : Fin (n + 1) → S) :
    MeasurableSet (markCylinder f d j) := by
  rw [markCylinder, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k ↦
    (measurable_run hf (j 0) (cumulative d k.succ)) (measurableSet_singleton (j k.succ))

include hf in
private lemma measureReal_markCylinder {n : ℕ} (d : Fin n → ℕ) (j : Fin (n + 1) → S) :
    (pathMeasure μ).real (markCylinder f d j) =
      ∏ k : Fin n, (markTransition μ f ^ d k) (j k.castSucc) (j k.succ) := by
  induction n with
  | zero => simp [markCylinder]
  | succ n ih =>
    let tail : (ℕ → D) → ℕ → D := fun w k ↦ w (d 0 + k)
    let B := markCylinder f (fun k ↦ d k.succ) (fun k ↦ j k.succ)
    have hB : MeasurableSet B := measurableSet_markCylinder hf _ _
    let Y : (ℕ → D) → S := fun w ↦ run f (j 0) w (d 0)
    have hsplit : markCylinder f d j = Y ⁻¹' {j (0 : Fin (n + 1)).succ} ∩ tail ⁻¹' B := by
      ext w
      simp only [markCylinder, mem_ofPred_eq, Fin.forall_fin_succ, mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, B, Y]
      change (run f (j 0) w (d 0 + cumulative (fun k ↦ d k.succ) 0) = j (0 : Fin (n + 1)).succ ∧
        (∀ k : Fin n, run f (j 0) w (d 0 + cumulative (fun l ↦ d l.succ) k.succ) =
          j k.succ.succ)) ↔ _
      rw [cumulative_zero, add_zero]
      simp only [run_add, tail]
      exact and_congr_right fun h ↦ by rw [h]
    have hmap : (pathMeasure μ).map tail = pathMeasure μ :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ)
        (f := fun k ↦ d 0 + k) (add_right_injective _)
    rw [hsplit, measureReal_def, (indep_run_tail μ hf (j 0) (d 0)).measure_inter_preimage_eq_mul
      _ _ (measurableSet_singleton _) hB, ENNReal.toReal_mul,
      ← Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hB, hmap]
    change (pathMeasure μ).real {w | run f (j 0) w (d 0) = j (0 : Fin (n + 1)).succ} *
      (pathMeasure μ).real B = _
    rw [measureReal_run_eq_pow μ hf, ih, Fin.prod_univ_succ]
    rfl

end Marks

/-- **Poisson average of transition powers.** Averaging powers of `P` over the Poisson count of
mean `r * t` yields the transition matrix of `r • (P - 1)` at time `t`. This identity does not
require stochasticity of `P`.

Source: derived here from the matrix exponential series. -/
theorem integral_poissonMeasure_pow_eq_ctmcTransition [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (r t : ℝ≥0) (x y : S) :
    (∫ n : ℕ, (P ^ n) x y ∂poissonMeasure (r * t)) =
      ctmcTransition ((r : ℝ) • (P - 1)) t x y := by
  let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  have hshift : (r : ℝ) • (P - 1) + (r : ℝ) • (1 : Matrix S S ℝ) = (r : ℝ) • P := by
    rw [← smul_add, sub_add_cancel]
  rw [integral_poissonMeasure,
    ctmcTransition_eq_exp_smul_uniformized _ (r : ℝ), hshift, ctmcTransition_smul]
  simp only [NNReal.coe_mul, Matrix.smul_apply, smul_eq_mul, ctmcTransition]
  have h := Pi.hasSum.mp (Pi.hasSum.mp
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (((r : ℝ) * (t : ℝ)) • P)) x) y
  refine Eq.trans ?_ (h.mul_left (Real.exp (-((r : ℝ) * (t : ℝ))))).tsum_eq
  refine tsum_congr fun n ↦ ?_
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
  ring

section Clock

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype S] [DecidableEq S]

/-- **Finite-dimensional laws of a Poisson-clocked random map.** With independent i.i.d. marks
and a rate-`r` Poisson count, the state obtained by reading the iterated map at the count has the
matrix-exponential finite-dimensional laws. The observation grid starts at time zero; the initial
state is `j 0`. The remaining coordinates of `j` specify the event. A nondecreasing grid, including
repeated times, is sufficient.

Source: derived here from independent Poisson increments and the matrix-exponential uniformization
identity. -/
theorem measureReal_run_poisson_fdd (μ : Measure D) [IsProbabilityMeasure μ]
    {f : S → D → S} (hf : Measurable (fun p : S × D ↦ f p.1 p.2))
    {W : ℕ → Ω → D} (hW : ∀ k, HasLaw (W k) μ ν) (hWi : iIndepFun W ν)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r ν)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ W k ω) ν)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht₀ : t 0 = 0) (ht : Monotone t)
    (j : Fin (n + 1) → S) :
    ν.real {ω | ∀ k : Fin n, run f (j 0) (fun l ↦ W l ω) (N (t k.succ) ω) = j k.succ} =
      ∏ k : Fin n, ctmcTransition ((r : ℝ) • (markTransition μ f - 1))
        (↑(t k.succ - t k.castSucc) : ℝ) (j k.castSucc) (j k.succ) := by
  let gap (k : Fin n) := t k.succ - t k.castSucc
  let K (ω : Ω) (k : Fin n) := N (t k.succ) ω - N (t k.castSucc) ω
  let κ (k : Fin n) := poissonMeasure (r * gap k)
  have hlK : HasLaw K (Measure.pi κ) ν :=
    (hN.hasIndepIncrements n t ht).hasLaw_pi fun k ↦ hN.hasLaw_sub (ht k.castSucc_le_succ)
  have hlW : HasLaw (fun ω k ↦ W k ω) (pathMeasure μ) ν :=
    hWi.hasLaw_infinitePi hW (.of_eval fun k ↦ (hW k).aemeasurable)
  let increments (u : ℝ≥0 → ℕ) (k : Fin n) := u (t k.succ) - u (t k.castSucc)
  have hmI : Measurable increments := Measurable.of_eval fun k ↦
    (measurable_pi_apply (t k.succ)).sub (measurable_pi_apply (t k.castSucc))
  have hiK : IndepFun K (fun ω k ↦ W k ω) ν := hind.comp hmI measurable_id
  have hJoint := hiK.hasLaw_prod hlK hlW
  have hCount : ∀ᵐ ω ∂ν, ∀ e : Fin (n + 1), N (t e) ω = cumulative (K ω) e := by
    filter_upwards [hN.ae_zero, hN.ae_monotone] with ω h₀ hmono
    intro e
    induction e using Fin.induction with
    | zero => rw [ht₀, h₀, cumulative_zero]
    | succ k ih =>
      rw [cumulative_step, ← ih]
      exact (Nat.add_sub_of_le (hmono (ht k.castSucc_le_succ))).symm
  let E : Set ((Fin n → ℕ) × (ℕ → D)) := {p | p.2 ∈ markCylinder f p.1 j}
  have hE : MeasurableSet E := by
    change MeasurableSet {p : (Fin n → ℕ) × (ℕ → D) |
      ∀ k : Fin n, run f (j 0) p.2 (cumulative p.1 k.succ) = j k.succ}
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ measurableSet_eq_fun ?_ measurable_const
    exact measurable_from_prod_countable_right fun d ↦ measurable_run hf (j 0)
      (cumulative d k.succ)
  have hEvent : {ω | ∀ k : Fin n, run f (j 0) (fun l ↦ W l ω) (N (t k.succ) ω) = j k.succ}
      =ᵐ[ν] {ω | (K ω, fun l ↦ W l ω) ∈ E} := by
    filter_upwards [hCount] with ω hω
    simp only [E, markCylinder, Set.mem_ofPred_eq, hω]
  have hMix : ν.real {ω | (K ω, fun l ↦ W l ω) ∈ E} =
      ∫ d, (pathMeasure μ).real (markCylinder f d j) ∂(Measure.pi κ) := by
    have hpush : ν {ω | (K ω, fun l ↦ W l ω) ∈ E} =
        ((Measure.pi κ).prod (pathMeasure μ)) E :=
      hJoint.measure_eq (p := fun p ↦ p ∈ E) hE
    rw [measureReal_def, hpush, Measure.prod_apply hE]
    exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun d ↦ measure_lt_top (pathMeasure μ) _)).symm
  calc
    _ = ν.real {ω | (K ω, fun l ↦ W l ω) ∈ E} :=
      congrArg ENNReal.toReal (measure_congr hEvent)
    _ = ∫ d, (pathMeasure μ).real (markCylinder f d j) ∂(Measure.pi κ) := hMix
    _ = ∫ d : Fin n → ℕ, ∏ k, (markTransition μ f ^ d k) (j k.castSucc) (j k.succ)
          ∂(Measure.pi κ) := by simp only [measureReal_markCylinder μ hf]
    _ = ∏ k : Fin n, ctmcTransition ((r : ℝ) • (markTransition μ f - 1))
        (↑(gap k) : ℝ) (j k.castSucc) (j k.succ) := by
      let g (k : Fin n) (m : ℕ) := (markTransition μ f ^ m) (j k.castSucc) (j k.succ)
      calc
        _ = ∏ k, ∫ m, g k m ∂κ k := integral_fintype_prod_eq_prod (μ := κ) g
        _ = _ := Finset.prod_congr rfl fun k _ ↦
          integral_poissonMeasure_pow_eq_ctmcTransition _ r (gap k) _ _

end Clock

end ProbabilityTheory.IteratedRandomMap
