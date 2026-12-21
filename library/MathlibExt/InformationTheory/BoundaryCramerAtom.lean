/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BigOperators ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {B : ℝ}

/- With an almost-sure upper bound, reaching the endpoint in a sum requires
every coordinate to reach it. The product law also gives the empty-sample
case, with probability one. -/
private theorem endpoint_product_mass
    (hB : ∀ᵐ ω ∂μ, X ω ≤ B) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ))
        {x : Fin n → Ω | (n : ℝ) * B ≤ ∑ i, X (x i)} =
      (μ {ω | X ω = B}) ^ n := by
  classical
  let ν := Measure.pi (fun _ : Fin n => μ)
  let A : Set Ω := {ω | X ω = B}
  have hall : ∀ᵐ x ∂ν, ∀ i : Fin n, X (x i) ≤ B := by
    refine ae_all_iff.mpr fun i => ?_
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hB
  calc
    ν {x : Fin n → Ω | (n : ℝ) * B ≤ ∑ i, X (x i)} =
        ν (Set.univ.pi (fun _ : Fin n => A)) := by
      apply measure_congr
      filter_upwards [hall] with x hx
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, A]
      constructor
      · intro h i
        have hz : (∑ j : Fin n, (B - X (x j))) ≤ 0 := by
          simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] using (sub_nonpos.mpr h)
        have hi : B - X (x i) ≤ ∑ j : Fin n, (B - X (x j)) :=
          Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hx j)) (Finset.mem_univ i)
        exact le_antisymm (hx i) (sub_nonpos.mp (hi.trans hz))
      · intro h
        simp [h, nsmul_eq_mul]
    _ = (μ {ω | X ω = B}) ^ n := by
      simp [ν, A, Measure.pi_pi]

/-- **Cramér's rate at an upper support endpoint is determined by its atom.**
Let $X$ be a measurable
real random variable on a probability space, let $X\le B$ almost surely, and
put $p=\Pr(X=B)$. For every sample size $n$, the probability that the sum of
$n$ independent copies is at least $nB$ is $p^n$.

Write $\psi(t)=\log\mathbb E[\exp(tX)]$ on the domain of finite exponential
moments. If $p>0$, then $\psi(t)-tB$ tends to $\log p$ as $t\to+\infty$,
and the least upper bound of $tB-\psi(t)$ over that domain is $-\log p$.
If $p=0$, the centered log moment tends to $-\infty$ and the same set of
conjugate values is unbounded above.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.14(c), (III.3), p. 332, asks to compare the conjugate
and the endpoint tail exponent. The formulation for any almost-sure upper bound, without
requiring finite moments at negative tilts, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem boundary_cramer_atom (hX : Measurable X) (hB : ∀ᵐ ω ∂μ, X ω ≤ B) :
    let p := μ.real {ω | X ω = B}
    let S := (fun t : ℝ => t * B - cgf X μ t) '' integrableExpSet X μ
    (∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => μ))
          {x : Fin n → Ω | (n : ℝ) * B ≤ ∑ i, X (x i)} =
        (μ {ω | X ω = B}) ^ n) ∧
    (0 < p →
      Tendsto (fun t : ℝ => cgf X μ t - t * B) atTop (𝓝 (Real.log p)) ∧
      IsLUB S (-Real.log p)) ∧
    (p = 0 →
      Tendsto (fun t : ℝ => cgf X μ t - t * B) atTop atBot ∧
      ¬ BddAbove S) := by
  classical
  let A : Set Ω := {ω | X ω = B}
  let p := μ.real A
  let F : ℝ → Ω → ℝ := fun t ω => Real.exp (t * (X ω - B))
  let Z : ℝ → ℝ := fun t => ∫ ω, F t ω ∂μ
  let S := (fun t : ℝ => t * B - cgf X μ t) '' integrableExpSet X μ
  have hA : MeasurableSet A := hX (measurableSet_singleton B)
  have hmass : (∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ) = p := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  -- The original (uncentered) MGF is finite throughout the right half-line.
  have hdom (t : ℝ) (ht : 0 ≤ t) : t ∈ integrableExpSet X μ := by
    change Integrable (fun ω => Real.exp (t * X ω)) μ
    refine Integrable.of_bound ((measurable_const.mul hX).exp.aestronglyMeasurable)
      (Real.exp (t * B)) ?_
    filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
  -- The indicator is the pointwise limit; below B the exponent tends to -∞.
  have hpt : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => F t ω) atTop
      (𝓝 (A.indicator (fun _ : Ω => (1 : ℝ)) ω)) := by
    filter_upwards [hB] with ω hω
    by_cases he : X ω = B
    · have hm : ω ∈ A := he
      simp [F, Set.indicator_of_mem hm, he]
    · have hm : ω ∉ A := he
      rw [Set.indicator_of_notMem hm]
      have hn : X ω - B < 0 := sub_neg.mpr (lt_of_le_of_ne hω he)
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_mul_const_of_neg hn)
  have hlim : Tendsto Z atTop (𝓝 p) := by
    change Tendsto (fun t : ℝ => ∫ ω, F t ω ∂μ) atTop (𝓝 p)
    rw [← hmass]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
      ?_ ?_ (integrable_const 1) hpt
    · exact Eventually.of_forall fun t =>
        (measurable_const.mul (hX.sub measurable_const)).exp.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [hB] with ω hω
      change ‖Real.exp (t * (X ω - B))‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (t * (X ω - B)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hω))
        _ = 1 := Real.exp_zero
  -- Recover the ordinary cumulant generating function on its actual domain.
  have hfac (t : ℝ) :
      F t = fun ω => Real.exp (-(t * B)) * Real.exp (t * X ω) := by
    funext ω
    change Real.exp (t * (X ω - B)) = _
    rw [← Real.exp_add]
    congr 1; ring
  have hZ (t : ℝ) : Z t = Real.exp (-(t * B)) * mgf X μ t := by
    change (∫ ω, F t ω ∂μ) = _
    rw [hfac, integral_const_mul]
    rfl
  have hlog (t : ℝ) (ht : t ∈ integrableExpSet X μ) :
      cgf X μ t - t * B = Real.log (Z t) := by
    rw [hZ, Real.log_mul (Real.exp_pos _).ne' (mgf_pos ht).ne', Real.log_exp]
    change Real.log (mgf X μ t) - t * B = -(t * B) + Real.log (mgf X μ t)
    ring
  have heq : (fun t : ℝ => Real.log (Z t)) =ᶠ[atTop]
      (fun t => cgf X μ t - t * B) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hlog t (hdom t ht)).symm
  -- At every finite tilt, the atom already contributes p to the centered MGF.
  have hlower (t : ℝ) (ht : t ∈ integrableExpSet X μ) : p ≤ Z t := by
    have hi : Integrable (F t) μ := by
      rw [hfac]
      exact (show Integrable (fun ω => Real.exp (t * X ω)) μ from ht).const_mul _
    rw [← hmass]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hA) hi
    intro ω
    by_cases hω : ω ∈ A
    · have he : X ω = B := hω
      simp [Set.indicator_of_mem hω, F, he]
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  refine ⟨fun n => endpoint_product_mass hB n, ?_, ?_⟩
  · intro hp
    have hp' : 0 < p := hp
    have hc : Tendsto (fun t : ℝ => cgf X μ t - t * B) atTop (𝓝 (Real.log p)) :=
      (hlim.log hp'.ne').congr' heq
    refine ⟨hc, ?_⟩
    change IsLUB S (-Real.log p)
    constructor
    · rintro _ ⟨t, ht, rfl⟩
      have h := Real.log_le_log hp' (hlower t ht)
      linarith only [h, hlog t ht]
    · intro u hu
      have hc' : Tendsto (fun t : ℝ => t * B - cgf X μ t) atTop (𝓝 (-Real.log p)) := by
        simpa only [neg_sub] using hc.neg
      apply le_of_tendsto hc'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hu (show t * B - cgf X μ t ∈ S from ⟨t, hdom t ht, rfl⟩)
  · intro hp
    have hp' : p = 0 := hp
    have hright : Tendsto Z atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hp' ▸ hlim, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change 0 < Z t
      rw [hZ]
      exact mul_pos (Real.exp_pos _) (mgf_pos (hdom t ht))
    have hc : Tendsto (fun t : ℝ => cgf X μ t - t * B) atTop atBot :=
      (Real.tendsto_log_nhdsGT_zero.comp hright).congr' heq
    refine ⟨hc, ?_⟩
    change ¬ BddAbove S
    rintro ⟨u, hu⟩
    have hev : ∀ᶠ t : ℝ in atTop, cgf X μ t - t * B < -u :=
      hc.eventually (eventually_lt_atBot (-u))
    obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists
    have hle : t * B - cgf X μ t ≤ u := hu ⟨t, hdom t ht, rfl⟩
    linarith

end InformationTheory
