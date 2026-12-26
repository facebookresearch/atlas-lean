/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.InfinitelyDivisible
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Panjer recursion for a random sum of nonnegative integer jumps

Use the count law bound to the convolution powers of the jump law. A formal derivative
handles one fixed convolution power. Only then do we average over the count, so no moment
bound on either distribution or substitution of infinite formal series is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset PowerSeries HasAntidiagonal
open scoped NNReal ENNReal PowerSeries MeasureTheory
namespace ProbabilityTheory.Panjer

private abbrev mass (μ : Measure ℕ) (i : ℕ) := μ.real {i}
private abbrev c (ν : Measure ℕ) (k n : ℕ) := mass (ν.convPow k) n
private abbrev agg (p ν : Measure ℕ) (n : ℕ) := mass (p.bind ν.convPow) n
private abbrev series (ν : Measure ℕ) : ℝ⟦X⟧ := PowerSeries.mk (mass ν)

private lemma coeff_mul' (u v : ℝ⟦X⟧) (n : ℕ) :
    coeff n (u * v) = ∑ j ∈ range (n + 1), coeff j u * coeff (n - j) v := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i u * coeff j v)]

private lemma coeff_pow (ν : Measure ℕ) [IsProbabilityMeasure ν] (k n : ℕ) :
    coeff n (series ν ^ k) = c ν k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, c, Measure.convPow_zero]; by_cases hn : n = 0 <;>
      simp [hn, coeff_one, mass, measureReal_def]
  | succ k ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := ν) k
    rw [pow_succ', c, Measure.convPow_succ, Measure.conv_comm]
    have he : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n} = ↑(antidiagonal n) := by ext x; simp
    rw [coeff_mul, mass, measureReal_def, Measure.conv,
      Measure.map_apply (by fun_prop) .of_discrete,
      he, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    apply sum_congr rfl; rintro ⟨i, j⟩ _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, ih, coeff_mk]; rfl

private lemma parts (ν : Measure ℕ) [IsProbabilityMeasure ν] (k s : ℕ) :
    c ν (k + 1) (s + 1) = mass ν 0 * c ν k (s + 1) +
      ∑ j ∈ range (s + 1), mass ν (j + 1) * c ν k (s - j) := by
  simp_rw [← coeff_pow]; rw [pow_succ', coeff_mul', Finset.sum_range_succ']; simp [series]
  ring

private lemma weighted (ν : Measure ℕ) [IsProbabilityMeasure ν] (k s : ℕ) :
    ((s : ℝ) + 1) * c ν (k + 1) (s + 1) = ((k : ℝ) + 1) *
      ∑ j ∈ range (s + 1), ((j : ℝ) + 1) * mass ν (j + 1) * c ν k (s - j) := by
  have he := congrArg (coeff (R := ℝ) s) (PowerSeries.derivative_pow (series ν) (k + 1))
  rw [coeff_derivative, Nat.add_sub_cancel, mul_assoc, coeff_natCast_mul,
    mul_comm (series ν ^ k), coeff_mul'] at he
  simp only [coeff_derivative, coeff_mk, coeff_pow, Nat.cast_add_one] at he
  simpa only [mul_comm (c ν (k + 1) (s + 1)), mul_comm (mass ν _) (_ + 1)] using he

private lemma mass_total (μ : Measure ℕ) [IsProbabilityMeasure μ] : HasSum (mass μ) 1 := by
  have he : (∑' k, (μ.toPMF k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ μ.toPMF.apply_ne_top k), PMF.tsum_coe, ENNReal.toReal_one]
  rw [← he]; exact (ENNReal.summable_toReal (f := (μ.toPMF : ℕ → ℝ≥0∞))
    (by rw [PMF.tsum_coe]; simp)).hasSum

private lemma mix (p ν : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure ν] (n : ℕ) :
    HasSum (fun k ↦ mass p k * c ν k n) (agg p ν n) := by
  have (k : ℕ) := Measure.isProbabilityMeasure_convPow (ν := ν) k
  have hs := (mass_total p).summable
  have H : Summable (fun k ↦ mass p k * c ν k n) := hs.of_nonneg_of_le
    (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)
  apply H.hasSum_iff.2; rw [agg, mass, measureReal_def, Measure.bind_apply .of_discrete
    measurable_from_nat.aemeasurable, lintegral_countable',
    ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness)]
  exact tsum_congr fun k ↦ by rw [ENNReal.toReal_mul]; exact mul_comm ..

private lemma row (p ν : Measure ℕ) [IsProbabilityMeasure ν] {a b : ℝ}
    (hp : ∀ k : ℕ, mass p (k + 1) = (a + b / ((k : ℝ) + 1)) * mass p k) (k s : ℕ) :
    ((s : ℝ) + 1) * (mass p (k + 1) * c ν (k + 1) (s + 1)) =
      a * ((s : ℝ) + 1) * mass ν 0 * (mass p k * c ν k (s + 1)) +
      ∑ j ∈ range (s + 1), (a * ((s : ℝ) + 1) + b * ((j : ℝ) + 1)) * mass ν (j + 1) *
        (mass p k * c ν k (s - j)) := by
  let u := (s : ℝ) + 1; let v := (k : ℝ) + 1
  have hv : v ≠ 0 := by dsimp [v]; positivity
  calc _ = a * u * mass p k * c ν (k + 1) (s + 1) +
        (b * mass p k / v) * (u * c ν (k + 1) (s + 1)) := by
             rw [hp]; dsimp [u, v]; ring
       _ = _ := by
             rw [weighted, parts, mul_add, mul_sum, ← mul_assoc _ _ (∑ _ ∈ _, _),
               div_mul_cancel₀ _ hv,
               mul_sum, add_assoc, ← sum_add_distrib]
             congr 1
             · ring
             · apply sum_congr rfl; intro j _; ring

/-- **Panjer recursion with zero-sized jumps.**
Let $p_k$ be the count probabilities, $f_j$ the probabilities of nonnegative integer jump
sizes, and $g_s$ the mass at $s$ of the count mixture of their convolution powers. If
$p_{k+1}=(a+b/(k+1))p_k$, then $g_0=\mathbb E[f_0^N]$ and, for $s\ge1$,
$s(1-af_0)g_s=\sum_{j=1}^s(as+bj)f_jg_{s-j}$. This identity involves no division by
$1-af_0$ and does not require finite moments.

Sources:
- H. H. Panjer, *Recursive Evaluation of a Family of Compound Distributions*,
  [§§2–3, (1), (5)–(6), pp. 22–25](https://doi.org/10.1017/S0515036100006796), for positive
  integer jumps, where the zero mass of the aggregate equals that of the count.
- B. Sundt and W. S. Jewell, *Further Results on Recursive Evaluation of Compound Distributions*,
  [§6, (6.1)–(6.3), pp. 37–38](https://doi.org/10.1017/S0515036100006802), for jump laws
  allowing zero, including the zero-mass initialization. -/
public theorem compound_recursion (p ν : Measure ℕ)
    [IsProbabilityMeasure p] [IsProbabilityMeasure ν]
    {a b : ℝ} (hp : ∀ k : ℕ, p.real {k + 1} = (a + b / ((k : ℝ) + 1)) * p.real {k}) :
    let g (n : ℕ) := (p.bind ν.convPow).real {n}
    g 0 = MathlibExt.Probability.pgf id p (ν.real {0}) ∧
    ∀ s : ℕ, ((s : ℝ) + 1) * (1 - a * ν.real {0}) * g (s + 1) =
      ∑ j ∈ range (s + 1), (a * ((s : ℝ) + 1) + b * ((j : ℝ) + 1)) *
        ν.real {j + 1} * g (s - j) := by
  intro g; constructor
  · have hz k : c ν k 0 = mass ν 0 ^ k := by
      rw [← coeff_pow, coeff_zero_eq_constantCoeff, map_pow]; rfl
    change agg p ν 0 = _
    rw [MathlibExt.Probability.pgf_eq_tsum id p measurable_id (by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one), ← (mix p ν 0).tsum_eq]
    apply tsum_congr; intro k; rw [hz]; change _ = _ * p.real {k}; ring
  · intro s
    let u := (s : ℝ) + 1
    have H := (mix p ν (s + 1)).mul_left u
    have hzero : c ν 0 (s + 1) = 0 := by simp [c, mass, Measure.convPow_zero, measureReal_def]
    have shift : HasSum (fun k : ℕ ↦ u * (mass p (k + 1) * c ν (k + 1) (s + 1)))
        (u * g (s + 1)) := by
      apply (hasSum_nat_add_iff (f := fun k ↦ u * (mass p k * c ν k (s + 1))) 1).2
      simpa only [sum_range_one, hzero, mul_zero, add_zero] using H
    let W (j : ℕ) := (a * u + b * ((j : ℝ) + 1)) * mass ν (j + 1)
    have rhs := ((mix p ν (s + 1)).mul_left (a * u * mass ν 0)).add
      (hasSum_sum (s := range (s + 1)) (fun j _ ↦ (mix p ν (s - j)).mul_left (W j)))
    have he := shift.unique (rhs.congr_fun fun k ↦ row p ν hp k s)
    change u * g (s + 1) = a * u * mass ν 0 * g (s + 1) + ∑ j ∈ range (s + 1), W j * g (s - j) at he
    change u * (1 - a * mass ν 0) * g (s + 1) = _; linarith

private abbrev G (r : ℝ≥0) (ν : Measure ℕ) := (poissonMeasure r).bind ν.convPow
private abbrev h (r : ℝ≥0) (ν : Measure ℕ) (j : ℕ) := (r : ℝ) * ν.real {j + 1}

private lemma poisson_rec (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν] (s : ℕ) :
    ((s : ℝ) + 1) * mass (G r ν) (s + 1) =
      ∑ j ∈ range (s + 1), ((j : ℝ) + 1) * h r ν j * mass (G r ν) (s - j) := by
  have hp (k : ℕ) : (poissonMeasure r).real {k + 1} =
      (0 + (r : ℝ) / ((k : ℝ) + 1)) * (poissonMeasure r).real {k} := by
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
    push_cast; field_simp; ring
  have H := (compound_recursion (poissonMeasure r) ν hp).2 s
  simp only [zero_mul, sub_zero, mul_one, zero_add] at H
  exact H.trans (sum_congr rfl fun j _ ↦ by dsimp [h, G, mass]; ring)

/-- **Identification of the positive jump intensities of a compound Poisson law.**
For nonnegative rates $r,t$ and probability jump laws $F,H$ on the nonnegative integers,
the two compound Poisson laws coincide if and only if $rF\{j\}=tH\{j\}$ for every
positive integer $j$. The criterion does not involve the masses $F\{0\}$ and $H\{0\}$.

Sources:
- H. H. Panjer, *Recursive Evaluation of a Family of Compound Distributions*,
  [§4(a), p. 25](https://doi.org/10.1017/S0515036100006796), gives the Poisson recurrence
  for positive jump sizes.
- B. Sundt and W. S. Jewell, *Further Results on Recursive Evaluation of Compound Distributions*,
  [§6, (6.1)–(6.3), pp. 37–38](https://doi.org/10.1017/S0515036100006802), extend the
  recurrence to jumps of size zero. The identification criterion is derived here. -/
public theorem compoundPoisson_eq_iff (r t : ℝ≥0) (ν η : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    (poissonMeasure r).bind ν.convPow = (poissonMeasure t).bind η.convPow ↔
    ∀ j : ℕ, (r : ℝ) * ν.real {j + 1} = t * η.real {j + 1} := by
  have prob (v : ℝ≥0) (f : Measure ℕ) [IsProbabilityMeasure f] : IsProbabilityMeasure (G v f) :=
    isProbabilityMeasure_bind measurable_from_nat.aemeasurable
      (ae_of_all _ fun k ↦ Measure.isProbabilityMeasure_convPow k)
  have pos (v : ℝ≥0) (f : Measure ℕ) [IsProbabilityMeasure f] : 0 < mass (G v f) 0 := by
    have H := mix (poissonMeasure v) f 0
    have hl := H.summable.le_tsum 0 (fun j _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    rw [H.tsum_eq] at hl
    have hz : c f 0 0 = 1 := by simp [c, mass, Measure.convPow_zero, measureReal_def]
    rw [hz, mul_one] at hl; apply lt_of_lt_of_le _ hl
    simpa [mass, poissonMeasure_real_singleton] using Real.exp_pos (-(v : ℝ))
  let g := mass (G r ν); let z := mass (G t η)
  change G r ν = G t η ↔ ∀ j, h r ν j = h t η j
  constructor
  · intro eq j; induction j using Nat.strong_induction_on with
    | ind s ih =>
      have H := poisson_rec r ν s
      rw [eq, poisson_rec t η s, sum_range_succ, sum_range_succ] at H
      have he := sum_congr (s₁ := range s) (s₂ := range s) rfl (fun j hj ↦
        congrArg (fun y : ℝ ↦ ((j : ℝ) + 1) * y * mass (G t η) (s - j))
          (ih j (Finset.mem_range.1 hj)))
      simp only [he, Nat.sub_self] at H
      have hk : (s : ℝ) + 1 ≠ 0 := by positivity
      exact mul_left_cancel₀ hk (mul_right_cancel₀ (pos t η).ne' (add_left_cancel H.symm))
  · intro eq
    -- The common recurrence first identifies the normalized masses up to one factor.
    have prop (n : ℕ) : g n * z 0 = z n * g 0 := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero => ring
        | succ s =>
          apply mul_left_cancel₀ (show (s : ℝ) + 1 ≠ 0 by positivity)
          rw [← mul_assoc, ← mul_assoc, show ((s : ℝ) + 1) * g (s + 1) = _ from poisson_rec r ν s,
            show ((s : ℝ) + 1) * z (s + 1) = _ from poisson_rec t η s, sum_mul, sum_mul]
          refine sum_congr rfl fun j hj ↦ ?_; rw [eq]
          change _ * g (s - j) * z 0 = _ * z (s - j) * g 0
          rw [mul_assoc, mul_assoc, ih (s - j) (by omega)]; ring
    -- Each compound law has total mass one, fixing the remaining factor.
    have := prob r ν; have := prob t η
    have hg := (mass_total (G r ν)).mul_right (z 0); have hz := (mass_total (G t η)).mul_right (g 0)
    have he : z 0 = g 0 := by simpa only [one_mul] using hg.unique (hz.congr_fun prop)
    apply Measure.ext_of_singleton; intro k
    have hk := prop k; rw [he] at hk
    simpa only [g, z, mass, ofReal_measureReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal (mul_right_cancel₀ (pos r ν).ne' hk)

end ProbabilityTheory.Panjer
