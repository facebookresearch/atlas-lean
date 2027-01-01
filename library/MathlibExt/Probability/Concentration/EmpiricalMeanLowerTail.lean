/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# With only a variance, the empirical mean can deviate by σ/√(nδ) with probability of order δ

By Chebyshev's inequality the mean $\bar X$ of $n$ independent draws of a law with variance
$\sigma^2$ exceeds its expectation by $\sigma/\sqrt{n\delta}$ with probability at most $\delta$.
For laws with Gaussian tails the deviation at this level is of the smaller order
$\sigma\sqrt{\log(1/\delta)/n}$. Can a law with a finite variance make the empirical mean
deviate by $\sigma/\sqrt{n\delta}$ with probability of order $\delta$? Yes: a law with three atoms,
whose mean is large only when one rare draw is large.

**Setting.** $n \ge 1$ independent draws of a law $\nu$ on $\mathbb{R}$ are the product measure
$\nu^n$ on $\mathbb{R}^n$, and $\bar X = \frac1n \sum_i z_i$. For $\sigma > 0$ and
$0 < \delta \le n/2$ the law has the masses $\delta/n$ at $-\sigma\sqrt{n/(2\delta)}$ and at
$\sigma\sqrt{n/(2\delta)}$ and $1 - 2\delta/n$ at $0$; it has mean $0$ and variance $\sigma^2$. At
$\delta = n/2$ the mass at $0$ vanishes, and for $n = 1$ the exponent $n - 1$ is $0$, with
$0^0 = 1$.

* `exists_measureReal_avg_ge`: under this law,
  $P\bigl(\bar X \ge \sigma/\sqrt{2n\delta}\bigr) \ge \delta (1 - 2\delta/n)^{n-1}$.
* `exists_measureReal_avg_ge_of_le_half`: for $0 < \delta \le 1/2$ the same probability is at least
  $\delta/e$.

**Reading.** For $100$ draws of a law with variance $1$, the mean reaches $1/10$ with probability at
least $1/(2e)$ and $1$ with probability at least $1/(200e)$ (tests). So over the laws with variance
$\sigma^2$ the deviation of the empirical mean at the level $\delta$ can be of the order
$1/\sqrt\delta$ of Chebyshev's inequality.
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.EmpiricalMeanLowerTail

open MeasureTheory ProbabilityTheory

/-! ### Laws with finitely many atoms -/

-- The law with the weights `w k ≥ 0` at the points `x k`.
private noncomputable def atoms {m : ℕ} (w x : Fin m → ℝ) : Measure ℝ :=
  ∑ k, ENNReal.ofReal (w k) • Measure.dirac (x k)

variable {m : ℕ} {w x : Fin m → ℝ}

-- The mass of a measurable set.
private lemma atoms_apply {S : Set ℝ} (hS : MeasurableSet S) :
    atoms w x S = ∑ k, ENNReal.ofReal (w k) * S.indicator 1 (x k) := by
  rw [← lintegral_indicator_one hS, atoms, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

-- The weights add up to one, so the measure is a probability measure.
private lemma isProbabilityMeasure_atoms (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) :
    IsProbabilityMeasure (atoms w x) := by
  refine ⟨?_⟩
  rw [atoms_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw k, h1, ENNReal.ofReal_one]

-- The integral of a function is the weighted sum of its values.
private lemma integral_atoms (hw : ∀ k, 0 ≤ w k) (f : ℝ → ℝ) :
    ∫ y, f y ∂(atoms w x) = ∑ k, w k * f (x k) := by
  rw [atoms, integral_finsetSum_measure fun k _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), smul_eq_mul]

-- The identity is bounded almost surely, so it has a finite second moment.
private lemma memLp_atoms (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) :
    MemLp id 2 (atoms w x) := by
  have := isProbabilityMeasure_atoms (x := x) hw h1
  refine MemLp.of_bound aestronglyMeasurable_id (∑ k, |x k|) ?_
  rw [atoms, ae_finsetSum_measure_iff]
  intro k _
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]
  simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun k => |x k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ k)

-- The variance is the weighted sum of the squared distances to the mean.
private lemma variance_atoms (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) :
    variance id (atoms w x) = ∑ k, w k * (x k - ∑ j, w j * x j) ^ 2 := by
  have := isProbabilityMeasure_atoms (x := x) hw h1
  rw [variance_eq_integral aemeasurable_id]
  have hmean : ∫ y, y ∂(atoms w x) = ∑ j, w j * x j := integral_atoms hw (fun y => y)
  simp only [id]
  rw [hmean, integral_atoms hw]

/-! ### The lower bound -/

/-- **For σ > 0 and 0 < δ ≤ n/2, some law with mean 0 and variance σ² gives, for n ≥ 1 independent
draws of it, P(X̄ ≥ σ/√(2nδ)) ≥ δ(1 − 2δ/n)^(n−1).** Let $n \ge 1$, $\sigma > 0$ and
$0 < \delta \le n/2$. The law $\nu$ with the masses $\delta/n$ at $-\sigma\sqrt{n/(2\delta)}$ and at
$\sigma\sqrt{n/(2\delta)}$ and $1 - 2\delta/n$ at $0$ is a probability measure with a finite second
moment, mean $0$ and variance $\sigma^2$, and under the product measure $\nu^n$ the mean
$\bar X = \frac1n \sum_i z_i$ satisfies
$P\bigl(\bar X \ge \sigma/\sqrt{2n\delta}\bigr) \ge \delta (1 - 2\delta/n)^{n-1}$: this is the
probability that one draw is $\sigma\sqrt{n/(2\delta)}$ and the others are $0$.

Source: derived here. -/
theorem exists_measureReal_avg_ge {n : ℕ} (hn : 1 ≤ n) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hδn : δ ≤ n / 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = 0 ∧
      variance id ν = σ ^ 2 ∧
      δ * (1 - 2 * δ / n) ^ (n - 1) ≤
        (Measure.pi fun _ : Fin n => ν).real {z | σ / √(2 * n * δ) ≤ (∑ i, z i) / n} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := 2 * δ / n with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hn']; linarith
  set a : ℝ := σ / √q with ha
  have ha0 : 0 < a := by positivity
  -- the law: masses `q / 2` at `± a` and `1 - q` at `0`
  set w : Fin 3 → ℝ := ![1 - q, q / 2, q / 2] with hw_def
  set p : Fin 3 → ℝ := ![0, -a, a] with hp_def
  have hw : ∀ k, 0 ≤ w k := by intro k; fin_cases k <;> simp [w] <;> linarith
  have h1 : ∑ k, w k = 1 := by simp [w, Fin.sum_univ_three]; ring
  have hprob := isProbabilityMeasure_atoms (x := p) hw h1
  have hmean : ∫ y, y ∂(atoms w p) = 0 := by
    rw [integral_atoms hw]
    simp [w, p, Fin.sum_univ_three]
  refine ⟨atoms w p, hprob, memLp_atoms hw h1, hmean, ?_, ?_⟩
  · rw [variance_atoms hw h1]
    simp only [w, p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hA : (σ / √q) ^ 2 = σ ^ 2 / q := by rw [div_pow, Real.sq_sqrt hq0.le]
    have hlhs : ∀ A : ℝ, (1 - q) * (0 - ((1 - q) * 0 + q / 2 * -A + q / 2 * A)) ^ 2 +
        q / 2 * (-A - ((1 - q) * 0 + q / 2 * -A + q / 2 * A)) ^ 2 +
        q / 2 * (A - ((1 - q) * 0 + q / 2 * -A + q / 2 * A)) ^ 2 = q * A ^ 2 := fun A => by ring
    rw [hlhs, hA]
    field_simp
  -- the boxes where draw `i` is `a` and the others are `0`
  set μ := Measure.pi fun _ : Fin n => atoms w p with hμ
  set S : Fin n → Fin n → Set ℝ := fun i => Function.update (fun _ => ({0} : Set ℝ)) i {a}
  set E : Fin n → Set (Fin n → ℝ) := fun i => Set.univ.pi (S i)
  have hνa : atoms w p {a} = ENNReal.ofReal (q / 2) := by
    rw [atoms_apply (measurableSet_singleton a)]
    simp [w, p, Fin.sum_univ_three, Set.indicator, (neg_lt_self ha0).ne, ha0.ne]
  have hν0 : atoms w p {0} = ENNReal.ofReal (1 - q) := by
    rw [atoms_apply (measurableSet_singleton 0)]
    simp [w, p, Fin.sum_univ_three, Set.indicator, ha0.ne']
  have hE : ∀ i, μ (E i) = ENNReal.ofReal (q / 2) * ENNReal.ofReal (1 - q) ^ (n - 1) := by
    intro i
    rw [hμ, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [S, Function.update_self]
    rw [hνa, Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hν0]
  have hmeas : ∀ i, MeasurableSet (E i) := fun i =>
    MeasurableSet.univ_pi fun j => by
      by_cases h : j = i
      · subst h; simp [S]
      · simp [S, Function.update_of_ne h]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    have h1 := hzi i (Set.mem_univ i)
    have h2 := hzj i (Set.mem_univ i)
    simp only [S, Function.update_self, Set.mem_singleton_iff] at h1
    simp only [S, Function.update_of_ne hij, Set.mem_singleton_iff] at h2
    exact ha0.ne' (h1.symm.trans h2)
  have hthr : σ / √(2 * n * δ) = a / n := by
    have : √(2 * n * δ) = n * √q := by
      rw [hq, show 2 * (n : ℝ) * δ = n ^ 2 * (2 * δ / n) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
    rw [this, ha, div_div, mul_comm]
  have hsub : (⋃ i, E i) ⊆ {z | σ / √(2 * n * δ) ≤ (∑ i, z i) / n} := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    have hzj : ∀ j, z j = if j = i then a else 0 := by
      intro j
      have := hi j (Set.mem_univ j)
      by_cases h : j = i
      · subst h; simpa [S] using this
      · simpa [S, Function.update_of_ne h, h] using this
    have hsum : ∑ j, z j = a := by
      simp_rw [hzj]
      simp
    simp only [Set.mem_ofPred_eq, hsum, hthr, le_refl]
  calc δ * (1 - 2 * δ / n) ^ (n - 1) = (μ (⋃ i, E i)).toReal := by
        rw [measure_iUnion hdisj hmeas, tsum_fintype]
        simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
        rw [hq]
        field_simp
    _ ≤ μ.real {z | σ / √(2 * n * δ) ≤ (∑ i, z i) / n} := measureReal_mono hsub

-- `(1 - 1/n)^(n - 1) ≥ e⁻¹`, from `log y ≥ 1 - 1/y`.
private lemma exp_neg_one_le_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  rcases hn.eq_or_lt with rfl | hn2
  · simp [Real.exp_le_one_iff]
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn2
  have hpos : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hn'
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hm : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [← Real.exp_log (pow_pos hpos _), Real.exp_le_exp, Real.log_pow, hm]
  have hinv : (1 - 1 / (n : ℝ))⁻¹ = n / (n - 1) := by
    field_simp
  rw [hinv] at hlog
  have : (n - 1 : ℝ) * (1 - n / (n - 1)) = -1 := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ n - 1)]

/-- **For σ > 0 and 0 < δ ≤ 1/2, some law with mean 0 and variance σ² gives, for n ≥ 1 independent
draws of it, P(X̄ ≥ σ/√(2nδ)) ≥ δ/e.** Let $n \ge 1$, $\sigma > 0$ and $0 < \delta \le 1/2$. The law
with the masses $\delta/n$ at $\pm\sigma\sqrt{n/(2\delta)}$ and $1 - 2\delta/n$ at $0$ has mean $0$
and variance $\sigma^2$, and the mean $\bar X$ of $n$ independent draws of it satisfies
$P\bigl(\bar X \ge \sigma/\sqrt{2n\delta}\bigr) \ge \delta/e$, since
$(1 - 2\delta/n)^{n-1} \ge (1 - 1/n)^{n-1} \ge 1/e$.

Source: derived here. -/
theorem exists_measureReal_avg_ge_of_le_half {n : ℕ} (hn : 1 ≤ n) {σ δ : ℝ} (hσ : 0 < σ)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = 0 ∧
      variance id ν = σ ^ 2 ∧
      δ / Real.exp 1 ≤
        (Measure.pi fun _ : Fin n => ν).real {z | σ / √(2 * n * δ) ≤ (∑ i, z i) / n} := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := exists_measureReal_avg_ge hn hσ hδ (by linarith)
  refine ⟨ν, h1, h2, h3, h4, le_trans ?_ h5⟩
  have hbase : 1 - 1 / (n : ℝ) ≤ 1 - 2 * δ / n := by
    have : 2 * δ / n ≤ 1 / n := div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hb0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hn'
  have := (exp_neg_one_le_pow hn).trans (pow_le_pow_left₀ hb0 hbase (n - 1))
  rw [div_eq_mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left this hδ.le

end MathlibExt.Probability.Concentration.EmpiricalMeanLowerTail
