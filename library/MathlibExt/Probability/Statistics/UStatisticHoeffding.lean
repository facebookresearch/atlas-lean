/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.UStatistic
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure

/-!
# Hoeffding's tail bound for U-statistics

For a measurable kernel `h : αᵐ → [a, b]` of degree `m` and an i.i.d. sample of size `n`
from `μ`, the U-statistic `uStatistic h` of `MathlibExt.Probability.Statistics.UStatistic`
satisfies, with `θ = E h(X₁, …, X_m)` and `k = ⌊n / m⌋`,

  `P(U - θ ≥ t) ≤ exp (-2 k t² / (b - a)²)` for every `t ≥ 0`

(`measureReal_uStatistic_sub_ge_le`). For `m = 1` this is Hoeffding's inequality for averages.
For `m = 0` or `m > n` the bound is `1`.

## Implementation notes

* Split the first `k m` sample indices into `k` blocks of `m` and let `W(x)` be the average of
  `h` over the blocks. For every injective choice `f` of `m` indices, the sum of `h (x ∘ σ ∘ f)`
  over all permutations `σ` of the sample is `n!` times the U-statistic
  (`sum_perm_comp_embedding`), so `U(x)` is the average of `W(x ∘ σ)` over the permutations.
* By convexity of `exp` and the permutation invariance of the product measure, the moment
  generating function of `U - θ` is at most that of `W - θ`. The blocks are independent, so by
  Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`) `U - θ` is sub-Gaussian with variance proxy
  `(b - a)² / (4 k)`, and the tail follows (`HasSubgaussianMGF.measure_ge_le`).

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30 (not read; unverified), as background.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
-- For every injective choice `f` of `m` sample indices, the sum of `h (x ∘ σ ∘ f)` over the
-- permutations `σ` of the sample is `n!` times the U-statistic.
private theorem sum_perm_comp_embedding {m n : ℕ} (h : (Fin m → α) → ℝ) (x : Fin n → α)
    (f : Fin m ↪ Fin n) :
    ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ f) = n.factorial * uStatistic h x := by
  classical
  have hS : ∀ f' : Fin m ↪ Fin n,
      ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ f') = ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ f) := by
    intro f'
    let e : {y // y ∈ Set.range f'} ≃ {y // y ∈ Set.range f} :=
      (Equiv.ofInjective f' f'.injective).symm.trans (Equiv.ofInjective f f.injective)
    have hτ : ∀ i, e.extendSubtype (f' i) = f i := fun i => by
      rw [Equiv.extendSubtype_apply_of_mem e (f' i) ⟨i, rfl⟩]
      simp [e, Equiv.ofInjective_symm_apply]
    refine Fintype.sum_equiv (Equiv.mulRight e.extendSubtype⁻¹) _ _ fun σ => ?_
    congr 1
    funext i
    simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.inv_eq_iff_eq.mpr (hτ i).symm]
  have hcard : (Fintype.card (Fin m ↪ Fin n) : ℝ) = n.descFactorial m := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hpos : (n.descFactorial m : ℝ) ≠ 0 := by
    have : Nonempty (Fin m ↪ Fin n) := ⟨f⟩
    rw [← hcard]
    exact_mod_cast Fintype.card_ne_zero
  have key : (n.descFactorial m : ℝ) * ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ f) =
      n.factorial * ∑ f' : Fin m ↪ Fin n, h (x ∘ f') := by
    calc (n.descFactorial m : ℝ) * ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ f) =
          ∑ f' : Fin m ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ f') := by
          rw [Finset.sum_congr rfl fun f' _ => hS f', Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hcard]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ f' : Fin m ↪ Fin n, h (x ∘ f') := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ =>
            Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ) _ _ fun f' => rfl
      _ = n.factorial * ∑ f' : Fin m ↪ Fin n, h (x ∘ f') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [uStatistic, mul_div_assoc', eq_div_iff hpos, mul_comm, key]

-- An average of values in `[a, b]` lies in `[a, b]`.
private theorem inv_mul_sum_mem_Icc {ι : Type*} [Fintype ι] {s a b : ℝ}
    (hs : (Fintype.card ι : ℝ) = s) (hs0 : 0 < s) {v : ι → ℝ} (hv : ∀ i, v i ∈ Set.Icc a b) :
    s⁻¹ * ∑ i, v i ∈ Set.Icc a b := by
  have hsum : ∀ c : ℝ, ∑ _i : ι, c = s * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]
  constructor
  · rw [le_inv_mul_iff₀ hs0, ← hsum]
    exact Finset.sum_le_sum fun i _ => (hv i).1
  · rw [inv_mul_le_iff₀ hs0, ← hsum]
    exact Finset.sum_le_sum fun i _ => (hv i).2

/-- **Hoeffding's tail bound for U-statistics.** Let $\mu$ be a probability measure on a
measurable space $\alpha$, let $m$ and $n$ be natural numbers, and let
$h : \alpha^m \to \mathbb R$ be a measurable kernel with values in $[a, b]$. For an i.i.d.
sample $X = (X_1, \dots, X_n)$ from $\mu$, let
$$U = \frac{1}{n (n - 1) \cdots (n - m + 1)} \sum_{i_1, \dots, i_m \text{ distinct}}
h(X_{i_1}, \dots, X_{i_m})$$
be the U-statistic, with $U = 0$ when $m > n$ (there are then no such selections). Let
$\theta = \mathbb E\, h(X_1, \dots, X_m)$, and let $k = \lfloor n / m \rfloor$ for $m \ge 1$ and
$k = 0$ for $m = 0$. Then for every $t \ge 0$,
$$\mathbb P(U - \theta \ge t) \le \exp\Bigl(-\frac{2 k t^2}{(b - a)^2}\Bigr).$$
If $m = 0$ or $m > n$, then $k = 0$ and the right-hand side is $1$. If $a = b$, the right-hand
side is read as $1$.

Source: derived here. Background: W. Hoeffding, *Probability inequalities for sums of bounded
random variables*, Journal of the American Statistical Association 58 (1963), 13–30 (not read;
unverified). -/
theorem measureReal_uStatistic_sub_ge_le {m n : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ}
    (hab : ∀ y, h y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-(2 * (n / m : ℕ) * t ^ 2 / (b - a) ^ 2)) := by
  classical
  by_cases hmn' : 1 ≤ m ∧ m ≤ n
  swap
  · -- For `m = 0` or `m > n`, `⌊n / m⌋ = 0` and the bound is `1`.
    have hk : n / m = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Nat.div_eq_of_lt (by omega)
    rw [hk]
    simp
  obtain ⟨hm, hmn⟩ := hmn'
  set P := Measure.pi fun _ : Fin n => μ
  set θ := ∫ y, h y ∂(Measure.pi fun _ : Fin m => μ) with hθ
  set k := n / m with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.div_pos hmn (by omega)
  -- `k` blocks of `m` indices among the first `k m`, and the average `W` of `h` over the blocks.
  let g : (Σ _ : Fin k, Fin m) ↪ Fin n := (Equiv.sigmaEquivProd (Fin k) (Fin m)).toEmbedding.trans
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n m)))
  let W : (Fin n → α) → ℝ := fun x => (k : ℝ)⁻¹ * ∑ j, h (fun i => x (g ⟨j, i⟩))
  have hW : ∀ x, W x ∈ Set.Icc a b := fun x => inv_mul_sum_mem_Icc (by simp) hk0 fun j => hab _
  have hmW : Measurable W := Measurable.const_mul (Finset.measurable_sum _ fun j _ =>
    hh.comp (measurePreserving_coordinates μ ((Function.Embedding.sigmaMk j).trans g)).measurable) _
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hU : ∀ x, uStatistic h x = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), W (x ∘ σ) := by
    intro x
    have hj : ∀ j : Fin k, ∑ σ : Equiv.Perm (Fin n), h (fun i => (x ∘ σ) (g ⟨j, i⟩)) =
        n.factorial * uStatistic h x :=
      fun j => sum_perm_comp_embedding h x ((Function.Embedding.sigmaMk j).trans g)
    simp only [W, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hσ : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → α => x ∘ σ) P P :=
    fun σ => measurePreserving_coordinates μ (σ : Fin n ≃ Fin n).toEmbedding
  have hmU : Measurable fun x : Fin n → α => uStatistic h x := by
    simp only [hU]
    exact (Finset.measurable_sum _ fun σ _ => hmW.comp (hσ σ).measurable).const_mul _
  have hUmem : ∀ x, uStatistic h x - θ ∈ Set.Icc (a - θ) (b - θ) := fun x => by
    have := inv_mul_sum_mem_Icc (by rw [Fintype.card_perm, Fintype.card_fin]) hn
      fun σ : Equiv.Perm (Fin n) => hW (x ∘ σ)
    rw [← hU x] at this
    exact ⟨sub_le_sub_right this.1 θ, sub_le_sub_right this.2 θ⟩
  -- The moment generating function of `U - θ`.
  have hmgf : ∀ s : ℝ, mgf (fun x => uStatistic h x - θ) P s ≤
      exp ((b - a) ^ 2 / (4 * k) * s ^ 2 / 2) := by
    intro s
    have hF : Measurable fun x => exp (s * (W x - θ)) := by fun_prop
    have hint : ∀ σ : Equiv.Perm (Fin n), Integrable (fun x => exp (s * (W (x ∘ σ) - θ))) P :=
      fun σ => integrable_exp_mul_of_mem_Icc
        (((hmW.comp (hσ σ).measurable).sub_const θ).aemeasurable) (ae_of_all _ fun x =>
          ⟨sub_le_sub_right (hW (x ∘ σ)).1 θ, sub_le_sub_right (hW (x ∘ σ)).2 θ⟩)
    have hw : ∑ _σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hpt : ∀ x, exp (s * (uStatistic h x - θ)) ≤
        (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), exp (s * (W (x ∘ σ) - θ)) := by
      intro x
      have hsum : s * (uStatistic h x - θ) =
          ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ • (s * (W (x ∘ σ) - θ)) := by
        rw [hU x]
        simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hsum, Finset.mul_sum]
      exact convexOn_exp.map_sum_le (fun _ _ => by positivity) hw fun _ _ => Set.mem_univ _
    have hinv : ∀ σ : Equiv.Perm (Fin n),
        ∫ x, exp (s * (W (x ∘ σ) - θ)) ∂P = ∫ x, exp (s * (W x - θ)) ∂P := fun σ =>
      integral_comp_of_measurePreserving_aesm (hσ σ) hF.aestronglyMeasurable
    -- The block average: `k` independent variables, each sub-Gaussian by Hoeffding's lemma.
    let ν := Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μ
    have hΨ : MeasurePreserving (fun (x : Fin n → α) (j : Fin k) (i : Fin m) => x (g ⟨j, i⟩)) P ν
        := by
      have h2 : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin k) (_ : Fin m) => α)
          (Measure.pi fun _ => μ) ν := by
        refine ⟨(MeasurableEquiv.piCurry _).measurable, ?_⟩
        rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_map_piCurry (μ := fun _ _ => μ),
          Measure.infinitePi_eq_pi]
        simp only [Measure.infinitePi_eq_pi, ν]
      exact h2.comp (measurePreserving_coordinates μ g)
    have hG : Measurable fun y : Fin k → Fin m → α =>
        exp (s * ((k : ℝ)⁻¹ * ∑ j, h (y j) - θ)) := by fun_prop
    have hfac : ∫ z, exp (s / k * (h z - θ)) ∂(Measure.pi fun _ : Fin m => μ) ≤
        exp ((b - a) ^ 2 / 4 * (s / k) ^ 2 / 2) := by
      have hH := (hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : Fin m => μ)
        hh.aemeasurable (ae_of_all _ hab)).mgf_le (s / k)
      have hc : ((‖b - a‖₊ / 2) ^ 2 : NNReal) = ((b - a) ^ 2 / 4 : ℝ) := by
        simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
        rw [div_pow, sq_abs]
        norm_num
      rw [hc] at hH
      exact hH
    calc mgf (fun x => uStatistic h x - θ) P s = ∫ x, exp (s * (uStatistic h x - θ)) ∂P := rfl
      _ ≤ ∫ x, (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), exp (s * (W (x ∘ σ) - θ)) ∂P :=
          integral_mono (integrable_exp_mul_of_mem_Icc (hmU.sub_const θ).aemeasurable
            (ae_of_all _ hUmem)) ((integrable_finsetSum _ fun σ _ => hint σ).const_mul _) hpt
      _ = ∫ x, exp (s * (W x - θ)) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint σ]
          simp only [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ = ∫ y, exp (s * ((k : ℝ)⁻¹ * ∑ j, h (y j) - θ)) ∂ν :=
          integral_comp_of_measurePreserving_aesm hΨ hG.aestronglyMeasurable
      _ = ∫ y, ∏ j, exp (s / k * (h (y j) - θ)) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only
          rw [← exp_sum]
          congr 1
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ = ∏ _j : Fin k, ∫ z, exp (s / k * (h z - θ)) ∂(Measure.pi fun _ : Fin m => μ) :=
          integral_fintype_prod_eq_prod (fun _ z => exp (s / k * (h z - θ)))
      _ ≤ ∏ _j : Fin k, exp ((b - a) ^ 2 / 4 * (s / k) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
            fun _ _ => hfac
      _ = exp ((b - a) ^ 2 / (4 * k) * s ^ 2 / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]
          congr 1
          field_simp
  -- The tail.
  have hsub : HasSubgaussianMGF (fun x => uStatistic h x - θ)
      ⟨(b - a) ^ 2 / (4 * k), by positivity⟩ P :=
    ⟨fun s => integrable_exp_mul_of_mem_Icc (hmU.sub_const θ).aemeasurable (ae_of_all _ hUmem),
      hmgf⟩
  refine (hsub.measure_ge_le ht).trans (le_of_eq ?_)
  congr 1
  change -t ^ 2 / (2 * ((b - a) ^ 2 / (4 * k))) = _
  rw [show (2 : ℝ) * ((b - a) ^ 2 / (4 * k)) = (b - a) ^ 2 / (2 * k) by ring,
    div_div_eq_mul_div]
  ring

end ProbabilityTheory
