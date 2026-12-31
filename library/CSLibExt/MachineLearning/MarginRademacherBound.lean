/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MarginRademacher
public import CSLibExt.MachineLearning.RademacherGeneralization

/-!
# Fixed-margin Rademacher generalization bounds

A classifier $x \mapsto \operatorname{sign} h(x)$ that separates the sample with a margin should
generalize better than its empirical error says. With the ramp $\Phi_\rho$, which lies between the
zero-one loss and the margin error and is $1/\rho$-Lipschitz, the contraction lemma bounds the
complexity of the margin losses by $1/\rho$ times that of the class. The Rademacher generalization
bound then gives, for a probability measure $D$ on $\alpha \times \mathbb R$ with labels $|y| \le 1$
almost surely, a measurable, pointwise separable and pointwise bounded class $H$ with
$R_m(H) < \infty$, $\rho > 0$, $\delta > 0$ and a sample $S$ of $m > 0$ independent draws from $D$:
with probability at least $1 - \delta$, every $h \in H$ has
$\Pr_D[y\, h(x) \le 0] \le \hat R_{S, \rho}(h) + \frac{2}{\rho} R_m(H) + \sqrt{\ln(1/\delta)/(2m)}$,
where $\hat R_{S, \rho}(h)$ is its mean ramp loss on $S$.

* `marginLoss`, `measurable_marginLoss`, `pointwiseSeparable_marginLoss`,
  `measureReal_margin_le_integral`: the margin losses of a class for $\rho > 0$. They are measurable
  or pointwise separable when the class is, and for a measurable class their means bound the
  margin errors $\Pr_D[y\, h(x) \le 0]$.
* `rademacherComplexity_nonneg`, `isBounded_sampleValues`: the empirical complexity of a nonempty
  bounded set of vectors is nonnegative, and a pointwise bounded class has bounded value vectors.
* `rademacherComplexity_marginLoss_le`, `populationRademacher_marginLoss_le`: the contraction,
  empirical and population, for a pointwise bounded class and labels $|y| \le 1$: the margin losses
  have at most $1/\rho$ times the complexity of the class.
* `measureReal_forall_margin_le_populationRademacher`,
  `measureReal_forall_margin_le_rademacherComplexity`: the bound and its data-dependent form, for a
  measurable, pointwise separable and pointwise bounded class, $m > 0$, $\rho > 0$ and $\delta > 0$.

The class is assumed pointwise bounded, so that its empirical complexity on a sample is the supremum
the source means, and for the first bound its empirical complexity is integrable, which is
$R_m(H) < \infty$; when $R_m(H) = \infty$ the bound says nothing. Labels are reals with $|y| \le 1$
almost surely, which contains labels $\pm 1$.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd edition, MIT
  Press, 2018, Theorem 5.8.
* V. Koltchinskii and D. Panchenko, *Empirical Margin Distributions and Bounding the Generalization
  Error of Combined Classifiers*, Ann. Statist. 30, 2002.
-/

@[expose] public section

namespace Cslib.MachineLearning.Rademacher

open MeasureTheory Real Set
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)
open scoped NNReal

variable {α ι : Type*}

/-- **Margin losses of a class.** For a margin $\rho$ and a class $(h_i)_{i \in \iota}$ of real
functions on $\alpha$, the losses $(x, y) \mapsto \Phi_\rho(y\, h_i(x))$ on labelled points, with
$\Phi_\rho(u) = \min(1, \max(0, 1 - u/\rho))$ the ramp.

Source: M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd edition,
MIT Press, 2018, Theorem 5.8, in substance. -/
noncomputable def marginLoss (ρ : ℝ) (H : ι → α → ℝ) : ι → α × ℝ → ℝ :=
  fun i z ↦ ramp ρ (z.2 * H i z.1)

/-- **A nonempty bounded set of vectors has a nonnegative empirical Rademacher complexity.**

Source: derived here. -/
theorem rademacherComplexity_nonneg {n : ℕ} {A : Set (Fin n → ℝ)} (hne : A.Nonempty)
    (hA : Bornology.IsBounded A) : 0 ≤ rademacherComplexity A := by
  obtain ⟨a, ha⟩ := hne
  rw [← rademacherComplexity_singleton a]
  exact rademacherComplexity_mono (singleton_subset_iff.2 ha) (singleton_nonempty a) hA

/-- **If $\sup_i |h_i(x)| < \infty$ at every point $x$, the value vectors of the class on any sample
form a bounded set.**

Source: derived here, from Mathlib's theorem that a set of vectors is bounded exactly when each
of its coordinates is (Bornology.forall_isBounded_image_eval_iff). -/
theorem isBounded_sampleValues {H : ι → α → ℝ} (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|))
    {n : ℕ} (T : Fin n → α) : Bornology.IsBounded (sampleValues (range H) T) := by
  refine Bornology.forall_isBounded_image_eval_iff.1 fun k ↦ bddAbove_image_norm_iff.1 ?_
  simpa only [sampleValues, ← range_comp, Function.comp_def, Function.eval, Real.norm_eq_abs] using
    hbdd (T k)

-- the sample values of the margin losses are the ramp costs of the margins
private theorem sampleValues_marginLoss (ρ : ℝ) (H : ι → α → ℝ) {n : ℕ} (S : Fin n → α × ℝ) :
    sampleValues (range (marginLoss ρ H)) S =
      coordMap (fun k x ↦ ramp ρ ((S k).2 * x)) '' sampleValues (range H) (fun k ↦ (S k).1) := by
  ext v
  simp only [sampleValues, mem_image, mem_range, exists_exists_eq_and, marginLoss]
  rfl

/-- **Contraction for the margin losses. For a pointwise bounded class, $\rho > 0$ and a labelled
sample with $|y_k| \le 1$, the empirical Rademacher complexity of the margin losses is at most
$1/\rho$ times that of the class on the unlabelled points.**

Source: M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd edition,
MIT Press, 2018, Theorem 5.8 and its proof, in substance; derived here from the contraction lemma.
-/
theorem rademacherComplexity_marginLoss_le {H : ι → α → ℝ}
    (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|)) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ}
    (S : Fin n → α × ℝ) (hS : ∀ k, |(S k).2| ≤ 1) :
    rademacherComplexity (sampleValues (range (marginLoss ρ H)) S) ≤
      ρ⁻¹ * rademacherComplexity (sampleValues (range H) (fun k ↦ (S k).1)) := by
  have hlip : ∀ k, LipschitzWith (Real.toNNReal ρ⁻¹) (fun x ↦ ramp ρ ((S k).2 * x)) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    calc dist (ramp ρ ((S k).2 * x)) (ramp ρ ((S k).2 * x'))
        ≤ Real.toNNReal ρ⁻¹ * dist ((S k).2 * x) ((S k).2 * x') :=
          (lipschitzWith_ramp hρ).dist_le_mul _ _
      _ = Real.toNNReal ρ⁻¹ * (|(S k).2| * dist x x') := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      _ ≤ Real.toNNReal ρ⁻¹ * (1 * dist x x') := by gcongr; exact hS k
      _ = Real.toNNReal ρ⁻¹ * dist x x' := by ring
  have h := rademacherComplexity_coordMap_le (isBounded_sampleValues hbdd fun k ↦ (S k).1) _ hlip
  rw [Real.coe_toNNReal _ (inv_pos.2 hρ).le, ← sampleValues_marginLoss] at h
  exact h

/-- **For $\rho > 0$, the margin losses of a pointwise separable class are pointwise separable.**

Source: derived here. -/
theorem pointwiseSeparable_marginLoss {H : ι → α → ℝ} (hsep : PointwiseSeparable H) {ρ : ℝ}
    (hρ : 0 < ρ) : PointwiseSeparable (marginLoss ρ H) := by
  obtain ⟨s, hs, hseq⟩ := hsep
  refine ⟨s, hs, fun i ↦ ?_⟩
  obtain ⟨seq, hmem, hlim⟩ := hseq i
  exact ⟨seq, hmem, fun z ↦ ((lipschitzWith_ramp hρ).continuous.tendsto _).comp
    ((hlim z.1).const_mul z.2)⟩

/-- **For $\rho > 0$, the margin losses of a measurable class are measurable.**

Source: derived here. -/
theorem measurable_marginLoss [MeasurableSpace α] {H : ι → α → ℝ}
    (hH : ∀ i, Measurable (H i)) {ρ : ℝ} (hρ : 0 < ρ) (i : ι) : Measurable (marginLoss ρ H i) :=
  (lipschitzWith_ramp hρ).continuous.measurable.comp
    (measurable_snd.mul ((hH i).comp measurable_fst))

/-- **Contraction for the population complexity. For a probability measure $D$ on
$\alpha \times \mathbb R$ whose labels satisfy $|y| \le 1$ almost surely, a pointwise bounded class
with integrable empirical complexity on samples of the marginal, $\rho > 0$ and $n \in \mathbb N$,
$R_n(\Phi_\rho \circ H) \le R_n(H)/\rho$, the left side under $D$ and the right side under the
marginal of $D$ on $\alpha$.** The left side is an integral in the sense of Lean, which is $0$ when
the empirical complexity of the margin losses is not integrable; for a measurable, pointwise
separable class it is an expectation.

Source: M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd edition,
MIT Press, 2018, Theorem 5.8 and its proof, in substance; derived here. -/
theorem populationRademacher_marginLoss_le [MeasurableSpace α] (D : Measure (α × ℝ))
    [IsProbabilityMeasure D] (hy : ∀ᵐ z ∂D, |z.2| ≤ 1) {H : ι → α → ℝ}
    (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|)) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ}
    (hR : Integrable (fun T : Fin n → α ↦ rademacherComplexity (sampleValues (range H) T))
      (Measure.pi fun _ ↦ D.map Prod.fst)) :
    populationRademacher D (marginLoss ρ H) n ≤
      ρ⁻¹ * populationRademacher (D.map Prod.fst) H n := by
  have hmap : (Measure.pi fun _ : Fin n ↦ D).map (fun S k ↦ (S k).1) =
      Measure.pi fun _ : Fin n ↦ D.map Prod.fst :=
    Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable
  have hf : AEMeasurable (fun (S : Fin n → α × ℝ) k ↦ (S k).1) (Measure.pi fun _ ↦ D) :=
    (by fun_prop : Measurable fun (S : Fin n → α × ℝ) k ↦ (S k).1).aemeasurable
  rw [← hmap] at hR
  have hint := hR.comp_aemeasurable hf
  unfold populationRademacher
  rw [← hmap, integral_map hf hR.aestronglyMeasurable, ← integral_const_mul]
  have hlab : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), ∀ k, |(S k).2| ≤ 1 :=
    ae_all_iff.2 fun k ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ D) (i := k)).eventually
      (p := fun z : α × ℝ ↦ |z.2| ≤ 1) hy
  refine integral_mono_of_nonneg (ae_of_all _ fun S ↦ ?_) (hint.const_mul _) ?_
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have he : sampleValues (range (marginLoss ρ H)) S = ∅ := by
        simp [sampleValues, range_eq_empty]
      simp [he, rademacherComplexity, supCorr]
    · refine rademacherComplexity_nonneg ⟨_, ⟨_, ⟨(Nonempty.some hι), rfl⟩, rfl⟩⟩
        (isBounded_sampleValues (fun z ↦ ⟨1, ?_⟩) S)
      rintro _ ⟨i, rfl⟩
      change |ramp ρ (z.2 * H i z.1)| ≤ 1
      rw [abs_of_nonneg (ramp_nonneg _ _)]
      exact ramp_le_one _ _
  · filter_upwards [hlab] with S hS
    exact rademacherComplexity_marginLoss_le hbdd hρ S hS

/-- **For a probability measure $D$ on $\alpha \times \mathbb R$, $\rho > 0$ and a measurable class,
the margin error $\Pr_D[y\, h_i(x) \le 0]$ is at most
the expected margin loss $\mathbb E_D[\Phi_\rho(y\, h_i(x))]$.**

Source: derived here, from the ramp dominating the zero-one loss. -/
theorem measureReal_margin_le_integral [MeasurableSpace α] (D : Measure (α × ℝ))
    [IsProbabilityMeasure D] {H : ι → α → ℝ} (hH : ∀ i, Measurable (H i)) {ρ : ℝ} (hρ : 0 < ρ)
    (i : ι) : D.real {z | z.2 * H i z.1 ≤ 0} ≤ ∫ z, marginLoss ρ H i z ∂D := by
  have hm : MeasurableSet {z : α × ℝ | z.2 * H i z.1 ≤ 0} :=
    measurableSet_le (measurable_snd.mul ((hH i).comp measurable_fst)) measurable_const
  rw [← integral_indicator_one hm]
  refine integral_mono ((integrable_const 1).indicator hm) ?_ fun z ↦ ?_
  · exact Integrable.of_bound (measurable_marginLoss hH hρ i).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        change |ramp ρ (z.2 * H i z.1)| ≤ 1
        rw [abs_of_nonneg (ramp_nonneg _ _)]
        exact ramp_le_one _ _)
  · have h := indicator_le_ramp hρ (z.2 * H i z.1)
    simp only [indicator, mem_ofPred_eq, Pi.one_apply] at h ⊢
    exact h

/-- **Fixed-margin Rademacher bound. For a probability measure $D$ on $\alpha \times \mathbb R$
whose labels satisfy $|y| \le 1$ almost surely, a class $(h_i)_{i \in \iota}$ of measurable
functions $\alpha \to \mathbb R$, pointwise separable and pointwise bounded with $R_m(H) < \infty$
(the empirical complexity is integrable), $m > 0$, $\rho > 0$ and $\delta > 0$: with probability at
least $1 - \delta$ over $S \sim D^m$, every $h \in H$ has $\Pr_D[y\, h(x) \le 0]$ at most
$\hat R_{S, \rho}(h) + (2/\rho) R_m(H) + \sqrt{\ln(1/\delta)/(2m)}$, with $\hat R_{S, \rho}(h)$ its
mean ramp loss on $S$:**
$$
\Pr_D[y\, h(x) \le 0] \le \hat R_{S, \rho}(h) + \frac{2}{\rho} R_m(H) +
\sqrt{\frac{\ln(1/\delta)}{2m}}.
$$
Here $\hat R_{S, \rho}(h) = \frac1m \sum_k \Phi_\rho(y_k h(x_k))$ and $R_m(H)$ is the Rademacher
complexity of $H$ under the marginal of $D$ on $\alpha$.

Source: M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd edition,
MIT Press, 2018, Theorem 5.8, and V. Koltchinskii and D. Panchenko, *Empirical Margin Distributions
and Bounding the Generalization Error of Combined Classifiers*, Ann. Statist. 30, 2002, in
substance. -/
theorem measureReal_forall_margin_le_populationRademacher [MeasurableSpace α]
    (D : Measure (α × ℝ)) [IsProbabilityMeasure D] (hy : ∀ᵐ z ∂D, |z.2| ≤ 1) {H : ι → α → ℝ}
    (hH : ∀ i, Measurable (H i)) (hsep : PointwiseSeparable H)
    (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|)) {m : ℕ} (hm : 0 < m)
    (hR : Integrable (fun T : Fin m → α ↦ rademacherComplexity (sampleValues (range H) T))
      (Measure.pi fun _ ↦ D.map Prod.fst)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S | ∀ i, D.real {z | z.2 * H i z.1 ≤ 0} ≤
      (m : ℝ)⁻¹ * ∑ k, ramp ρ ((S k).2 * H i (S k).1) +
        2 / ρ * populationRademacher (D.map Prod.fst) H m + √(log (1 / δ) / (2 * m))} := by
  have h := rademacher_generalization_population_highProb D (F := marginLoss ρ H)
    (measurable_marginLoss hH hρ) (fun i z ↦ ⟨ramp_nonneg ρ _, ramp_le_one ρ _⟩)
    (pointwiseSeparable_marginLoss hsep hρ) hm hδ
  have hpop := populationRademacher_marginLoss_le D hy hbdd hρ hR
  refine h.trans (measureReal_mono fun S hS i ↦ ?_)
  have hi := hS i
  simp only [sub_zero, one_mul] at hi
  have he := measureReal_margin_le_integral D hH hρ i
  have : 2 * populationRademacher D (marginLoss ρ H) m ≤
      2 / ρ * populationRademacher (D.map Prod.fst) H m := by
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpop zero_le_two
  change _ ≤ (m : ℝ)⁻¹ * ∑ k, marginLoss ρ H i (S k) + _ + _
  linarith

/-- **Data-dependent fixed-margin bound. For a probability measure $D$ on $\alpha \times \mathbb R$
whose labels satisfy $|y| \le 1$ almost surely, a class $(h_i)_{i \in \iota}$ of measurable
functions $\alpha \to \mathbb R$, pointwise separable and pointwise bounded, $m > 0$, $\rho > 0$ and
$\delta > 0$: with probability at least $1 - \delta$ over $S \sim D^m$, every $h \in H$ has
$\Pr_D[y\, h(x) \le 0]$ at most
$\hat R_{S, \rho}(h) + (2/\rho) \hat R_{S_X}(H) + 3 \sqrt{\ln(2/\delta)/(2m)}$, with
$\hat R_{S, \rho}(h)$ its mean ramp loss on $S$ and $\hat R_{S_X}(H)$ the empirical complexity of
$H$ on the unlabelled points of $S$:**
$$
\Pr_D[y\, h(x) \le 0] \le \hat R_{S, \rho}(h) + \frac{2}{\rho} \hat R_{S_X}(H) +
3 \sqrt{\frac{\ln(2/\delta)}{2m}},
$$
with $\hat R_{S_X}(H)$ the empirical Rademacher complexity of $H$ on the unlabelled points of $S$.

Source: M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd edition,
MIT Press, 2018, Theorem 5.8, in substance. -/
theorem measureReal_forall_margin_le_rademacherComplexity [MeasurableSpace α]
    (D : Measure (α × ℝ)) [IsProbabilityMeasure D] (hy : ∀ᵐ z ∂D, |z.2| ≤ 1) {H : ι → α → ℝ}
    (hH : ∀ i, Measurable (H i)) (hsep : PointwiseSeparable H)
    (hbdd : ∀ x, BddAbove (range fun i ↦ |H i x|)) {m : ℕ} (hm : 0 < m) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S | ∀ i, D.real {z | z.2 * H i z.1 ≤ 0} ≤
      (m : ℝ)⁻¹ * ∑ k, ramp ρ ((S k).2 * H i (S k).1) +
        2 / ρ * rademacherComplexity (sampleValues (range H) fun k ↦ (S k).1) +
          3 * √(log (2 / δ) / (2 * m))} := by
  have h := rademacher_generalization_empirical_highProb D (F := marginLoss ρ H)
    (measurable_marginLoss hH hρ) (fun i z ↦ ⟨ramp_nonneg ρ _, ramp_le_one ρ _⟩)
    (pointwiseSeparable_marginLoss hsep hρ) hm hδ
  have hlab : ∀ᵐ S ∂(Measure.pi fun _ : Fin m ↦ D), ∀ k, |(S k).2| ≤ 1 :=
    ae_all_iff.2 fun k ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ D) (i := k)).eventually
      (p := fun z : α × ℝ ↦ |z.2| ≤ 1) hy
  refine h.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hlab] with S hlabS hS i
  have hi := hS i
  simp only [sub_zero, mul_one] at hi
  have he := measureReal_margin_le_integral D hH hρ i
  have hc := rademacherComplexity_marginLoss_le hbdd hρ S hlabS
  have : 2 * rademacherComplexity (sampleValues (range (marginLoss ρ H)) S) ≤
      2 / ρ * rademacherComplexity (sampleValues (range H) fun k ↦ (S k).1) := by
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc zero_le_two
  change _ ≤ (m : ℝ)⁻¹ * ∑ k, marginLoss ρ H i (S k) + _ + _
  linarith

end Cslib.MachineLearning.Rademacher
