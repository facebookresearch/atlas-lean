/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.StarHullSubRoot
public import CSLibExt.MachineLearning.LocalizedComplexity

/-!
# Localized Rademacher complexity of a star-shaped class is sub-root

Let $\mathcal F$ be a nonempty class of real functions, star-shaped around $0$:
$\alpha f \in \mathcal F$ for $f \in \mathcal F$ and $\alpha \in [0, 1]$. Localize at the
squared radius $r$ by the empirical second moment $\frac1n \sum_j f(S_j)^2 \le r$ on a sample
$S$, or by the population second moment $\int f^2\, dP \le r$.

* The empirical localized Rademacher complexity $r \mapsto \hat{\mathcal R}_n(\mathcal F; r)$ is
  sub-root (`isSubRoot_empiricalLocalizedRademacher`).
* If, for every $r \ge 0$, the slice has bounded values on almost every sample and an integrable
  empirical complexity, the population localized Rademacher complexity
  $r \mapsto \mathcal R_n(\mathcal F; r)$ is sub-root (`isSubRoot_populationLocalizedRademacher`).
  The star hull of a countable class of measurable functions with a common bound satisfies this
  (`isSubRoot_populationLocalizedRademacher_starHull`).

Both are nonnegative for $r \ge 0$ (`empiricalLocalizedRademacher_nonneg`,
`populationLocalizedRademacher_nonneg`), so they are read in $[0, \infty)$ without change. For
$0 < r_1 \le r_2$ and $f$ in the $r_2$-slice, $\sqrt{r_1/r_2}\, f$ lies in the $r_1$-slice by the
star shape, so the $r_2$-slice lies in $\sqrt{r_2/r_1}$ times the $r_1$-slice and its
complexity is at most $\sqrt{r_2/r_1}$ times the complexity of the $r_1$-slice.

The finiteness hypothesis is needed. The complexity is a supremum in the reals: the supremum of an
unbounded set is read as $0$, which would break the monotonicity in $r$, and so is the expectation
of a nonintegrable function. Countability cannot replace it, since a countable nonempty class
star-shaped around $0$ is $\{0\}$: for $f \ne 0$ the functions $\alpha f$ with $\alpha \in [0, 1]$
are distinct.

## References

* P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher complexities*, The Annals of
  Statistics 33(4) (2005).
-/

@[expose] public section

open Filter MeasureTheory Set
open CSLibExt.MachineLearning.GeneralizationBounds (starHull starHull_eq_self_iff IsSubRoot)
open Cslib.MachineLearning.Rademacher
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)
open scoped NNReal Pointwise Topology

namespace Cslib.MachineLearning.Complexity

variable {X : Type*} {n : ℕ}

/-! ### Slices of a star-shaped class -/

-- The complexity of a nonempty set inside `c` times a bounded set is at most `c` times its
-- complexity.
private theorem rademacherComplexity_le_mul {A B : Set (Fin n → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ⊆ c • A) (hB : B.Nonempty) (hA : Bornology.IsBounded A) :
    rademacherComplexity B ≤ c * rademacherComplexity A := by
  calc rademacherComplexity B ≤ rademacherComplexity (c • A) :=
        rademacherComplexity_mono hBA hB (hA.smul₀ c)
    _ = c * rademacherComplexity A := by rw [rademacherComplexity_smul, abs_of_nonneg hc]

-- The complexity of a set containing `0` is nonnegative: each supremum is at least the value
-- `0` at `0`, or is `0` when the correlations are unbounded above.
private theorem rademacherComplexity_nonneg_of_zero_mem {A : Set (Fin n → ℝ)} (h0 : 0 ∈ A) :
    0 ≤ rademacherComplexity A := by
  have hsup : ∀ ε, 0 ≤ supCorr A ε := fun ε ↦ by
    by_cases hb : BddAbove (signCorr ε '' A)
    · exact le_csSup_of_le hb ⟨0, h0, rfl⟩ (by simp [signCorr])
    · rw [supCorr, Real.sSup_of_not_bddAbove hb]
  unfold rademacherComplexity
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ ↦ hsup ε))

-- Along slices `G r` that grow with `r`, contain `0` for `r ≥ 0` and scale by the star shape,
-- the complexity on a sample is nonnegative; it is monotone where the larger slice has bounded
-- sample values; and `R(r₂) √r₁ ≤ R(r₁) √r₂` for `0 < r₁ ≤ r₂` where the `r₁`-slice has bounded
-- sample values.
private theorem rademacherComplexity_slices {G : ℝ → Set (X → ℝ)} (S : Fin n → X)
    (hmono : Monotone G) (hzero : ∀ r, 0 ≤ r → (0 : X → ℝ) ∈ G r)
    (hscale : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → ∀ f ∈ G r₂, √(r₁ / r₂) • f ∈ G r₁) :
    (∀ r, 0 ≤ r → 0 ≤ rademacherComplexity (sampleValues (G r) S)) ∧
      (∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → Bornology.IsBounded (sampleValues (G r₂) S) →
        rademacherComplexity (sampleValues (G r₁) S) ≤
          rademacherComplexity (sampleValues (G r₂) S)) ∧
      (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → Bornology.IsBounded (sampleValues (G r₁) S) →
        rademacherComplexity (sampleValues (G r₂) S) * √r₁ ≤
          rademacherComplexity (sampleValues (G r₁) S) * √r₂) := by
  have hzs : ∀ r, 0 ≤ r → (0 : Fin n → ℝ) ∈ sampleValues (G r) S := fun r hr ↦
    ⟨0, hzero r hr, rfl⟩
  refine ⟨fun r hr ↦ rademacherComplexity_nonneg_of_zero_mem (hzs r hr),
    fun r₁ r₂ hr₁ h12 hb₂ ↦ rademacherComplexity_mono (image_mono (hmono h12))
      ⟨0, hzs r₁ hr₁⟩ hb₂, fun r₁ r₂ hr₁ h12 hb₁ ↦ ?_⟩
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  set c := √(r₂ / r₁) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c * √(r₁ / r₂) = 1 := by
    rw [hc, ← Real.sqrt_mul (div_nonneg hr₂.le hr₁.le), div_mul_div_comm, mul_comm r₂ r₁,
      div_self (mul_pos hr₁ hr₂).ne', Real.sqrt_one]
  have hsub : sampleValues (G r₂) S ⊆ c • sampleValues (G r₁) S := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun j ↦ (√(r₁ / r₂) • f) (S j), ⟨_, hscale r₁ r₂ hr₁ h12 f hf, rfl⟩, ?_⟩
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hcc, one_mul]
  have h := rademacherComplexity_le_mul hc0 hsub ⟨0, hzs r₂ hr₂.le⟩ hb₁
  have hcr : c * √r₁ = √r₂ := by
    rw [hc, ← Real.sqrt_mul (div_nonneg hr₂.le hr₁.le), div_mul_cancel₀ _ hr₁.ne']
  calc rademacherComplexity (sampleValues (G r₂) S) * √r₁
      ≤ c * rademacherComplexity (sampleValues (G r₁) S) * √r₁ :=
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    _ = rademacherComplexity (sampleValues (G r₁) S) * √r₂ := by rw [← hcr]; ring

-- A real function of the radius, nonnegative, monotone and satisfying
-- `Φ(r₂) √r₁ ≤ Φ(r₁) √r₂` for `0 < r₁ ≤ r₂` is sub-root on `[0, ∞)`.
private theorem isSubRoot_of {Φ : ℝ → ℝ} (h0 : ∀ r, 0 ≤ r → 0 ≤ Φ r)
    (hmono : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → Φ r₁ ≤ Φ r₂)
    (hratio : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → Φ r₂ * √r₁ ≤ Φ r₁ * √r₂) :
    IsSubRoot fun r : ℝ≥0 ↦ (Φ r).toNNReal := by
  refine ⟨fun a b hab ↦ Real.toNNReal_le_toNNReal (hmono a b a.2 (by exact_mod_cast hab)),
    fun a ha b hb hab ↦ ?_⟩
  rw [mem_Ioi] at ha hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  change ((Φ b).toNNReal : ℝ) / √(b : ℝ) ≤ ((Φ a).toNNReal : ℝ) / √(a : ℝ)
  rw [Real.coe_toNNReal _ (h0 _ a.coe_nonneg), Real.coe_toNNReal _ (h0 _ b.coe_nonneg),
    div_le_div_iff₀ (Real.sqrt_pos.2 hbR) (Real.sqrt_pos.2 haR)]
  exact hratio a b haR (by exact_mod_cast hab)

-- A star-shaped nonempty class contains `0` and its scalings by `[0, 1]`.
private theorem star_mem {F : Set (X → ℝ)} (hF : F.Nonempty) (hstar : starHull F hF = F)
    {f : X → ℝ} (hf : f ∈ F) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : a • f ∈ F :=
  starConvex_zero_iff.1 ((starHull_eq_self_iff hF).1 hstar) hf ha0 ha1

-- For `0 < r₁ ≤ r₂`, the factor `√(r₁ / r₂)` lies in `[0, 1]` and its square is `r₁ / r₂`.
private theorem sqrt_div_props {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    0 ≤ √(r₁ / r₂) ∧ √(r₁ / r₂) ≤ 1 ∧ √(r₁ / r₂) ^ 2 * r₂ = r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ((div_le_one hr₂).2 h12), ?_⟩
  rw [Real.sq_sqrt (div_nonneg hr₁.le hr₂.le), div_mul_cancel₀ _ hr₂.ne']

-- The empirical slices of a star-shaped class satisfy the hypotheses on slices.
private theorem empirical_slices (F : Set (X → ℝ)) (hF : F.Nonempty) (hstar : starHull F hF = F)
    (S : Fin n → X) :
    Monotone (empiricalSecondMomentSlice F S) ∧
      (∀ r, 0 ≤ r → (0 : X → ℝ) ∈ empiricalSecondMomentSlice F S r) ∧
      (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → ∀ f ∈ empiricalSecondMomentSlice F S r₂,
        √(r₁ / r₂) • f ∈ empiricalSecondMomentSlice F S r₁) ∧
      (∀ r, Bornology.IsBounded (sampleValues (empiricalSecondMomentSlice F S r) S)) := by
  obtain ⟨g, hg⟩ := hF
  have h0F : (0 : X → ℝ) ∈ F := by simpa using star_mem ⟨g, hg⟩ hstar hg le_rfl zero_le_one
  refine ⟨fun r₁ r₂ h f hf ↦ ⟨hf.1, hf.2.trans h⟩, fun r hr ↦ ⟨h0F, by simpa using hr⟩,
    fun r₁ r₂ hr₁ h12 f hf ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨hq0, hq1, hq⟩ := sqrt_div_props hr₁ h12
    refine ⟨star_mem ⟨g, hg⟩ hstar hf.1 hq0 hq1, ?_⟩
    have hsum : (n : ℝ)⁻¹ * ∑ j, ((√(r₁ / r₂) • f) (S j)) ^ 2 =
        √(r₁ / r₂) ^ 2 * ((n : ℝ)⁻¹ * ∑ j, (f (S j)) ^ 2) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring
    change (n : ℝ)⁻¹ * ∑ j, ((√(r₁ / r₂) • f) (S j)) ^ 2 ≤ r₁
    rw [hsum]
    exact (mul_le_mul_of_nonneg_left hf.2 (sq_nonneg _)).trans hq.le
  · refine isBounded_iff_forall_norm_le.2 ⟨√(n * r), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
    have h1 : (f (S j)) ^ 2 ≤ ∑ k, (f (S k)) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (f (S k))) (Finset.mem_univ j)
    have h2 := hf.2
    rw [inv_mul_le_iff₀ hn] at h2
    linarith

/-! ### The empirical localized complexity -/

/-- **For a nonempty class $\mathcal F$ of real functions on $X$, star-shaped around $0$, a
sample $S$ of size $n$ and $r \ge 0$, the empirical localized Rademacher complexity
$\hat{\mathcal R}_n(\mathcal F; r)$ is nonnegative.**

Source: derived here. -/
theorem empiricalLocalizedRademacher_nonneg (F : Set (X → ℝ)) (hF : F.Nonempty)
    (hstar : starHull F hF = F) (S : Fin n → X) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ empiricalLocalizedRademacher F S r := by
  obtain ⟨hm, hz, hs, -⟩ := empirical_slices F hF hstar S
  exact (rademacherComplexity_slices S hm hz hs).1 r hr

/-- **The empirical localized Rademacher complexity of a star-shaped class is sub-root: for a
nonempty class $\mathcal F$ of real functions on $X$, star-shaped around $0$, and a sample $S$
of size $n$, the function $r \mapsto \hat{\mathcal R}_n(\mathcal F; r)$ on $[0, \infty)$ is
nondecreasing and $\hat{\mathcal R}_n(\mathcal F; r)/\sqrt{r}$ is nonincreasing on
$(0, \infty)$.** Here $\hat{\mathcal R}_n(\mathcal F; r)$ is the empirical Rademacher complexity
of the functions of $\mathcal F$ with $\frac1n \sum_j f(S_j)^2 \le r$, read in $[0, \infty)$.

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, The Annals of Statistics 33(4) (2005). -/
theorem isSubRoot_empiricalLocalizedRademacher (F : Set (X → ℝ)) (hF : F.Nonempty)
    (hstar : starHull F hF = F) (S : Fin n → X) :
    IsSubRoot fun r : ℝ≥0 ↦ (empiricalLocalizedRademacher F S r).toNNReal := by
  obtain ⟨hm, hz, hs, hb⟩ := empirical_slices F hF hstar S
  obtain ⟨h0, hmono, hratio⟩ := rademacherComplexity_slices S hm hz hs
  exact isSubRoot_of h0 (fun r₁ r₂ hr₁ h12 ↦ hmono r₁ r₂ hr₁ h12 (hb r₂))
    (fun r₁ r₂ hr₁ h12 ↦ hratio r₁ r₂ hr₁ h12 (hb r₁))

/-! ### The population localized complexity -/

-- The population slices of a star-shaped class satisfy the hypotheses on slices.
private theorem population_slices [MeasurableSpace X] (P : Measure X) (F : Set (X → ℝ))
    (hF : F.Nonempty) (hstar : starHull F hF = F) :
    Monotone (populationSecondMomentSlice P F) ∧
      (∀ r, 0 ≤ r → (0 : X → ℝ) ∈ populationSecondMomentSlice P F r) ∧
      (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → ∀ f ∈ populationSecondMomentSlice P F r₂,
        √(r₁ / r₂) • f ∈ populationSecondMomentSlice P F r₁) := by
  obtain ⟨g, hg⟩ := hF
  have h0F : (0 : X → ℝ) ∈ F := by simpa using star_mem ⟨g, hg⟩ hstar hg le_rfl zero_le_one
  refine ⟨fun r₁ r₂ h f hf ↦ ⟨hf.1, hf.2.trans h⟩, fun r hr ↦ ⟨h0F, by simpa using hr⟩,
    fun r₁ r₂ hr₁ h12 f hf ↦ ?_⟩
  obtain ⟨hq0, hq1, hq⟩ := sqrt_div_props hr₁ h12
  refine ⟨star_mem ⟨g, hg⟩ hstar hf.1 hq0 hq1, ?_⟩
  have hint : ∫ x, ((√(r₁ / r₂) • f) x) ^ 2 ∂P = √(r₁ / r₂) ^ 2 * ∫ x, (f x) ^ 2 ∂P := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact integral_const_mul _ _
  change ∫ x, ((√(r₁ / r₂) • f) x) ^ 2 ∂P ≤ r₁
  rw [hint]
  exact (mul_le_mul_of_nonneg_left hf.2 (sq_nonneg _)).trans hq.le

/-- **For a measure $P$ on $X$, a nonempty class $\mathcal F$ of real functions on $X$,
star-shaped around $0$, a sample size $n$ and $r \ge 0$, the population localized
Rademacher complexity $\mathcal R_n(\mathcal F; r)$ is nonnegative.**

Source: derived here. -/
theorem populationLocalizedRademacher_nonneg [MeasurableSpace X] (P : Measure X)
    (F : Set (X → ℝ)) (hF : F.Nonempty) (hstar : starHull F hF = F)
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ populationLocalizedRademacher P F n r := by
  obtain ⟨hm, hz, hs⟩ := population_slices P F hF hstar
  exact integral_nonneg fun S ↦ (rademacherComplexity_slices (n := n) S hm hz hs).1 r hr

/-- **The population localized Rademacher complexity of a star-shaped class is sub-root: for a
measure $P$ on $X$, a nonempty class $\mathcal F$ of real functions on $X$, star-shaped around
$0$, and a sample size $n$ such that, for every $r \ge 0$, the values on the
sample of the functions of $\mathcal F$ with $\int f^2\, dP \le r$ form a bounded set for almost
every sample and their empirical Rademacher complexity is integrable in the sample, the function
$r \mapsto \mathcal R_n(\mathcal F; r)$ on $[0, \infty)$ is nondecreasing and
$\mathcal R_n(\mathcal F; r)/\sqrt{r}$ is nonincreasing on $(0, \infty)$.** Here
$\mathcal R_n(\mathcal F; r)$ is the expectation over $n$ independent draws from $P$ of that
empirical complexity, read in $[0, \infty)$. The hypothesis says that the complexity is finite:
the empirical supremum of an unbounded set is read as $0$ by the supremum in the reals, and the
monotonicity in $r$ would then fail, and the expectation of a nonintegrable function is read as
$0$. Without it the complexity can be infinite: under the uniform law on $[0, 1]$, the star hull
of the spikes $h \mathbf{1}_{[y, y + h^{-2}]}$, $y \in [0, 1]$, $h \ge 1$, has unbounded values at
every sample point in every slice with $r > 0$.

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, The Annals of Statistics 33(4) (2005). -/
theorem isSubRoot_populationLocalizedRademacher [MeasurableSpace X] (P : Measure X)
    (F : Set (X → ℝ)) (hF : F.Nonempty) (hstar : starHull F hF = F)
    (n : ℕ)
    (hfin : ∀ r : ℝ, 0 ≤ r →
      (∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
        Bornology.IsBounded (sampleValues (populationSecondMomentSlice P F r) S)) ∧
      Integrable (fun S ↦ rademacherComplexity (sampleValues (populationSecondMomentSlice P F r) S))
        (Measure.pi fun _ : Fin n ↦ P)) :
    IsSubRoot fun r : ℝ≥0 ↦ (populationLocalizedRademacher P F n r).toNNReal := by
  obtain ⟨hm, hz, hs⟩ := population_slices P F hF hstar
  have hprops := fun S : Fin n → X ↦ rademacherComplexity_slices S hm hz hs
  refine isSubRoot_of (fun r hr ↦ integral_nonneg fun S ↦ (hprops S).1 r hr)
    (fun r₁ r₂ hr₁ h12 ↦ integral_mono_ae (hfin r₁ hr₁).2 (hfin r₂ (hr₁.trans h12)).2 ?_)
    (fun r₁ r₂ hr₁ h12 ↦ ?_)
  · filter_upwards [(hfin r₂ (hr₁.trans h12)).1] with S hS
    exact (hprops S).2.1 r₁ r₂ hr₁ h12 hS
  · unfold populationLocalizedRademacher
    rw [← integral_mul_const, ← integral_mul_const]
    refine integral_mono_ae ((hfin r₂ (hr₁.le.trans h12)).2.mul_const _)
      ((hfin r₁ hr₁.le).2.mul_const _) ?_
    filter_upwards [(hfin r₁ hr₁.le).1] with S hS
    exact (hprops S).2.2 r₁ r₂ hr₁ h12 hS

-- The slices of the star hull of a countable class are pointwise separable: the functions `q • g`
-- of the slice with `q` rational are dense for pointwise convergence, since `α • g` is the limit
-- of `q • g` along rationals `q ≤ α`, whose second moments are at most that of `α • g`.
private theorem pointwiseSeparable_slice_starHull [MeasurableSpace X] (P : Measure X)
    {G : Set (X → ℝ)} (hGc : G.Countable) (hG : G.Nonempty) (r : ℝ) :
    PointwiseSeparable
      fun f : populationSecondMomentSlice P (starHull G hG) r ↦ (f : X → ℝ) := by
  refine ⟨Subtype.val ⁻¹' image2 (fun (q : ℚ) (g : X → ℝ) ↦ (q : ℝ) • g) univ G,
    (countable_univ.image2 hGc _).preimage Subtype.val_injective, ?_⟩
  rintro ⟨_, ⟨α, hα, g, hg, rfl⟩, hr⟩
  set q : ℕ → ℚ := fun m ↦ (⌊α * m⌋₊ : ℚ) / m with hq
  have hqr : ∀ m, ((q m : ℚ) : ℝ) = (⌊α * m⌋₊ : ℝ) / m := fun m ↦ by simp [hq]
  have hq0 : ∀ m, (0 : ℝ) ≤ q m := fun m ↦ by rw [hqr]; positivity
  have hqα : ∀ m, (q m : ℝ) ≤ α := fun m ↦ by
    rw [hqr]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg m) hα.1
      (Nat.floor_le (mul_nonneg hα.1 (Nat.cast_nonneg m)))
  have hlim : Tendsto (fun m ↦ (q m : ℝ)) atTop (𝓝 α) := by
    simp only [hqr]
    exact (tendsto_nat_floor_mul_div_atTop hα.1).comp tendsto_natCast_atTop_atTop
  have hsq : ∀ a : ℝ, ∫ x, ((a • g) x) ^ 2 ∂P = a ^ 2 * ∫ x, (g x) ^ 2 ∂P := fun a ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact integral_const_mul _ _
  refine ⟨fun m ↦ ⟨(q m : ℝ) • g, ⟨q m, ⟨hq0 m, (hqα m).trans hα.2⟩, g, hg, rfl⟩, ?_⟩,
    fun m ↦ ⟨q m, mem_univ _, g, hg, rfl⟩, fun z ↦ ?_⟩
  · have hr' : ∫ x, ((α • g) x) ^ 2 ∂P ≤ r := hr
    rw [hsq] at hr'
    refine (hsq _).le.trans ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq0 m) (hqα m) 2)
      (integral_nonneg fun x ↦ sq_nonneg _)).trans hr'
  · exact hlim.mul_const (g z)

/-- **For a probability law $P$ on $X$, a countable nonempty class $\mathcal G$ of measurable real
functions on $X$ with $|g| \le b$ for every $g \in \mathcal G$, its star hull
$\mathcal F = \{\alpha g : \alpha \in [0, 1],\ g \in \mathcal G\}$ around $0$ and a sample size
$n$, the population localized Rademacher complexity $r \mapsto \mathcal R_n(\mathcal F; r)$ is
sub-root on $[0, \infty)$.** The bound makes every slice bounded on every sample. The empirical
complexity of a slice is measurable in the sample, hence integrable, because the functions $q g$ of
the slice with $q$ rational and $g \in \mathcal G$ are dense in it for pointwise convergence.

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, The Annals of Statistics 33(4) (2005). -/
theorem isSubRoot_populationLocalizedRademacher_starHull [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (G : Set (X → ℝ)) (hGc : G.Countable) (hG : G.Nonempty)
    (hmeas : ∀ g ∈ G, Measurable g) {b : ℝ} (hb : ∀ g ∈ G, ∀ x, |g x| ≤ b) (n : ℕ) :
    IsSubRoot fun r : ℝ≥0 ↦ (populationLocalizedRademacher P (starHull G hG) n r).toNNReal := by
  have hF : (starHull G hG).Nonempty := by
    obtain ⟨g, hg⟩ := id hG
    exact ⟨g, 1, ⟨zero_le_one, le_rfl⟩, g, hg, one_smul ℝ g⟩
  have hstar : starHull (starHull G hG) hF = starHull G hG := by
    rw [starHull_eq_self_iff, starConvex_zero_iff]
    rintro _ ⟨α, hα, g, hg, rfl⟩ a ha0 ha1
    exact ⟨a * α, ⟨mul_nonneg ha0 hα.1, (mul_le_of_le_one_left hα.1 ha1).trans hα.2⟩, g, hg,
      mul_smul a α g⟩
  have hFb : ∀ f ∈ starHull G hG, ∀ x, |f x| ≤ b := by
    rintro _ ⟨α, hα, g, hg, rfl⟩ x
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hα.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans (hb g hg x)
  have hFm : ∀ f ∈ starHull G hG, Measurable f := by
    rintro _ ⟨α, -, g, hg, rfl⟩
    exact (hmeas g hg).const_smul α
  refine isSubRoot_populationLocalizedRademacher P _ hF hstar n fun r _ ↦ ?_
  have hnorm : ∀ S : Fin n → X,
      ∀ a ∈ sampleValues (populationSecondMomentSlice P (starHull G hG) r) S, ‖a‖ ≤ max b 0 := by
    rintro S _ ⟨f, hf, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hFb f hf.1 (S j)).trans (le_max_left _ _)
  have hrange : range (fun f : populationSecondMomentSlice P (starHull G hG) r ↦ (f : X → ℝ)) =
      populationSecondMomentSlice P (starHull G hG) r := Subtype.range_coe
  have hmS := measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable (n := n)
    (F := fun f : populationSecondMomentSlice P (starHull G hG) r ↦ (f : X → ℝ)) (a := -b) (b := b)
    (fun f ↦ hFm f f.2.1) (fun f x ↦ abs_le.1 (hFb f f.2.1 x))
    (pointwiseSeparable_slice_starHull P hGc hG r)
  rw [hrange] at hmS
  refine ⟨Eventually.of_forall fun S ↦ isBounded_iff_forall_norm_le.2 ⟨_, hnorm S⟩,
    Integrable.of_bound hmS.aestronglyMeasurable (max b 0) (Eventually.of_forall fun S ↦ ?_)⟩
  have hle := abs_rademacherComplexity_sampleValues_le (B := max b 0) (le_max_right _ _)
    (F := fun f : populationSecondMomentSlice P (starHull G hG) r ↦ (f : X → ℝ))
    (fun f x ↦ (hFb f f.2.1 x).trans (le_max_left _ _)) S
  rwa [hrange, ← Real.norm_eq_abs] at hle

end Cslib.MachineLearning.Complexity
