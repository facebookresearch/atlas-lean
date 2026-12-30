/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Basic

/-!
# Objectives of laws that are indifferent to mixtures

An objective `K` of probability laws is *indifferent to mixtures* if mixing laws that `K` ranks
higher, with the same weights, never gives a law that `K` ranks lower than the corresponding
mixture of the lower-ranked laws. Expected utilities `μ ↦ ∫ f dμ` are indifferent to mixtures,
and so is every strictly increasing function of an expected utility.

* `mean_functional_counterexample`: the objective `K(μ) = φ(∫ x dμ)` on laws on the real line,
  with `φ(m) = max(m, 2m)`, is indifferent to mixtures, Lipschitz for the Wasserstein distance of
  order `1` and unchanged in its ranking by positive scalings of the return, but it is not an
  expected utility.
* `exists_increasing_comp_expected_utility`: on the probability measures on a compact metric
  space, an objective that is continuous for weak convergence and indifferent to mixtures is a
  strictly increasing function of an expected utility with a continuous utility function, and
  both rank the measures in the same way.

## References

* [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos
  and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
  Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read:
  Definitions 9 to 11, Section 5.8, Theorem 21, Theorem 40 and Appendix G).
-/

@[expose] public section

namespace MathlibExt.Economics.ExpectedUtility

open _root_.MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein
  enorm_integral_sub_le_mul_wasserstein_one)

/-! ### The counterexample -/

-- The function `m ↦ max(m, 2m)` is strictly increasing.
private lemma max_two_mul_lt_iff {a b : ℝ} : max a (2 * a) < max b (2 * b) ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    have : max b (2 * b) ≤ max a (2 * a) := max_le_max hab (by linarith)
    linarith
  · intro h
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
    · linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith

-- The same for non-strict inequalities.
private lemma max_two_mul_le_iff {a b : ℝ} : max a (2 * a) ≤ max b (2 * b) ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, max_two_mul_lt_iff]

/-- **The mean through a kinked increasing function is indifferent to mixtures but is not an
expected utility.** For a probability measure $\mu$ on the real numbers let
$K(\mu) = \varphi\bigl(\int x \, d\mu(x)\bigr)$, where $\varphi(m) = \max(m, 2m)$ is strictly
increasing and $2$-Lipschitz. Then:

1. $K$ is indifferent to mixtures: if $\rho$ is a probability measure on a measurable space $I$
   and $\kappa_i$, $\kappa'_i$ ($i \in I$) are probability measures on the real numbers that
   depend measurably on $i$, with $K(\kappa'_i) \le K(\kappa_i)$ for every $i$, and if the
   mixtures $\int \kappa_i \, d\rho(i)$ and $\int \kappa'_i \, d\rho(i)$ have a finite first
   moment, then
   $K\bigl(\int \kappa'_i \, d\rho(i)\bigr) \le K\bigl(\int \kappa_i \, d\rho(i)\bigr)$;
2. $K$ is $2$-Lipschitz for the Wasserstein distance of order $1$ on the probability measures
   with a finite first moment: $|K(\mu) - K(\nu)| \le 2\, W_1(\mu, \nu)$, where $W_1(\mu, \nu)$ is
   the infimum of $\mathbb{E}|X - Y|$ over the pairs of random variables with laws $\mu$ and $\nu$;
3. for every $\gamma \ge 0$, if $K(\nu) \le K(\mu)$ then the images of $\nu$ and $\mu$ under
   $x \mapsto \gamma x$ satisfy the same inequality;
4. there is no function $f$ on the real numbers with $K(\mu) = \int f \, d\mu$ for every
   probability measure $\mu$ with a finite first moment.

Source: derived here. Background: [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A.
Barreto, D. Abel, R. Munos and W. Dabney, *Optimizing Return Distributions with Distributional
Dynamic Programming*, Journal of Machine Learning Research 26(185), 1–90,
2025][avilapires2025optimizing] (read: Definitions 9 to 11 and Theorem 21 with its proof in Appendix
G), whose Theorem 21 states that an objective that is indifferent to mixtures and Lipschitz is an
expected utility; items 1, 2 and 4 contradict it. -/
theorem mean_functional_counterexample (K : Measure ℝ → ℝ)
    (hK : ∀ μ, K μ = max (∫ x, x ∂μ) (2 * ∫ x, x ∂μ)) :
    (∀ {I : Type*} [MeasurableSpace I] (ρ : Measure I) [IsProbabilityMeasure ρ]
      (κ κ' : Kernel I ℝ) [IsMarkovKernel κ] [IsMarkovKernel κ'],
      (∀ i, K (κ' i) ≤ K (κ i)) → Integrable id (κ ∘ₘ ρ) → Integrable id (κ' ∘ₘ ρ) →
        K (κ' ∘ₘ ρ) ≤ K (κ ∘ₘ ρ)) ∧
    (∀ μ ν : ProbabilityMeasure ℝ, Integrable id (μ : Measure ℝ) → Integrable id (ν : Measure ℝ) →
      ENNReal.ofReal |K μ - K ν| ≤ 2 * wasserstein 1 μ ν) ∧
    (∀ γ : ℝ, 0 ≤ γ → ∀ μ ν : Measure ℝ, K ν ≤ K μ →
      K (ν.map (fun x => γ * x)) ≤ K (μ.map (fun x => γ * x))) ∧
    ¬ ∃ f : ℝ → ℝ, ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable id μ →
      K μ = ∫ x, f x ∂μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ ρ _ κ κ' _ _ hle hint hint'
    -- the mean of a mixture is the mixture of the means
    have hmean : ∀ (κ : Kernel I ℝ) [IsMarkovKernel κ], Integrable id (κ ∘ₘ ρ) →
        Integrable (fun i => ∫ x, x ∂κ i) ρ ∧ ∫ x, x ∂(κ ∘ₘ ρ) = ∫ i, ∫ x, x ∂κ i ∂ρ := by
      intro κ _ hint
      rw [Measure.comp_eq_comp_const_apply] at hint ⊢
      refine ⟨?_, ?_⟩
      · have h := hint.integral_comp
        simpa [Kernel.const_apply] using h
      · have h := Kernel.integral_comp hint
        simpa [Kernel.const_apply] using h
    obtain ⟨hi, he⟩ := hmean κ hint
    obtain ⟨hi', he'⟩ := hmean κ' hint'
    rw [hK, hK, max_two_mul_le_iff, he, he']
    exact integral_mono hi' hi fun i => by
      have := hle i
      rwa [hK, hK, max_two_mul_le_iff] at this
  · intro μ ν hμ hν
    have hw := enorm_integral_sub_le_mul_wasserstein_one
      (f := id) (L := 1) LipschitzWith.id hμ hν
    simp only [id, ENNReal.coe_one, one_mul] at hw
    rw [hK, hK]
    calc ENNReal.ofReal |max (∫ x, x ∂(μ : Measure ℝ)) (2 * ∫ x, x ∂(μ : Measure ℝ)) -
          max (∫ x, x ∂(ν : Measure ℝ)) (2 * ∫ x, x ∂(ν : Measure ℝ))|
        ≤ ENNReal.ofReal (2 * |∫ x, x ∂(μ : Measure ℝ) - ∫ x, x ∂(ν : Measure ℝ)|) := by
          refine ENNReal.ofReal_le_ofReal ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
          rw [← mul_sub, abs_mul, abs_two]
          exact max_le (by linarith [abs_nonneg (∫ x, x ∂(μ : Measure ℝ) -
            ∫ x, x ∂(ν : Measure ℝ))]) le_rfl
      _ = 2 * ‖∫ x, x ∂(μ : Measure ℝ) - ∫ x, x ∂(ν : Measure ℝ)‖ₑ := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Real.eNorm_eq_ofReal_abs]
      _ ≤ 2 * wasserstein 1 μ ν := by gcongr
  · intro γ hγ μ ν hle
    have hmap : ∀ σ : Measure ℝ, ∫ x, x ∂(σ.map fun x => γ * x) = γ * ∫ x, x ∂σ := fun σ => by
      rw [integral_map (f := fun x : ℝ => x) (by fun_prop) measurable_id.aestronglyMeasurable,
        integral_const_mul]
    rw [hK, hK, max_two_mul_le_iff, hmap, hmap]
    rw [hK, hK, max_two_mul_le_iff] at hle
    exact mul_le_mul_of_nonneg_left hle hγ
  · rintro ⟨f, hf⟩
    -- on a point mass the expected utility is the value of `f`, so `f(x) = max(x, 2x)`
    have hdirac : ∀ y : ℝ, f y = max y (2 * y) := fun y => by
      have h := hf (Measure.dirac y) inferInstance (integrable_dirac (by simp))
      rw [hK, integral_dirac, integral_dirac] at h
      exact h.symm
    set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    have hμ : IsProbabilityMeasure μ := ⟨by
      simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact ENNReal.inv_two_add_inv_two⟩
    have hint : ∀ g : ℝ → ℝ, Integrable g μ := fun g =>
      ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
    have hsum : ∀ g : ℝ → ℝ, ∫ x, g x ∂μ = 2⁻¹ * g (-1) + 2⁻¹ * g 1 := fun g => by
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      simp
    have h := hf μ hμ (hint id)
    rw [hK, hsum, hsum, hdirac, hdirac] at h
    norm_num at h

/-! ### The corrected statement on a compact metric space -/

section Compact

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

-- A weight clamped to `[0, 1]`.
private noncomputable def clampUnit (β : ℝ) : ℝ := max 0 (min β 1)

-- The clamped weight lies in `[0, 1]` and is unchanged there.
private lemma clampUnit_nonneg (β : ℝ) : 0 ≤ clampUnit β := le_max_left _ _

private lemma clampUnit_le_one (β : ℝ) : clampUnit β ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

private lemma clampUnit_of_mem {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : clampUnit β = β := by
  simp [clampUnit, min_eq_left h1, max_eq_right h0]

-- The law `β δ_b + (1 - β) δ_w`, with the weight clamped to `[0, 1]`.
private noncomputable def twoPoint (b w : X) (β : ℝ) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (clampUnit β) • Measure.dirac b +
    ENNReal.ofReal (1 - clampUnit β) • Measure.dirac w, ⟨by
      have h := clampUnit_le_one β
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (clampUnit_nonneg β) (by linarith), add_sub_cancel,
        ENNReal.ofReal_one]⟩⟩

-- Integrals against a law with two atoms.
private lemma integral_two_atoms {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y z : Y) (h : Y → ℝ) :
    ∫ x, h x ∂(ENNReal.ofReal s • Measure.dirac y + ENNReal.ofReal (1 - s) • Measure.dirac z) =
      s * h y + (1 - s) * h z := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hs0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

-- Integrals against `twoPoint b w β`.
private lemma integral_twoPoint (b w : X) (β : ℝ) (h : X → ℝ) :
    ∫ x, h x ∂(twoPoint b w β : Measure X) = clampUnit β * h b + (1 - clampUnit β) * h w :=
  integral_two_atoms (clampUnit_nonneg β) (clampUnit_le_one β) b w h

omit [CompactSpace X] in
-- Two laws with the same integrals of bounded continuous functions are equal.
private lemma ext_integral {μ ν : ProbabilityMeasure X}
    (h : ∀ f : X →ᵇ ℝ, ∫ x, f x ∂(μ : Measure X) = ∫ x, f x ∂(ν : Measure X)) : μ = ν := by
  have := μ.prop
  have := ν.prop
  exact Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure h)

-- The law `twoPoint b w β` depends continuously on `β`.
private lemma continuous_twoPoint (b w : X) : Continuous (twoPoint b w) :=
  ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun h => by
    simp only [integral_twoPoint]
    unfold clampUnit
    fun_prop

omit [CompactSpace X] in
-- Mixture indifference for two components with weights `s` and `1 - s`.
private lemma mix_two_le (K : ProbabilityMeasure X → ℝ)
    (hmix : ∀ {I : Type} [MeasurableSpace I] (ρ : Measure I) [IsProbabilityMeasure ρ]
      (κ κ' : Kernel I X) [IsMarkovKernel κ] [IsMarkovKernel κ'],
      (∀ i, K ⟨κ' i, inferInstance⟩ ≤ K ⟨κ i, inferInstance⟩) →
        K ⟨κ' ∘ₘ ρ, inferInstance⟩ ≤ K ⟨κ ∘ₘ ρ, inferInstance⟩)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {p q p' q' μ μ' : ProbabilityMeasure X}
    (hp : K p' ≤ K p) (hq : K q' ≤ K q)
    (hμ : ∀ h : X →ᵇ ℝ, ∫ x, h x ∂(μ : Measure X) =
      s * ∫ x, h x ∂(p : Measure X) + (1 - s) * ∫ x, h x ∂(q : Measure X))
    (hμ' : ∀ h : X →ᵇ ℝ, ∫ x, h x ∂(μ' : Measure X) =
      s * ∫ x, h x ∂(p' : Measure X) + (1 - s) * ∫ x, h x ∂(q' : Measure X)) :
    K μ' ≤ K μ := by
  set ρ : Measure Bool := ENNReal.ofReal s • Measure.dirac true +
    ENNReal.ofReal (1 - s) • Measure.dirac false
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hs0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]⟩
  let κ : Kernel Bool X := Kernel.ofFunOfCountable fun i => if i then (p : Measure X) else q
  let κ' : Kernel Bool X := Kernel.ofFunOfCountable fun i => if i then (p' : Measure X) else q'
  have hκ : IsMarkovKernel κ := ⟨fun i => by
    cases i
    · change IsProbabilityMeasure (q : Measure X); infer_instance
    · change IsProbabilityMeasure (p : Measure X); infer_instance⟩
  have hκ' : IsMarkovKernel κ' := ⟨fun i => by
    cases i
    · change IsProbabilityMeasure (q' : Measure X); infer_instance
    · change IsProbabilityMeasure (p' : Measure X); infer_instance⟩
  have hint : ∀ (σ : Kernel Bool X) [IsMarkovKernel σ] (h : X →ᵇ ℝ),
      ∫ x, h x ∂(σ ∘ₘ ρ) = s * ∫ x, h x ∂σ true + (1 - s) * ∫ x, h x ∂σ false := by
    intro σ _ h
    rw [Measure.integral_bind ρ σ (h.integrable _)]
    exact integral_two_atoms hs0 hs1 true false _
  have h1 : μ = ⟨κ ∘ₘ ρ, inferInstance⟩ := ext_integral fun h => by
    rw [hμ h]
    exact (hint κ h).symm
  have h2 : μ' = ⟨κ' ∘ₘ ρ, inferInstance⟩ := ext_integral fun h => by
    rw [hμ' h]
    exact (hint κ' h).symm
  rw [h1, h2]
  refine hmix ρ κ κ' fun i => ?_
  cases i
  · exact hq
  · exact hp

/-- **A continuous objective that is indifferent to mixtures is an increasing function of an
expected utility.** Let $X$ be a compact metric space and $K$ a real function on the probability
measures on $X$, continuous for the weak convergence of probability measures. Suppose that $K$ is
indifferent to mixtures: whenever $\rho$ is a probability measure on a measurable space $I$ and
$\kappa_i$, $\kappa'_i$ ($i \in I$) are probability measures on $X$ that depend measurably on $i$
with $K(\kappa'_i) \le K(\kappa_i)$ for every $i$, the mixtures satisfy $K\bigl(\int \kappa'_i \,
d\rho(i)\bigr) \le K\bigl(\int \kappa_i \, d\rho(i)\bigr)$. Then there are a continuous function
$f : X \to \mathbb{R}$ and a function $\varphi$ on the real numbers, strictly increasing on the set
of the values of $U(\mu) = \int f \, d\mu$, such that $K(\mu) = \varphi(U(\mu))$ for every
probability measure $\mu$ on $X$. In particular $K(\nu) \le K(\mu)$ if and only if
$U(\nu) \le U(\mu)$.

Source: derived here, on a compact metric space. Background: [B. Ávila Pires, M. Rowland, D. Borsa,
Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos and W. Dabney, *Optimizing Return
Distributions with Distributional Dynamic Programming*, Journal of Machine Learning Research
26(185), 1–90, 2025][avilapires2025optimizing] (read: Theorem 21 with its proof in Appendix G, and
Theorem 40), whose Theorem 21 concludes that $K$ itself is an expected utility; that conclusion
fails, and the statement here keeps its intent: $K$ ranks laws like an expected utility. Further
background, for orders on laws that are represented by an expected utility: I. N. Herstein and J.
Milnor, *An axiomatic approach to measurable utility*, Econometrica 21(2), 291–297, 1953 (not read;
unverified); J.-M. Grandmont, *Continuity properties of a von Neumann–Morgenstern utility*, Journal
of Economic Theory 4(1), 45–57, 1972 (not read; unverified). -/
theorem exists_increasing_comp_expected_utility (K : ProbabilityMeasure X → ℝ) (hK : Continuous K)
    (hmix : ∀ {I : Type} [MeasurableSpace I] (ρ : Measure I) [IsProbabilityMeasure ρ]
      (κ κ' : Kernel I X) [IsMarkovKernel κ] [IsMarkovKernel κ'],
      (∀ i, K ⟨κ' i, inferInstance⟩ ≤ K ⟨κ i, inferInstance⟩) →
        K ⟨κ' ∘ₘ ρ, inferInstance⟩ ≤ K ⟨κ ∘ₘ ρ, inferInstance⟩) :
    ∃ (f : X → ℝ) (φ : ℝ → ℝ), Continuous f ∧
      (∀ μ : ProbabilityMeasure X, K μ = φ (∫ x, f x ∂(μ : Measure X))) ∧
      StrictMonoOn φ (Set.range fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) ∧
      ∀ μ ν : ProbabilityMeasure X,
        K ν ≤ K μ ↔ ∫ x, f x ∂(ν : Measure X) ≤ ∫ x, f x ∂(μ : Measure X) := by
  -- an empty space has no probability measure
  rcases isEmpty_or_nonempty X with hX | hX
  · have h0 : ∀ μ : ProbabilityMeasure X, False := fun μ => hX.false μ.nonempty.some
    exact ⟨fun _ => 0, id, continuous_const, fun μ => (h0 μ).elim, strictMono_id.strictMonoOn _,
      fun μ => (h0 μ).elim⟩
  -- the last conclusion follows from the others
  suffices h : ∃ (f : X → ℝ) (φ : ℝ → ℝ), Continuous f ∧
      (∀ μ : ProbabilityMeasure X, K μ = φ (∫ x, f x ∂(μ : Measure X))) ∧
      StrictMonoOn φ (Set.range fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) by
    obtain ⟨f, φ, hf, hKφ, hφ⟩ := h
    refine ⟨f, φ, hf, hKφ, hφ, fun μ ν => ?_⟩
    rw [hKφ, hKφ]
    exact hφ.le_iff_le ⟨ν, rfl⟩ ⟨μ, rfl⟩
  -- point masses and the mixture over `X` itself
  set δ : X → ProbabilityMeasure X := diracProba
  have hδ : Continuous fun x => K (δ x) := hK.comp continuous_diracProba
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hδ.continuousOn
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hδ.continuousOn
  have hbx : ∀ x, K (δ x) ≤ K (δ b) := fun x => hb (Set.mem_univ x)
  have hwx : ∀ x, K (δ w) ≤ K (δ x) := fun x => hw (Set.mem_univ x)
  let κδ : Kernel X X := Kernel.deterministic id measurable_id
  have hκδ : ∀ x, (⟨κδ x, inferInstance⟩ : ProbabilityMeasure X) = δ x := fun x =>
    Subtype.ext (Kernel.deterministic_apply measurable_id x)
  have hκδμ : ∀ μ : ProbabilityMeasure X, (⟨κδ ∘ₘ (μ : Measure X), inferInstance⟩ :
      ProbabilityMeasure X) = μ := fun μ => ext_integral fun h => by
    change ∫ x, h x ∂(κδ ∘ₘ (μ : Measure X)) = _
    rw [Measure.integral_bind _ _ (h.integrable _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ∫ y, h y ∂(Measure.dirac x) = h x
    exact integral_dirac _ _
  -- every law lies between the worst and the best point mass
  have hbound : ∀ μ : ProbabilityMeasure X, K (δ w) ≤ K μ ∧ K μ ≤ K (δ b) := by
    intro μ
    have hconst : ∀ y, (⟨Kernel.const X (δ y : Measure X) ∘ₘ (μ : Measure X), inferInstance⟩ :
        ProbabilityMeasure X) = δ y := fun y => ext_integral fun h => by
      change ∫ x, h x ∂(Kernel.const X (δ y : Measure X) ∘ₘ (μ : Measure X)) = _
      rw [Measure.integral_bind _ _ (h.integrable _)]
      simp [Kernel.const_apply]
    constructor
    · have h := hmix (μ : Measure X) κδ (Kernel.const X (δ w : Measure X)) fun x => by
        rw [hκδ]
        exact hwx x
      rwa [hconst, hκδμ] at h
    · have h := hmix (μ : Measure X) (Kernel.const X (δ b : Measure X)) κδ fun x => by
        rw [hκδ]
        exact hbx x
      rwa [hconst, hκδμ] at h
  by_cases hflat : K (δ b) ≤ K (δ w)
  · -- a constant objective
    refine ⟨fun _ => 0, fun _ => K (δ b), continuous_const, fun μ => ?_, ?_⟩
    · exact le_antisymm (hbound μ).2 ((hbound μ).1.trans' hflat)
    · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ hlt
      simp at hlt
  push Not at hflat
  -- the segment from the worst to the best point mass
  set g : ℝ → ℝ := fun β => K (twoPoint b w β)
  have hg : Continuous g := hK.comp (continuous_twoPoint b w)
  have htwo : ∀ β, 0 ≤ β → β ≤ 1 → ∀ h : X →ᵇ ℝ,
      ∫ x, h x ∂(twoPoint b w β : Measure X) = β * h b + (1 - β) * h w := fun β h0 h1 h => by
    rw [integral_twoPoint, clampUnit_of_mem h0 h1]
  have hg0 : g 0 = K (δ w) := congrArg K (ext_integral fun h => by
    rw [htwo 0 le_rfl zero_le_one]
    simp [δ, diracProba])
  have hg1 : g 1 = K (δ b) := congrArg K (ext_integral fun h => by
    rw [htwo 1 zero_le_one le_rfl]
    simp [δ, diracProba])
  -- mixing two points of the segment
  have hseg : ∀ {a c s : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 →
      ∀ h : X →ᵇ ℝ, ∫ x, h x ∂(twoPoint b w (s * a + (1 - s) * c) : Measure X) =
        s * ∫ x, h x ∂(twoPoint b w a : Measure X) +
          (1 - s) * ∫ x, h x ∂(twoPoint b w c : Measure X) := by
    intro a c s ha0 ha1 hc0 hc1 hs0 hs1 h
    have hm0 : 0 ≤ s * a + (1 - s) * c := by nlinarith
    have hm1 : s * a + (1 - s) * c ≤ 1 := by nlinarith
    rw [htwo _ hm0 hm1, htwo a ha0 ha1, htwo c hc0 hc1]
    ring
  have hsub : ∀ {a e c s : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ e → e ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 →
      g a = g e → g (s * a + (1 - s) * c) = g (s * e + (1 - s) * c) := by
    intro a e c s ha0 ha1 he0 he1 hc0 hc1 hs0 hs1 hae
    exact le_antisymm
      (mix_two_le K hmix hs0 hs1 hae.le le_rfl (hseg he0 he1 hc0 hc1 hs0 hs1)
        (hseg ha0 ha1 hc0 hc1 hs0 hs1))
      (mix_two_le K hmix hs0 hs1 hae.ge le_rfl (hseg ha0 ha1 hc0 hc1 hs0 hs1)
        (hseg he0 he1 hc0 hc1 hs0 hs1))
  -- `g` is monotone on `[0, 1]`
  have hmono : ∀ {β₁ β₂ : ℝ}, 0 ≤ β₁ → β₂ ≤ 1 → β₁ ≤ β₂ → g β₁ ≤ g β₂ := by
    intro β₁ β₂ h0 h1 h12
    rcases eq_or_lt_of_le (h12.trans h1) with h | h
    · rw [h, show β₂ = 1 by linarith]
    · set t := (β₂ - β₁) / (1 - β₁)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have htm : t * (1 - β₁) = β₂ - β₁ := div_mul_cancel₀ _ (by linarith)
      have hβ₂ : β₂ = t * 1 + (1 - t) * β₁ := by linear_combination (-1 : ℝ) * htm
      have hβ₁ : β₁ = t * β₁ + (1 - t) * β₁ := by ring
      have h := mix_two_le K hmix ht0 ht1 (p := twoPoint b w 1) (q := twoPoint b w β₁)
        (p' := twoPoint b w β₁) (q' := twoPoint b w β₁) (μ := twoPoint b w β₂)
        (μ' := twoPoint b w β₁) ((hbound _).2.trans hg1.ge) le_rfl
        (fun h => by rw [hβ₂]; exact hseg zero_le_one le_rfl h0 (by linarith) ht0 ht1 h)
        (fun h => by
          conv_lhs => rw [hβ₁]
          exact hseg h0 (by linarith) h0 (by linarith) ht0 ht1 h)
      exact h
  -- `g` is strictly increasing on `[0, 1]`
  have hstrict : StrictMonoOn g (Set.Icc 0 1) := by
    intro β₁ hβ₁ β₂ hβ₂ h12
    refine lt_of_le_of_ne (hmono hβ₁.1 hβ₂.2 h12.le) fun heq => ?_
    set L := {x ∈ Set.Icc (0 : ℝ) 1 | g x = g β₁}
    have hLc : IsClosed L := isClosed_Icc.inter (isClosed_eq hg continuous_const)
    have hLb : BddBelow L := ⟨0, fun x hx => hx.1.1⟩
    have hLa : BddAbove L := ⟨1, fun x hx => hx.1.2⟩
    have hLn : L.Nonempty := ⟨β₁, hβ₁, rfl⟩
    have ha := hLc.csInf_mem hLn hLb
    have he := hLc.csSup_mem hLn hLa
    set a := sInf L
    set e := sSup L
    have hae : a < e := lt_of_le_of_lt (csInf_le hLb ⟨hβ₁, rfl⟩)
      (lt_of_lt_of_le h12 (le_csSup hLa ⟨hβ₂, heq.symm⟩))
    -- the level set reaches `0`
    have ha0 : a = 0 := by
      by_contra hne
      have hapos : 0 < a := lt_of_le_of_ne ha.1.1 (Ne.symm hne)
      have hepos : 0 < e := hapos.trans hae
      set s := a / e
      have hs0 : 0 ≤ s := div_nonneg hapos.le hepos.le
      have hs1 : s ≤ 1 := (div_le_one hepos).2 hae.le
      have h := hsub ha.1.1 ha.1.2 he.1.1 he.1.2 le_rfl zero_le_one hs0 hs1 (ha.2.trans he.2.symm)
      have hse : s * e = a := div_mul_cancel₀ a hepos.ne'
      simp only [mul_zero, add_zero] at h
      rw [hse] at h
      have hmem : s * a ∈ L := ⟨⟨mul_nonneg hs0 hapos.le, by nlinarith [ha.1.2]⟩, h.trans ha.2⟩
      have hlt : s * a < a := by
        have : s < 1 := (div_lt_one hepos).2 hae
        nlinarith
      exact absurd (csInf_le hLb hmem) (not_le.2 hlt)
    -- the level set reaches `1`
    have he1 : e = 1 := by
      by_contra hne
      have helt : e < 1 := lt_of_le_of_ne he.1.2 hne
      set s := (1 - e) / (1 - a)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith [ha.1.2, hae])
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hslt : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have h := hsub ha.1.1 ha.1.2 he.1.1 he.1.2 zero_le_one le_rfl hs0 hs1 (ha.2.trans he.2.symm)
      have hsm : s * (1 - a) = 1 - e := div_mul_cancel₀ _ (by linarith)
      have hsa : s * a + (1 - s) * 1 = e := by linear_combination (-1 : ℝ) * hsm
      rw [hsa] at h
      have hmem : s * e + (1 - s) * 1 ∈ L :=
        ⟨⟨by nlinarith [he.1.1], by nlinarith⟩, h.symm.trans he.2⟩
      have hgt : e < s * e + (1 - s) * 1 := by nlinarith
      exact absurd (le_csSup hLa hmem) (not_le.2 hgt)
    have h0 : g 0 = g 1 := by
      have h0L : (0 : ℝ) ∈ L := ha0 ▸ ha
      have h1L : (1 : ℝ) ∈ L := he1 ▸ he
      exact h0L.2.trans h1L.2.symm
    rw [hg0, hg1] at h0
    exact absurd h0 (ne_of_lt hflat)
  -- the calibration `f`: `g (f x) = K (δ x)`, continuous
  have hgI : ∀ β ∈ Set.Icc (0 : ℝ) 1, g β ∈ Set.Icc (g 0) (g 1) := fun β hβ =>
    ⟨hmono le_rfl hβ.2 hβ.1, hmono hβ.1 le_rfl hβ.2⟩
  let G : Set.Icc (0 : ℝ) 1 → Set.Icc (g 0) (g 1) := fun β => ⟨g β, hgI β β.2⟩
  have hGbij : Function.Bijective G := by
    refine ⟨fun β₁ β₂ h => Subtype.ext (hstrict.injOn β₁.2 β₂.2 (congrArg Subtype.val h)),
      fun y => ?_⟩
    obtain ⟨β, hβ, hgβ⟩ := intermediate_value_Icc zero_le_one hg.continuousOn y.2
    exact ⟨⟨β, hβ⟩, Subtype.ext hgβ⟩
  have hGc : Continuous G := (hg.comp continuous_subtype_val).subtype_mk _
  let H := hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGbij)
  have hKδ : ∀ x, K (δ x) ∈ Set.Icc (g 0) (g 1) := fun x => by
    rw [hg0, hg1]
    exact ⟨hwx x, hbx x⟩
  set f : X → ℝ := fun x => (H.symm ⟨K (δ x), hKδ x⟩ : ℝ)
  have hfc : Continuous f :=
    continuous_subtype_val.comp (H.symm.continuous.comp (hδ.subtype_mk _))
  have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => (H.symm ⟨K (δ x), hKδ x⟩).2
  have hgf : ∀ x, g (f x) = K (δ x) := fun x => by
    have h := congrArg Subtype.val (H.apply_symm_apply ⟨K (δ x), hKδ x⟩)
    exact h
  -- the mixture of the points `twoPoint b w (f x)` along `μ`
  let κf : Kernel X X := ⟨fun x => (twoPoint b w (f x) : Measure X), by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [twoPoint]
    have hcl : Measurable fun x => clampUnit (f x) := by
      unfold clampUnit
      exact (by fun_prop : Continuous fun x => max 0 (min (f x) 1)).measurable
    exact ((ENNReal.measurable_ofReal.comp hcl).mul_const _).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hcl)).mul_const _)⟩
  have hκf : IsMarkovKernel κf := ⟨fun x => (twoPoint b w (f x)).prop⟩
  have hU01 : ∀ μ : ProbabilityMeasure X, ∫ x, f x ∂(μ : Measure X) ∈ Set.Icc (0 : ℝ) 1 := by
    intro μ
    have hint : Integrable f (μ : Measure X) :=
      (BoundedContinuousFunction.mkOfCompact ⟨f, hfc⟩).integrable _
    refine ⟨integral_nonneg fun x => (hf01 x).1, ?_⟩
    calc ∫ x, f x ∂(μ : Measure X) ≤ ∫ _x, (1 : ℝ) ∂(μ : Measure X) :=
          integral_mono hint (integrable_const _) fun x => (hf01 x).2
      _ = 1 := by simp
  have hκfμ : ∀ μ : ProbabilityMeasure X, (⟨κf ∘ₘ (μ : Measure X), inferInstance⟩ :
      ProbabilityMeasure X) = twoPoint b w (∫ x, f x ∂(μ : Measure X)) := fun μ =>
    ext_integral fun h => by
      have hint : Integrable f (μ : Measure X) :=
        (BoundedContinuousFunction.mkOfCompact ⟨f, hfc⟩).integrable _
      change ∫ x, h x ∂(κf ∘ₘ (μ : Measure X)) = _
      rw [Measure.integral_bind _ _ (h.integrable _), htwo _ (hU01 μ).1 (hU01 μ).2]
      have hpt : ∀ x, ∫ y, h y ∂κf x = f x * h b + (1 - f x) * h w := fun x =>
        htwo (f x) (hf01 x).1 (hf01 x).2 h
      have e : ∀ i, f i * h b + (1 - f i) * h w = h w + (h b - h w) * f i := fun i => by ring
      simp only [hpt, e]
      rw [integral_add (integrable_const _) (hint.const_mul _), integral_const,
        integral_const_mul]
      simp only [probReal_univ, one_smul]
      ring
  -- `K μ = g (U μ)`
  have hKg : ∀ μ : ProbabilityMeasure X, K μ = g (∫ x, f x ∂(μ : Measure X)) := by
    intro μ
    have hpt : ∀ x, K ⟨κf x, inferInstance⟩ = K ⟨κδ x, inferInstance⟩ := fun x => by
      rw [hκδ]
      exact hgf x
    have h1 := hmix (μ : Measure X) κδ κf fun x => (hpt x).le
    have h2 := hmix (μ : Measure X) κf κδ fun x => (hpt x).ge
    rw [hκδμ, hκfμ] at h1 h2
    exact le_antisymm h2 h1
  refine ⟨f, g, hfc, hKg, hstrict.mono ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact hU01 μ

end Compact

end MathlibExt.Economics.ExpectedUtility
