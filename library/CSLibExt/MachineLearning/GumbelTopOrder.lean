/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.ExponentialWithoutReplacement
public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The order of scores with Gumbel noise

Add independent Gumbel noise to the scores of finitely many answers and sort. What is the law of
the order?

**Setting.** Let $K$ be a finite set of answers with real scores $v_k$, and let $\varepsilon_k$,
$k \in K$, be independent real random variables, each with distribution function
$F(x) = \exp(-e^{-x/\sigma})$, the Gumbel law of scale $\sigma$. Write $w_k = e^{v_k/\sigma}$. The
order is read with strict inequalities: the list $(i_1, \dots, i_k)$ gives the $k$ largest of the
values $v_j + \varepsilon_j$ in decreasing order when $i_1, \dots, i_k$ are distinct,
$v_{i_1} + \varepsilon_{i_1}$ is larger than every other value, $v_{i_2} + \varepsilon_{i_2}$ larger
than every other value except the first, and so on.

* `IsTopOrderOn`, `IsTopOrder`: the list gives the largest values of a finite set, in decreasing
  order.
* `drawProb`: the probability that successive draws without replacement, each in proportion to the
  weights of the answers left, give the list in this order (`orderedDrawProb` of the whole set).
* `measureReal_isTopOrder`: for every list $(i_1, \dots, i_k)$ of distinct answers, the $k$ largest
  values $v_j + \varepsilon_j$ are those of $i_1, \dots, i_k$, in this order, with probability
  $\prod_{m=1}^{k} w_{i_m} / \sum_{j \notin \{i_1, \dots, i_{m-1}\}} w_j$; for a list with a
  repetition this event, which asks for distinct answers, has probability $0$.
* `measureReal_order_eq_plackettLuce`: for $K = \{0, \dots, n - 1\}$, the whole order is a
  permutation $\tau$ with the Plackett–Luce weight of $\tau$ for the rewards $v_k/\sigma$, and these
  probabilities sum to $1$ over the $n!$ permutations.

**Reading.** Adding noise once and taking the $k$ largest values gives a sample of $k$ distinct
answers with the law of $k$ successive draws without replacement, each in proportion to the weights
$e^{v_k/\sigma}$ of the answers left. For $k = 1$ this is the logit choice probability $w_i / \sum_j
w_j$.

## References

* R. D. Luce, *Individual Choice Behavior: A Theoretical Analysis*, Wiley (1959).
* R. L. Plackett, *The Analysis of Permutations*, Journal of the Royal Statistical Society, Series C
  (Applied Statistics) 24 (1975).
* J. I. Yellott, *The Relationship between Luce's Choice Axiom, Thurstone's Theory of Comparative
  Judgment, and the Double Exponential Distribution*, Journal of Mathematical Psychology 15
  (1977).
* W. Kool, H. van Hoof and M. Welling, *Stochastic Beams and Where to Find Them: The Gumbel-Top-k
  Trick for Sampling Sequences Without Replacement*, Proceedings of the 36th International
  Conference on Machine Learning (ICML 2019).
* D. Acemoglu and P. D. Azar, *Endogenous Production Networks*, Econometrica 88 (2020).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Set Cslib.Crypto.Privacy

namespace Cslib.MachineLearning.GumbelTopOrder

variable {K : Type*} [DecidableEq K]

/-- **The largest values of a finite set, in decreasing order.** For real values $y_j$, $j \in K$,
a finite set $S \subseteq K$ and a list $(i_1, \dots, i_k)$ of elements of $K$: $i_1 \in S$ and
$y_j < y_{i_1}$ for every other $j \in S$; $i_2 \in S \setminus \{i_1\}$ and $y_j < y_{i_2}$ for
every other $j \in S \setminus \{i_1\}$; and so on up to $i_k$. It holds for the empty list, and
it fails when an element of the list is outside $S$ or repeats.

Source: introduced here as notation. -/
def IsTopOrderOn (y : K → ℝ) : Finset K → List K → Prop
  | _, [] => True
  | S, i :: l => i ∈ S ∧ (∀ j ∈ S, j ≠ i → y j < y i) ∧ IsTopOrderOn y (S.erase i) l

/-- **The largest values, in decreasing order.** For a finite set $K$, real values $y_j$,
$j \in K$, and a list $(i_1, \dots, i_k)$: $i_1, \dots, i_k$ are distinct, $y_j < y_{i_1}$ for every
$j \ne i_1$, $y_j < y_{i_2}$ for every $j \notin \{i_1, i_2\}$, and so on up to $i_k$. It holds for
the empty list, and it fails when an element of the list repeats.

Source: introduced here as notation. -/
def IsTopOrder [Fintype K] (y : K → ℝ) (l : List K) : Prop := IsTopOrderOn y univ l

/-- **Successive draws without replacement.** For a finite set $K$, real weights $w_j$ and a list
$(i_1, \dots, i_k)$ of distinct elements of $K$, the product
$$\prod_{m=1}^{k} \frac{w_{i_m}}{\sum_{j \notin \{i_1, \dots, i_{m-1}\}} w_j}$$
(with $x/0 = 0$); it is $1$ for the empty list and $0$ when an element of the list repeats.

Source: the probability of the first $k$ places in the model of R. D. Luce, *Individual Choice
Behavior: A Theoretical Analysis*, Wiley (1959), and of R. L. Plackett, *The Analysis of
Permutations*, Journal of the Royal Statistical Society, Series C (Applied Statistics) 24 (1975);
written here as a product. -/
noncomputable def drawProb [Fintype K] (w : K → ℝ) (l : List K) : ℝ := orderedDrawProb w univ l

/-! ### Orders -/

-- The order on a set depends only on the values on that set.
private theorem isTopOrderOn_congr {y y' : K → ℝ} (l : List K) :
    ∀ S : Finset K, (∀ j ∈ S, y j = y' j) → (IsTopOrderOn y S l ↔ IsTopOrderOn y' S l) := by
  induction l with
  | nil => intro S _; exact Iff.rfl
  | cons i l ih =>
    intro S h
    simp only [IsTopOrderOn]
    rw [ih (S.erase i) fun j hj => h j (mem_of_mem_erase hj)]
    constructor
    · rintro ⟨hi, hlt, hrest⟩
      exact ⟨hi, fun j hj hji => by rw [← h j hj, ← h i hi]; exact hlt j hj hji, hrest⟩
    · rintro ⟨hi, hlt, hrest⟩
      exact ⟨hi, fun j hj hji => by rw [h j hj, h i hi]; exact hlt j hj hji, hrest⟩

-- The event of an order is measurable.
private theorem measurableSet_isTopOrderOn {α : Type*} [MeasurableSpace α] {g : α → K → ℝ}
    (hg : ∀ k, Measurable fun a => g a k) (l : List K) :
    ∀ S : Finset K, MeasurableSet {a | IsTopOrderOn (g a) S l} := by
  induction l with
  | nil => intro S; simp only [IsTopOrderOn, ofPred_true]; exact MeasurableSet.univ
  | cons i l ih =>
    intro S
    simp only [IsTopOrderOn, ofPred_and]
    refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (ih _))
    have : {a | ∀ j ∈ S, j ≠ i → g a j < g a i} = ⋂ j ∈ S, {a | j ≠ i → g a j < g a i} := by
      ext a; simp
    rw [this]
    refine Finset.measurableSet_biInter S fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, forall_const]
      exact measurableSet_lt (hg j) (hg i)

/-! ### One coordinate against the others -/

variable {Ω : Type*}

-- The values on a finite set, as a function on the subtype.
private def restr (ε : K → Ω → ℝ) (T : Finset K) (ω : Ω) : T → ℝ := fun j => ε j ω

-- Extend a function on a finite set by `0`.
private noncomputable def extend (T : Finset K) (z : T → ℝ) : K → ℝ :=
  fun j => if h : j ∈ T then z ⟨j, h⟩ else 0

-- The extension of the values on a finite set agrees with them there.
private theorem extend_restr (ε : K → Ω → ℝ) (T : Finset K) (ω : Ω) {j : K} (hj : j ∈ T) :
    extend T (restr ε T ω) j = ε j ω := by
  simp [extend, restr, hj]

-- Each value of the extension is measurable.
private theorem measurable_extend (T : Finset K) (j : K) :
    Measurable fun z : T → ℝ => extend T z j := by
  unfold extend
  by_cases h : j ∈ T
  · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]; exact measurable_const

variable [MeasurableSpace Ω] {P : Measure Ω} {σ : ℝ}

-- One coordinate against the coordinates of a finite set that does not contain it.
omit [DecidableEq K] in
private theorem measure_split (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) {i : K} {T : Finset K} (hi : i ∉ T) {E : Set (ℝ × (T → ℝ))}
    (hE : MeasurableSet E) :
    P {ω | (ε i ω, restr ε T ω) ∈ E} = ∫⁻ x, P {ω | (x, restr ε T ω) ∈ E} ∂(P.map (ε i)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hdis : Disjoint ({i} : Finset K) T := disjoint_singleton_left.2 hi
  have h0 := hind.indepFun_finset {i} T hdis hmeas
  have hφ : Measurable fun z : ({i} : Finset K) → ℝ => z ⟨i, mem_singleton_self i⟩ :=
    measurable_pi_apply _
  have h1 := h0.comp hφ measurable_id
  have hX : Measurable (ε i) := hmeas i
  have hZ : Measurable (restr ε T) := measurable_pi_iff.2 fun j => hmeas j
  have h2 : IndepFun (ε i) (restr ε T) P := h1
  have hmap : P.map (fun ω => (ε i ω, restr ε T ω)) = (P.map (ε i)).prod (P.map (restr ε T)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).1 h2
  have hpair : Measurable fun ω => (ε i ω, restr ε T ω) := hX.prodMk hZ
  calc P {ω | (ε i ω, restr ε T ω) ∈ E}
      = P.map (fun ω => (ε i ω, restr ε T ω)) E := by rw [Measure.map_apply hpair hE]; rfl
    _ = ∫⁻ x, P.map (restr ε T) (Prod.mk x ⁻¹' E) ∂(P.map (ε i)) := by
        rw [hmap, Measure.prod_apply hE]
    _ = ∫⁻ x, P {ω | (x, restr ε T ω) ∈ E} ∂(P.map (ε i)) := by
        refine lintegral_congr fun x => ?_
        rw [Measure.map_apply hZ (measurable_prodMk_left hE)]
        rfl

/-! ### The Gumbel law -/

-- The Gumbel distribution function is continuous.
private theorem continuous_gumbelCDF : Continuous (gumbelCDF 0 σ) := by
  unfold gumbelCDF
  fun_prop

-- The Gumbel distribution function at a shifted point.
private theorem gumbelCDF_sub (y c : ℝ) :
    gumbelCDF 0 σ (y - c) = exp (-(exp (c / σ) * exp (-y / σ))) := by
  unfold gumbelCDF
  rw [← Real.exp_add]
  congr 3
  ring

-- A real power of the Gumbel distribution function.
private theorem gumbelCDF_rpow (x a : ℝ) :
    gumbelCDF 0 σ x ^ a = exp (-(a * exp (-x / σ))) := by
  unfold gumbelCDF
  rw [← Real.exp_mul]
  congr 1
  ring_nf

/-- **A measure on the real line with the Gumbel distribution function of location $0$ and scale
$\sigma$ has $\sigma > 0$.** For a measure $\mu$ on $\mathbb{R}$ and a real $\sigma$, if the
distribution function of $\mu$ is $\exp(-e^{-x/\sigma})$ at every $x$, then $\sigma > 0$.

Source: derived here. -/
theorem scale_pos (μ : Measure ℝ) (h : ∀ x, cdf μ x = gumbelCDF 0 σ x) : 0 < σ := by
  by_contra hσ
  push Not at hσ
  have hlt : exp (-1) < (1 : ℝ) := by
    calc exp (-1) < exp 0 := exp_lt_exp.2 (by norm_num)
      _ = 1 := exp_zero
  obtain ⟨x, hx⟩ := (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hlt)).and
    (Filter.eventually_ge_atTop 0)).exists
  have hle : gumbelCDF 0 σ x ≤ exp (-1) := by
    have h1 : 0 ≤ -(x - 0) / σ := by
      rw [neg_div]
      exact neg_nonneg.2 (div_nonpos_iff.2 (Or.inl ⟨by linarith [hx.2], hσ⟩))
    unfold gumbelCDF
    rw [exp_le_exp]
    linarith [Real.one_le_exp h1]
  linarith [hx.1, h x]

-- The law of a shock against a power of its distribution function, below a threshold.
private theorem lintegral_indicator_cdf_rpow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) (hm : StrictMono (cdf μ)) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    ∫⁻ x, (Iio c).indicator (fun x => ENNReal.ofReal (cdf μ x ^ a)) x ∂μ =
      ENNReal.ofReal (cdf μ c ^ (a + 1) / (a + 1)) := by
  set b := cdf μ c with hb
  have hb0 : 0 ≤ b := cdf_nonneg μ c
  have hb1 : b ≤ 1 := cdf_le_one μ c
  have hg : Measurable fun t : ℝ => (Iio b).indicator (fun t => ENNReal.ofReal (t ^ a)) t :=
    (Measurable.ennreal_ofReal (measurable_id.pow_const a)).indicator measurableSet_Iio
  have hpt : ∀ x, (Iio c).indicator (fun x => ENNReal.ofReal (cdf μ x ^ a)) x =
      (Iio b).indicator (fun t => ENNReal.ofReal (t ^ a)) (cdf μ x) := by
    intro x
    by_cases hx : x < c
    · have : cdf μ x < b := hm hx
      simp [indicator_of_mem, hx, this]
    · have : ¬ cdf μ x < b := fun h => hx (hm.lt_iff_lt.1 h)
      simp [hx, this]
  rw [lintegral_congr hpt, ← lintegral_map hg hc.measurable,
    MathlibExt.Probability.map_cdf_eq_uniform μ hc, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio b ∩ Icc (0 : ℝ) 1 = Ico 0 b := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]; constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb0, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
  · exact ((Real.continuous_rpow_const ha).integrableOn_Icc).mono_set Ico_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ico fun t ht => Real.rpow_nonneg ht.1 a

/-! ### The induction with a threshold -/

-- Every score of a finite set is below a threshold.
omit [DecidableEq K] in
private theorem measure_all_lt (v : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x)
    (S : Finset K) (y : ℝ) :
    P {ω | ∀ j ∈ S, v j + ε j ω < y} =
      ENNReal.ofReal (exp (-((∑ j ∈ S, exp (v j / σ)) * exp (-y / σ)))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hset : {ω | ∀ j ∈ S, v j + ε j ω < y} = ⋂ j ∈ S, ε j ⁻¹' Iio (y - v j) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro h j hj; linarith [h j hj]
    · intro h j hj; linarith [h j hj]
  rw [hset, hind.measure_inter_preimage_eq_mul S (fun j _ => measurableSet_Iio)]
  have hone : ∀ j, P (ε j ⁻¹' Iio (y - v j)) =
      ENNReal.ofReal (exp (-(exp (v j / σ) * exp (-y / σ)))) := by
    intro j
    rw [← Measure.map_apply (hmeas j) measurableSet_Iio]
    have hsing : P.map (ε j) {y - v j} = 0 :=
      MathlibExt.Probability.CdfContinuityPoints.cdf_continuousAt_singleton_null _ _ (by
        rw [show (cdf (P.map (ε j)) : ℝ → ℝ) = gumbelCDF 0 σ from funext (hcdf j)]
        exact continuous_gumbelCDF.continuousAt)
    rw [measure_congr (Iio_ae_eq_Iic' hsing), ← ofReal_cdf, hcdf, gumbelCDF_sub]
  rw [prod_congr rfl fun j _ => hone j,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [sum_mul, ← sum_neg_distrib]

-- The induction: an order on a finite set and every score of the set below a threshold.
private theorem measure_isTopOrderOn_lt (v : K → ℝ) (ε : K → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (l : List K) :
    ∀ (S : Finset K) (y : ℝ),
      P {ω | IsTopOrderOn (fun k => v k + ε k ω) S l ∧ ∀ j ∈ S, v j + ε j ω < y} =
        ENNReal.ofReal (orderedDrawProb (fun k => exp (v k / σ)) S l *
          exp (-((∑ j ∈ S, exp (v j / σ)) * exp (-y / σ)))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  induction l with
  | nil =>
    intro S y
    simp only [IsTopOrderOn, true_and, orderedDrawProb_nil, one_mul]
    exact measure_all_lt v ε hmeas hind hcdf S y
  | cons i l ih =>
    intro S y
    by_cases hi : i ∈ S
    swap
    · simp [IsTopOrderOn, hi, orderedDrawProb_cons]
    set w : K → ℝ := fun k => exp (v k / σ) with hw
    set S' := S.erase i with hS'
    have hσ : 0 < σ := scale_pos (P.map (ε i)) (hcdf i)
    have hiS' : i ∉ S' := notMem_erase i S
    have hwpos : ∀ k, 0 < w k := fun k => exp_pos _
    set W' := ∑ j ∈ S', w j with hW'
    have hW'0 : 0 ≤ W' := sum_nonneg fun j _ => (hwpos j).le
    set a := W' / w i with ha
    have ha0 : 0 ≤ a := div_nonneg hW'0 (hwpos i).le
    set c := orderedDrawProb w S' l with hc
    have hc0 : 0 ≤ c := orderedDrawProb_nonneg (fun k => (hwpos k).le) S' l
    set E : Set (ℝ × (S' → ℝ)) := {p | v i + p.1 < y ∧
      IsTopOrderOn (fun k => v k + extend S' p.2 k) S' l ∧
        ∀ j ∈ S', v j + extend S' p.2 j < v i + p.1} with hEdef
    have hE : MeasurableSet E := by
      have hg : ∀ k, Measurable fun p : ℝ × (S' → ℝ) => v k + extend S' p.2 k :=
        fun k => measurable_const.add ((measurable_extend S' k).comp measurable_snd)
      rw [hEdef]
      simp only [Set.ofPred_and]
      refine (measurableSet_lt (measurable_const.add measurable_fst) measurable_const).inter
        ((measurableSet_isTopOrderOn hg l S').inter ?_)
      have : {p : ℝ × (S' → ℝ) | ∀ j ∈ S', v j + extend S' p.2 j < v i + p.1} =
          ⋂ j ∈ S', {p | v j + extend S' p.2 j < v i + p.1} := by
        ext p; simp
      rw [this]
      exact Finset.measurableSet_biInter S' fun j _ =>
        measurableSet_lt (hg j) (measurable_const.add measurable_fst)
    have hcongr : ∀ ω, (IsTopOrderOn (fun k => v k + extend S' (restr ε S' ω) k) S' l ↔
        IsTopOrderOn (fun k => v k + ε k ω) S' l) := fun ω =>
      isTopOrderOn_congr l S' fun j hj => by rw [extend_restr ε S' ω hj]
    have hev : {ω | IsTopOrderOn (fun k => v k + ε k ω) S (i :: l) ∧ ∀ j ∈ S, v j + ε j ω < y} =
        {ω | (ε i ω, restr ε S' ω) ∈ E} := by
      ext ω
      simp only [Set.mem_ofPred_eq, IsTopOrderOn, hEdef, hcongr ω]
      constructor
      · rintro ⟨⟨-, hlt, hrest⟩, hy⟩
        refine ⟨hy i hi, hrest, fun j hj => ?_⟩
        rw [extend_restr ε S' ω hj]
        exact hlt j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
      · rintro ⟨hy, hrest, hlt⟩
        refine ⟨⟨hi, fun j hj hji => ?_, hrest⟩, fun j hj => ?_⟩
        · have := hlt j (mem_erase.2 ⟨hji, hj⟩)
          rwa [extend_restr ε S' ω (mem_erase.2 ⟨hji, hj⟩)] at this
        · by_cases hji : j = i
          · rw [hji]; exact hy
          · have := hlt j (mem_erase.2 ⟨hji, hj⟩)
            rw [extend_restr ε S' ω (mem_erase.2 ⟨hji, hj⟩)] at this
            linarith
    have hsec : ∀ x, P {ω | (x, restr ε S' ω) ∈ E} = ENNReal.ofReal c *
        (Iio (y - v i)).indicator (fun x => ENNReal.ofReal (gumbelCDF 0 σ x ^ a)) x := by
      intro x
      by_cases hx : v i + x < y
      · have hx' : x ∈ Iio (y - v i) := by rw [Set.mem_Iio]; linarith
        rw [indicator_of_mem hx']
        have hset : {ω | (x, restr ε S' ω) ∈ E} =
            {ω | IsTopOrderOn (fun k => v k + ε k ω) S' l ∧ ∀ j ∈ S', v j + ε j ω < v i + x} := by
          ext ω
          simp only [Set.mem_ofPred_eq, hEdef, hcongr ω, hx, true_and]
          refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
          rw [extend_restr ε S' ω hj]
        rw [hset, ih S' (v i + x), ENNReal.ofReal_mul hc0, gumbelCDF_rpow]
        congr 3
        rw [ha, hw]
        have : exp (-(v i + x) / σ) = exp (-x / σ) / exp (v i / σ) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [this]
        field_simp
        rfl
      · have hx' : x ∉ Iio (y - v i) := by rw [Set.mem_Iio]; intro h; exact hx (by linarith)
        rw [indicator_of_notMem hx', mul_zero]
        have : {ω | (x, restr ε S' ω) ∈ E} = ∅ := by
          ext ω; simp [hEdef, hx]
        rw [this, measure_empty]
    rw [hev, measure_split ε hmeas hind hiS' hE, lintegral_congr hsec,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hF : (cdf (P.map (ε i)) : ℝ → ℝ) = gumbelCDF 0 σ := funext (hcdf i)
    have hU := lintegral_indicator_cdf_rpow (P.map (ε i)) (hF ▸ continuous_gumbelCDF)
      (hF ▸ strictMono_gumbelCDF 0 hσ) ha0 (y - v i)
    simp only [hcdf i] at hU
    rw [hU, ← ENNReal.ofReal_mul hc0]
    congr 1
    have hWS : ∑ j ∈ S, w j = w i + W' := (add_sum_erase S w hi).symm
    simp only [orderedDrawProb_cons, hi, ↓reduceIte]
    rw [hWS, gumbelCDF_rpow]
    have hwi : w i ≠ 0 := (hwpos i).ne'
    have h1 : exp (-(y - v i) / σ) = w i * exp (-y / σ) := by
      rw [hw, ← Real.exp_add]; congr 1; ring
    rw [h1, ha]
    rw [show orderedDrawProb w (S.erase i) l = c from rfl]
    have hA : (W' / w i + 1) * (w i * exp (-y / σ)) = (w i + W') * exp (-y / σ) := by
      field_simp
      ring
    have hB : W' / w i + 1 = (w i + W') / w i := by
      field_simp
      ring
    rw [hA, hB]
    have : w i + W' ≠ 0 := by linarith [hwpos i]
    field_simp

/-! ### Whole orders -/

-- Removing the first item of an injective family from its image.
private theorem image_erase_zero {m : ℕ} (f : Fin (m + 1) → K) (hf : Function.Injective f) :
    (Finset.univ.image f).erase (f 0) = Finset.univ.image fun i : Fin m => f i.succ := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, a, rfl⟩
    have ha : a ≠ 0 := fun e => hne (by rw [e])
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 ha
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨fun e => Fin.succ_ne_zero b (hf e), b.succ, rfl⟩

-- The order of all values of an injective family.
private theorem isTopOrderOn_ofFn {y : K → ℝ} : ∀ (m : ℕ) (f : Fin m → K),
    Function.Injective f →
    (IsTopOrderOn y (Finset.univ.image f) (List.ofFn f) ↔ ∀ k j : Fin m, k < j → y (f j) < y (f k))
  | 0, f, _ => by simp [IsTopOrderOn]
  | m + 1, f, hf => by
    have hrest := isTopOrderOn_ofFn (y := y) m (fun i => f i.succ)
      (hf.comp (Fin.succ_injective _))
    rw [List.ofFn_succ]
    simp only [IsTopOrderOn, image_erase_zero f hf, hrest]
    constructor
    · rintro ⟨-, h0, hs⟩ k j hkj
      have hj : j ≠ 0 := Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le k) hkj)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
      cases k using Fin.cases with
      | zero =>
        exact h0 (f j'.succ) (mem_image_of_mem f (mem_univ _))
          (fun e => Fin.succ_ne_zero j' (hf e))
      | succ k' => exact hs k' j' (Fin.succ_lt_succ_iff.1 hkj)
    · intro h
      refine ⟨mem_image_of_mem f (mem_univ 0), fun j hj hj0 => ?_,
        fun k j hkj => h k.succ j.succ (Fin.succ_lt_succ_iff.2 hkj)⟩
      obtain ⟨j', -, rfl⟩ := mem_image.1 hj
      have : j' ≠ 0 := fun e => hj0 (by rw [e])
      exact h 0 j' (Fin.pos_iff_ne_zero.2 this)

-- The probability of draws along all values of an injective family.
private theorem orderedDrawProb_ofFn (w : K → ℝ) : ∀ (m : ℕ) (f : Fin m → K),
    Function.Injective f →
    orderedDrawProb w (Finset.univ.image f) (List.ofFn f) = ∏ k, w (f k) / ∑ j ∈ Ici k, w (f j)
  | 0, f, _ => by simp [orderedDrawProb_nil]
  | m + 1, f, hf => by
    have hrest := orderedDrawProb_ofFn w m (fun i => f i.succ) (hf.comp (Fin.succ_injective _))
    rw [List.ofFn_succ]
    simp only [orderedDrawProb_cons, mem_image_of_mem f (mem_univ 0), ↓reduceIte,
      image_erase_zero f hf, hrest]
    rw [Fin.prod_univ_succ]
    congr 1
    · have hI : (Finset.Ici (0 : Fin (m + 1))) = Finset.univ := by
        ext j; simp
      rw [sum_image (fun a _ b _ h => hf h), hI]
    · refine prod_congr rfl fun k _ => ?_
      rw [← Fin.map_succEmb_Ici, sum_map]
      rfl

/-! ### Theorems -/

/-- **The $k$ largest of scores with independent Gumbel noise are $k$ successive draws without
replacement in proportion to $e^{v/\sigma}$.** Let $K$ be a finite set, $v_k \in \mathbb{R}$ for
$k \in K$, $\sigma \in \mathbb{R}$ and $(\varepsilon_k)_{k \in K}$ independent real random
variables on a measure space, each with distribution function $F(x) = \exp(-e^{-x/\sigma})$.
Write $w_k = e^{v_k/\sigma}$. For every list $(i_1, \dots, i_k)$ of elements of $K$, the
probability that $i_1, \dots, i_k$ are distinct, $v_j + \varepsilon_j < v_{i_1} + \varepsilon_{i_1}$
for every $j \ne i_1$, $v_j + \varepsilon_j < v_{i_2} + \varepsilon_{i_2}$ for every
$j \notin \{i_1, i_2\}$, and so on up to $i_k$, is
$$\prod_{m=1}^{k} \frac{w_{i_m}}{\sum_{j \notin \{i_1, \dots, i_{m-1}\}} w_j}$$
when the elements of the list are distinct, and $0$ when one of them repeats.

Source: in substance, the law of the order of scores with independent Gumbel noise is in J. I.
Yellott, *The Relationship between Luce's Choice Axiom, Thurstone's Theory of Comparative Judgment,
and the Double Exponential Distribution*, Journal of Mathematical Psychology 15 (1977), and its use
for sampling without replacement in W. Kool, H. van Hoof and M. Welling, *Stochastic Beams and Where
to Find Them: The Gumbel-Top-k Trick for Sampling Sequences Without Replacement*, ICML 2019; for
$k = 1$ it is the logit choice probability of D. Acemoglu and P. D. Azar, *Endogenous Production
Networks*, Econometrica 88 (2020) (Appendix A, the proof of Lemma 4). Derived here: this form for
lists with repetitions and for every finite set, with its proof. -/
theorem measureReal_isTopOrder [Fintype K] (v : K → ℝ) (ε : K → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (l : List K) :
    P.real {ω | IsTopOrder (fun k => v k + ε k ω) l} = drawProb (fun k => exp (v k / σ)) l := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set c := drawProb (fun k => exp (v k / σ)) l with hc
  have hc0 : 0 ≤ c := orderedDrawProb_nonneg (fun k => (exp_pos _).le) univ l
  set W := ∑ j ∈ (univ : Finset K), exp (v j / σ) with hW
  set A : ℕ → Set Ω := fun n => {ω | IsTopOrderOn (fun k => v k + ε k ω) univ l ∧
    ∀ j ∈ (univ : Finset K), v j + ε j ω < n} with hAdef
  have hmono : Monotone A := by
    intro m n hmn ω hω
    exact ⟨hω.1, fun j hj => (hω.2 j hj).trans_le (by exact_mod_cast hmn)⟩
  have hU : ⋃ n, A n = {ω | IsTopOrder (fun k => v k + ε k ω) l} := by
    ext ω
    simp only [hAdef, Set.mem_iUnion, Set.mem_ofPred_eq, IsTopOrder]
    constructor
    · rintro ⟨n, h, -⟩
      exact h
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ j, |v j + ε j ω|)
      refine ⟨n, h, fun j _ => ?_⟩
      calc v j + ε j ω ≤ |v j + ε j ω| := le_abs_self _
        _ ≤ ∑ j, |v j + ε j ω| :=
          single_le_sum (f := fun j => |v j + ε j ω|) (fun j _ => abs_nonneg _) (mem_univ j)
        _ < n := hn
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at hlim
  have hA : ∀ n : ℕ, P (A n) = ENNReal.ofReal (c * exp (-(W * exp (-(n : ℝ) / σ)))) :=
    fun n => measure_isTopOrderOn_lt v ε hmeas hind hcdf l univ n
  have hR : Filter.Tendsto (fun n : ℕ => c * exp (-(W * exp (-(n : ℝ) / σ))))
      Filter.atTop (nhds c) := by
    rcases isEmpty_or_nonempty K with hK | ⟨⟨k⟩⟩
    · have hW0 : W = 0 := by rw [hW, univ_eq_empty, sum_empty]
      simp only [hW0, zero_mul, neg_zero, exp_zero, mul_one]
      exact tendsto_const_nhds
    · have hσ : 0 < σ := scale_pos (P.map (ε k)) (hcdf k)
      have h1 : Filter.Tendsto (fun n : ℕ => exp (-(n : ℝ) / σ)) Filter.atTop (nhds 0) := by
        have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hσ
        refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun n => ?_
        simp only [Function.comp_apply, neg_div]
      have h2 := tendsto_const_nhds (x := c) |>.mul
        ((continuous_exp.tendsto _).comp ((h1.const_mul W).neg))
      simpa using h2
  have hlim' := (ENNReal.tendsto_ofReal hR)
  have hPA : (⇑P ∘ A) = fun n : ℕ => ENNReal.ofReal (c * exp (-(W * exp (-(n : ℝ) / σ)))) :=
    funext hA
  rw [hPA] at hlim
  have heq : P {ω | IsTopOrder (fun k => v k + ε k ω) l} = ENNReal.ofReal c :=
    tendsto_nhds_unique hlim hlim'
  rw [measureReal_def, heq, ENNReal.toReal_ofReal hc0]

-- The law of the whole order, for one permutation.
private theorem measureReal_order_perm {n : ℕ} (v : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (τ : Equiv.Perm (Fin n)) :
    P.real {ω | ∀ k j : Fin n, k < j → v (τ j) + ε (τ j) ω < v (τ k) + ε (τ k) ω} =
      plackettLuce (fun z : Unit × Fin n => v z.2 / σ) () id τ := by
  have himg : Finset.univ.image τ = Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨τ.symm x, by simp⟩
  have hset : {ω | ∀ k j : Fin n, k < j → v (τ j) + ε (τ j) ω < v (τ k) + ε (τ k) ω} =
      {ω | IsTopOrder (fun k => v k + ε k ω) (List.ofFn τ)} := by
    ext ω
    change _ ↔ IsTopOrderOn _ Finset.univ _
    rw [← himg, isTopOrderOn_ofFn n τ τ.injective]
    exact Iff.rfl
  rw [hset, measureReal_isTopOrder v ε hmeas hind hcdf, drawProb, ← himg,
    orderedDrawProb_ofFn _ n τ τ.injective]
  rfl

/-- **The order of scores with independent Gumbel noise has the Plackett–Luce law, and the
probabilities of the $n!$ strict orders sum to $1$.** Let $n \in \mathbb{N}$, $v_k \in \mathbb{R}$
for $k \in \{0, \dots, n - 1\}$, $\sigma \in \mathbb{R}$ and $\varepsilon_0, \dots,
\varepsilon_{n-1}$ independent real random variables on a measure space, each with distribution
function $F(x) = \exp(-e^{-x/\sigma})$. Then:

1. for every permutation $\tau$ of $\{0, \dots, n - 1\}$, the probability that
   $v_{\tau(j)} + \varepsilon_{\tau(j)} < v_{\tau(k)} + \varepsilon_{\tau(k)}$ for all $k < j$ is
   the Plackett–Luce weight
   $$\prod_{k=0}^{n-1} \frac{e^{v_{\tau(k)}/\sigma}}{\sum_{j=k}^{n-1} e^{v_{\tau(j)}/\sigma}};$$
2. these probabilities sum to $1$ over the $n!$ permutations.

Source: in substance, the law of the order of scores with independent Gumbel noise is in J. I.
Yellott, *The Relationship between Luce's Choice Axiom, Thurstone's Theory of Comparative Judgment,
and the Double Exponential Distribution*, Journal of Mathematical Psychology 15 (1977); the
Plackett–Luce model is that of R. D. Luce, *Individual Choice Behavior: A Theoretical Analysis*,
Wiley (1959), and of R. L. Plackett, *The Analysis of Permutations*, Journal of the Royal
Statistical Society, Series C (Applied Statistics) 24 (1975). Derived here: the proof. -/
theorem measureReal_order_eq_plackettLuce {n : ℕ} (v : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    (∀ τ : Equiv.Perm (Fin n),
      P.real {ω | ∀ k j : Fin n, k < j → v (τ j) + ε (τ j) ω < v (τ k) + ε (τ k) ω} =
        plackettLuce (fun z : Unit × Fin n => v z.2 / σ) () id τ) ∧
    ∑ τ : Equiv.Perm (Fin n),
      P.real {ω | ∀ k j : Fin n, k < j → v (τ j) + ε (τ j) ω < v (τ k) + ε (τ k) ω} = 1 := by
  have h := measureReal_order_perm v ε hmeas hind hcdf
  refine ⟨h, ?_⟩
  simp only [h]
  exact sum_plackettLuce _ () id

end Cslib.MachineLearning.GumbelTopOrder
