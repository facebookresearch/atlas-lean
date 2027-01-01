/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.CollapsedHaplotypeMLE
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.Probability.FiniteProbability

/-!
# Collapsing amplifies rare haplotype frequencies, and the EM with an internal list

Pools of $k$ individuals hold $K = 2k$ independent haplotypes drawn from a law $f$ on
$\{0,1\}^L$, and $g$ is the law of the collapsed pool vector (`collapsedLaw`). For every
non-ancestral haplotype $y$, $g(y) \ge 2k\,f(y)\,f(0)^{2k-1}$, so for $k \ge 1$, $g(y) > f(y)$
when $f(y) > 0$ and $f(0) > (1/(2k))^{1/(2k-1)}$, while $g(0) = f(0)^{2k}$, which is less than
$f(0)$ when $k \ge 1$ and $0 < f(0) < 1$. A haplotype appears among $n$
independent collapsed pool vectors with probability $1 - (1 - g(y))^n$. The EM algorithm restricted
to a list of haplotypes updates the frequencies by the conditional expected counts given the pool
totals; the list starts from the distinct collapsed vectors and the single-variant haplotypes and
is trimmed at a threshold.

## Main results

* `Domains.Biology.StatisticalGenetics.CollapsingAmplification.collapsing_amplifies`: the
  amplification bounds, the capture probability, the complete-data maximum likelihood and the
  E-step of the EM with a list.
* `emUpdate`, `internalList`, `trimList`, `emListStep`: the EM update restricted to a list, the
  internal list, its trimming, and one iteration with trimming.

## References

* [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for estimating
  haplotype distributions of rare variants from pooled genotype data* (Methods, Eqs. 2-4 and
  Lemma 1)][kuk2013internallist] (not read; unverified)
-/

public section

namespace Domains.Biology.StatisticalGenetics.CollapsingAmplification

open WantedExt.Biology.CollapsedHaplotypeMLEWanted Finset

variable {L : ℕ}

/-! ### The collapsed law of a pool -/

/-- The collapsed law at `y` is the total weight of the pools that collapse to `y`. -/
private theorem collapsedLaw_apply (k : ℕ) (f : PMF (Haplotype L)) (y : Haplotype L) :
    collapsedLaw k f y =
      ∑ ys ∈ univ.filter (fun ys : Fin (2 * k) → Haplotype L => collapsed k ys = y),
        ∏ j, f (ys j) := by
  classical
  simp only [collapsedLaw, independentDraws, PMF.map_apply, PMF.ofFintype_apply,
    tsum_fintype]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ys _ => by
    by_cases h : collapsed k ys = y
    · simp [h]
    · simp [h, Ne.symm h]

/-- A collapsed pool is `false` at a locus exactly when all its haplotypes are. -/
private theorem collapsed_eq_false_iff (k : ℕ) (ys : Fin (2 * k) → Haplotype L) (l : Fin L) :
    collapsed k ys l = false ↔ ∀ j, ys j l = false := by
  unfold collapsed
  rw [decide_eq_false_iff_not, not_le, Nat.lt_one_iff]
  unfold poolTotals
  rw [Finset.sum_eq_zero_iff]
  simp

/-- A pool collapses to the ancestral haplotype exactly when all its haplotypes are ancestral. -/
private theorem collapsed_eq_ancestral_iff (k : ℕ) (ys : Fin (2 * k) → Haplotype L) :
    collapsed k ys = (fun _ => false) ↔ ∀ j, ys j = fun _ => false := by
  constructor
  · intro h j
    funext l
    exact (collapsed_eq_false_iff k ys l).mp (congrFun h l) j
  · intro h
    funext l
    exact (collapsed_eq_false_iff k ys l).mpr fun j => congrFun (h j) l

/-- The pool with `y` at position `j₀` and the ancestral haplotype elsewhere collapses to `y`. -/
private theorem collapsed_update (k : ℕ) (j₀ : Fin (2 * k)) (y : Haplotype L) :
    collapsed k (Function.update (fun _ => fun _ => false) j₀ y) = y := by
  funext l
  have hsum : poolTotals k (Function.update (fun _ => fun _ => false) j₀ y) l =
      if y l = true then 1 else 0 := by
    simp only [poolTotals]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Function.update_of_ne hj])
      (fun h => absurd (Finset.mem_univ j₀) h)]
    simp
  simp only [collapsed, hsum]
  cases y l <;> simp

/-- **Lower bound.** One way to collapse to `y ≠ 0` is a single copy of `y` among `2k - 1`
ancestral haplotypes. -/
private theorem lower_bound (k : ℕ) (f : PMF (Haplotype L)) {y : Haplotype L}
    (hy : y ≠ fun _ => false) :
    2 * k * f y * f (fun _ => false) ^ (2 * k - 1) ≤ collapsedLaw k f y := by
  classical
  rw [collapsedLaw_apply]
  set e : Fin (2 * k) → (Fin (2 * k) → Haplotype L) :=
    fun j₀ => Function.update (fun _ => fun _ => false) j₀ y with he
  have he_inj : Function.Injective e := by
    intro a b hab
    by_contra hne
    have := congrFun hab a
    simp only [he, Function.update_self, Function.update_of_ne hne] at this
    exact hy this
  have hsub : univ.image e ⊆
      univ.filter (fun ys : Fin (2 * k) → Haplotype L => collapsed k ys = y) := by
    intro ys hys
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hys
    simp [he, collapsed_update]
  have hterm : ∀ j₀, ∏ j, f (e j₀ j) = f y * f (fun _ => false) ^ (2 * k - 1) := by
    intro j₀
    have := Finset.prod_update_of_mem (Finset.mem_univ j₀) (fun _ => f fun _ => false) (f y)
    simp only [he]
    rw [show (fun j => f (Function.update (fun _ => fun _ => false) j₀ y j)) =
        Function.update (fun _ => f fun _ => false) j₀ (f y) by
      funext j
      by_cases hj : j = j₀
      · subst hj
        simp
      · simp [Function.update_of_ne hj]]
    rw [this, Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_singleton]
  calc 2 * k * f y * f (fun _ => false) ^ (2 * k - 1)
      = ∑ j₀, ∏ j, f (e j₀ j) := by
        rw [Finset.sum_congr rfl fun j₀ _ => hterm j₀, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        push_cast
        ring
    _ = ∑ ys ∈ univ.image e, ∏ j, f (ys j) := by
        rw [Finset.sum_image fun a _ b _ h => he_inj h]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- **Ancestral mass.** A pool collapses to `0` only when all `2k` haplotypes are `0`. -/
private theorem ancestral_eq (k : ℕ) (f : PMF (Haplotype L)) :
    collapsedLaw k f (fun _ => false) = f (fun _ => false) ^ (2 * k) := by
  classical
  rw [collapsedLaw_apply]
  have hfilter : univ.filter (fun ys : Fin (2 * k) → Haplotype L =>
      collapsed k ys = fun _ => false) = {fun _ => fun _ => false} := by
    ext ys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      collapsed_eq_ancestral_iff]
    exact ⟨fun h => funext h, fun h j => by rw [h]⟩
  rw [hfilter, Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A real number `x` above `a ^ (1 / m)` has `x ^ m > a`, for `a ≥ 0` and an integer `m ≥ 1`. -/
private theorem lt_pow_of_rpow_lt {a x : ℝ} {m : ℕ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (h : a ^ (1 / (m : ℝ)) < x) : a < x ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ a ^ (1 / (m : ℝ)) := Real.rpow_nonneg ha _
  have := pow_lt_pow_left₀ h h0 (by omega : m ≠ 0)
  rwa [← Real.rpow_natCast (a ^ (1 / (m : ℝ))), ← Real.rpow_mul ha, one_div_mul_cancel hm'.ne',
    Real.rpow_one] at this

/-! ### Capture probability -/

/-- The probability of a set of draw vectors is the sum of their weights. -/
private theorem draws_measure (q : PMF (Haplotype L)) (n : ℕ)
    (P : (Fin n → Haplotype L) → Prop) [DecidablePred P] :
    ((independentDraws q n).toOuterMeasure {zs | P zs}).toReal =
      ∑ zs ∈ univ.filter P, ∏ i, (q (zs i)).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
    simp only [Set.indicator]
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun zs _ => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, independentDraws, PMF.ofFintype_apply]
  split_ifs
  · exact ENNReal.toReal_prod _ _
  · rfl

/-- **Capture probability.** The probability that `y` occurs among `n` independent draws from
`q` is `1 - (1 - q y) ^ n`. -/
private theorem capture_eq (q : PMF (Haplotype L)) (n : ℕ) (y : Haplotype L) :
    ((independentDraws q n).toOuterMeasure {zs | ∃ i, zs i = y}).toReal =
      1 - (1 - (q y).toReal) ^ n := by
  classical
  rw [draws_measure]
  have htotal : ∑ zs : Fin n → Haplotype L, ∏ i, (q (zs i)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) x => (q x).toReal),
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, Finset.prod_const_one]
  have hnone : ∑ zs ∈ univ.filter (fun zs : Fin n → Haplotype L => ¬ ∃ i, zs i = y),
      ∏ i, (q (zs i)).toReal = (1 - (q y).toReal) ^ n := by
    have hset : univ.filter (fun zs : Fin n → Haplotype L => ¬ ∃ i, zs i = y) =
        Fintype.piFinset fun _ => univ.erase y := by
      ext zs
      simp
    rw [hset, ← Finset.prod_univ_sum (fun _ => univ.erase y) (fun _ x => (q x).toReal),
      Finset.sum_erase_eq_sub (Finset.mem_univ y),
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have := Finset.sum_filter_add_sum_filter_not univ (fun zs : Fin n → Haplotype L => ∃ i, zs i = y)
    (fun zs => ∏ i, (q (zs i)).toReal)
  linarith

/-- The exact capture probability is at least `1 - e^{-n g}`, and it reaches `1 - ε` as soon as
`n ≥ -log ε / g`. -/
private theorem capture_bounds (n : ℕ) {g ε : ℝ} (hg1 : g ≤ 1) :
    1 - Real.exp (-(n * g)) ≤ 1 - (1 - g) ^ n ∧
      (0 < ε → 0 < g → -Real.log ε / g ≤ n → 1 - ε ≤ 1 - (1 - g) ^ n) := by
  have hpow : (1 - g) ^ n ≤ Real.exp (-(n * g)) := by
    calc (1 - g) ^ n ≤ Real.exp (-g) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-g)]) n
      _ = Real.exp (-(n * g)) := by rw [← Real.exp_nat_mul]; ring_nf
  refine ⟨by linarith, fun hε hg hn => ?_⟩
  have h1 : -Real.log ε ≤ n * g := by
    rwa [div_le_iff₀ hg] at hn
  have h2 : Real.exp (-(n * g)) ≤ ε := by
    calc Real.exp (-(n * g)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε
  linarith

/-! ### The EM with an internal list -/

/-- **The EM update restricted to a list.** For a list `R` of haplotypes, pools of `k` individuals
(`K = 2k` haplotypes each), observed pool totals `t₁, …, tₙ` (the allele count of each locus) and
current frequencies `f`, the update is `f'(y) = m̂(y) / (nK)` with `m̂(y) = ∑ᵢ K Pᵢ(y)`. Here
`Pᵢ(y)` is the sum of `∏ⱼ f(yⱼ)` over the configurations `(y₁, …, y_K)` of haplotypes in `R` with
`y₁ = y` and total `tᵢ`, divided by the same sum over all configurations in `R` with total `tᵢ`.
The pool size `k ≥ 1` is an assumption of the setting; it makes the first position `y₁` exist.
When no configuration in `R` has total `tᵢ`, the ratio `Pᵢ(y)` is read as `0`, and the update is `0`
when there are no pools (`n = 0`).

Source: [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for
estimating haplotype distributions of rare variants from pooled genotype data* (Methods, Eqs. 2-4
and Lemma 1)][kuk2013internallist] (not read; unverified) -/
noncomputable def emUpdate (R : Finset (Haplotype L)) (k : ℕ) [NeZero k] {n : ℕ}
    (t : Fin n → Fin L → ℕ) (f : Haplotype L → ℝ) (y : Haplotype L) : ℝ :=
  (∑ i, (2 * k : ℝ) *
      ((∑ ys ∈ (Fintype.piFinset fun _ : Fin (2 * k) => R).filter
          (fun ys => ys 0 = y ∧ poolTotals k ys = t i), ∏ j, f (ys j)) /
        ∑ ys ∈ (Fintype.piFinset fun _ : Fin (2 * k) => R).filter
          (fun ys => poolTotals k ys = t i), ∏ j, f (ys j))) / (n * (2 * k))

/-- **The internal list.** The list starts from the distinct collapsed vectors of the sample (the
collapsed-data list) and is augmented with every haplotype that carries a single variant.

Source: [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for
estimating haplotype distributions of rare variants from pooled genotype data* (Methods, Eqs. 2-4
and Lemma 1)][kuk2013internallist] (not read; unverified) -/
def internalList {n : ℕ} (z : Fin n → Haplotype L) : Finset (Haplotype L) :=
  univ.image z ∪ univ.image fun l : Fin L => fun l' => decide (l' = l)

/-- **Trimming the list.** At each iteration the list keeps the haplotypes whose estimated frequency
is at least the threshold `τ`, and drops those whose estimated frequency falls below it. The choice
of `τ` (benchmarked by matching the EM estimate of `f(0)` to its collapsed-data estimate) is a
tuning rule, not part of this definition.

Source: [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for
estimating haplotype distributions of rare variants from pooled genotype data* (Methods, Eqs. 2-4
and Lemma 1)][kuk2013internallist] (not read; unverified) -/
noncomputable def trimList (R : Finset (Haplotype L)) (f : Haplotype L → ℝ) (τ : ℝ) :
    Finset (Haplotype L) :=
  R.filter fun y => τ ≤ f y

/-- **One iteration of the EM with an internal list.** From a list `R` and frequencies `f`, compute
the EM update `f'` restricted to `R` (`emUpdate`) and trim `R` at the threshold `τ` using `f'`
(`trimList`). The pool size `k ≥ 1` is an assumption of the setting.

Source: [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for
estimating haplotype distributions of rare variants from pooled genotype data* (Methods, Eqs. 2-4
and Lemma 1)][kuk2013internallist] (not read; unverified) -/
noncomputable def emListStep (k : ℕ) [NeZero k] {n : ℕ} (t : Fin n → Fin L → ℕ) (τ : ℝ)
    (Rf : Finset (Haplotype L) × (Haplotype L → ℝ)) :
    Finset (Haplotype L) × (Haplotype L → ℝ) :=
  (trimList Rf.1 (emUpdate Rf.1 k t Rf.2) τ, emUpdate Rf.1 k t Rf.2)

/-- For a law supported in `R`, the weight of the configurations from `R` with a property is the
probability of that property. -/
private theorem list_sum_eq (q : PMF (Haplotype L)) (K : ℕ) (R : Finset (Haplotype L))
    (hR : ∀ x, q x ≠ 0 → x ∈ R) (P : (Fin K → Haplotype L) → Prop) [DecidablePred P] :
    ∑ ys ∈ (Fintype.piFinset fun _ : Fin K => R).filter P, ∏ j, (q (ys j)).toReal =
      ((independentDraws q K).toOuterMeasure {ys | P ys}).toReal := by
  classical
  rw [draws_measure]
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) ?_
  intro ys hys hnot
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys
  simp only [Finset.mem_filter, Fintype.mem_piFinset, hys, and_true, not_forall] at hnot
  obtain ⟨j, hj⟩ := hnot
  have hq : q (ys j) = 0 := by
    by_contra h
    exact hj (hR _ h)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hq, ENNReal.toReal_zero])

/-- **E-step.** For a law `q` supported in the list `R`, the EM update is the average over the
pools of `K` times the conditional probability that the first haplotype is `y` given the pool
total. -/
private theorem emUpdate_eq (R : Finset (Haplotype L)) (k : ℕ) [NeZero k] {n : ℕ}
    (t : Fin n → Fin L → ℕ) (q : PMF (Haplotype L)) (hR : ∀ x, q x ≠ 0 → x ∈ R)
    (y : Haplotype L) :
    emUpdate R k t (fun x => (q x).toReal) y =
      (∑ i, (2 * k : ℝ) *
        (((independentDraws q (2 * k)).toOuterMeasure
            {ys | ys 0 = y ∧ poolTotals k ys = t i}).toReal /
          ((independentDraws q (2 * k)).toOuterMeasure {ys | poolTotals k ys = t i}).toReal)) /
        (n * (2 * k)) := by
  classical
  unfold emUpdate
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [list_sum_eq q (2 * k) R hR, list_sum_eq q (2 * k) R hR]

/-- **Complete-data maximum likelihood.** If the `nK` haplotypes `h i j` of the pools were
observed, the law with frequencies `m(y) / (nK)`, `m(y)` the count of `y`, maximizes the
likelihood `∏ᵢ ∏ⱼ q(h i j)` over all laws `q`. Derived from the categorical maximum likelihood
inequality `Convexity.StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights`. -/
private theorem complete_mle {n : ℕ} (k : ℕ) (h : Fin n → Fin (2 * k) → Haplotype L)
    (hN : 0 < n * (2 * k)) :
    ∃ qh : PMF (Haplotype L),
      (∀ y, (qh y).toReal =
        ((univ.filter fun p : Fin n × Fin (2 * k) => h p.1 p.2 = y).card : ℝ) / (n * (2 * k))) ∧
      ∀ q : PMF (Haplotype L), ∏ i, ∏ j, (q (h i j)).toReal ≤ ∏ i, ∏ j, (qh (h i j)).toReal := by
  classical
  set N : ℕ := n * (2 * k) with hNdef
  set c : Haplotype L → ℕ :=
    fun y => (univ.filter fun p : Fin n × Fin (2 * k) => h p.1 p.2 = y).card with hcdef
  have hc_sum : ∑ y, c y = N := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n × Fin (2 * k))))
      (t := univ) (f := fun p => h p.1 p.2) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ENNReal) ≠ 0 := by exact_mod_cast hN.ne'
  let qh : PMF (Haplotype L) := PMF.ofFintype (fun y => (c y : ENNReal) / N) (by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
    exact ENNReal.mul_inv_cancel hNne (ENNReal.natCast_ne_top N))
  have hqh : ∀ y, (qh y).toReal = (c y : ℝ) / N := fun y => by
    simp [qh, PMF.ofFintype_apply, ENNReal.toReal_div]
  refine ⟨qh, fun y => by rw [hqh y, hNdef]; push_cast; rfl, fun q => ?_⟩
  -- group the likelihood by haplotype
  have hgroup : ∀ a : Haplotype L → ℝ, ∏ i, ∏ j, a (h i j) = ∏ y, a y ^ c y := by
    intro a
    rw [← Fintype.prod_prod_type (fun p : Fin n × Fin (2 * k) => a (h p.1 p.2)),
      ← Finset.prod_fiberwise univ (fun p : Fin n × Fin (2 * k) => h p.1 p.2)
        (fun p => a (h p.1 p.2))]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
      Finset.prod_const]
  rw [hgroup fun y => (q y).toReal, hgroup fun y => (qh y).toReal]
  simp only [hqh]
  -- the categorical maximum likelihood inequality
  have h := Convexity.StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights (a := fun y => (c y : ℝ))
    (θ := fun y => (q y).toReal) (fun _ => Nat.cast_nonneg _) (fun _ => ENNReal.toReal_nonneg)
    (MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q)
  have hsum : (0 : ℝ) < ∑ y, (c y : ℝ) := by
    rw [← Nat.cast_sum, hc_sum]
    exact hNpos
  simp only [Real.rpow_natCast, Convexity.StdSimplex.normalizeWeights_of_pos hsum] at h
  rwa [← Nat.cast_sum, hc_sum] at h

/-! ### The lemma -/

/-- **Collapsing amplifies rare haplotype frequencies, and the EM with an internal list.**
Pools of $k$ individuals hold $K = 2k$ independent haplotypes with law $f$ on $\{0,1\}^L$, and
$g$ is the law of the collapsed pool vector (`collapsedLaw`); $0$ is the ancestral haplotype.

1. For every non-ancestral haplotype $y \ne 0$, $g(y) \ge 2k\,f(y)\,f(0)^{2k-1}$.
2. If $k \ge 1$, then $g(y) > f(y)$ whenever $f(y) > 0$ and $f(0) > (1/(2k))^{1/(2k-1)}$.
3. $g(0) = f(0)^{2k}$, and $g(0) < f(0)$ when $k \ge 1$ and $0 < f(0) < 1$.
4. *Capture.* A haplotype $y$ appears among $n$ independent draws from a law $q$ with probability
   exactly $1-(1-q(y))^n$: for $q = g$ among $n$ collapsed pool vectors, for $q = f$ among $n$
   directly sampled haplotypes. For $q = g$ this probability is at least $1 - e^{-n g(y)}$, and it
   is at least $1 - \varepsilon$ whenever $\varepsilon > 0$, $g(y) > 0$ and
   $n \ge -\log(\varepsilon)/g(y)$.
5. *EM with a list.* If the $nK > 0$ haplotypes of $n$ pools were observed, the law with
   frequencies $m(y)/(nK)$, $m(y)$ the count of $y$, maximizes the likelihood. For $k \ge 1$ and a
   law $q$ supported in a list $R$, the EM update restricted to $R$ (`emUpdate`) at $q$ is
   $\hat m(y)/(nK)$ with
   $\hat m(y) = \sum_i K\,\mathbb P(Y_{i1} = y \mid T_i = t_i)$, the conditional probability of
   the first haplotype given the pool total under $K$ independent haplotypes with law $q$.

The approximation $1-(1-g(y))^n \approx 1-e^{-ng(y)}$ and the Poisson-approximation sufficiency
are replaced by the exact capture probability, its lower bound $1 - e^{-ng(y)}$, and the exact
sufficient condition $n \ge -\log(\varepsilon)/g(y)$, which implies the approximate claim. The
conditions $k \ge 1$, $0 < f(0) < 1$ and $nK > 0$ are needed where stated: for $k = 0$ the
collapsed law sits on $0$, and $g(0) = f(0)$ at $f(0) \in \{0, 1\}$. A conditional probability
given an impossible pool total is read as $0$, and so is an average over no pools. The complete-data
maximum likelihood is the categorical maximum likelihood inequality
`Convexity.StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights` applied to the counts. The internal
list (`internalList`), its trimming (`trimList`) and one EM iteration with trimming (`emListStep`)
are the algorithm's defined notions; the benchmarking of the trimming threshold is a tuning rule,
not a statement.

Source: [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for
estimating haplotype distributions of rare variants from pooled genotype data* (Methods, Eqs. 2-4
and Lemma 1)][kuk2013internallist] (not read; unverified) -/
theorem collapsing_amplifies (k : ℕ) (f : PMF (Haplotype L)) :
    (∀ y : Haplotype L, y ≠ (fun _ => false) →
      2 * k * (f y).toReal * (f fun _ => false).toReal ^ (2 * k - 1) ≤
        (collapsedLaw k f y).toReal) ∧
    (1 ≤ k → ∀ y : Haplotype L, y ≠ (fun _ => false) → 0 < (f y).toReal →
      (1 / (2 * k : ℝ)) ^ (1 / (2 * k - 1 : ℝ)) < (f fun _ => false).toReal →
      (f y).toReal < (collapsedLaw k f y).toReal) ∧
    (collapsedLaw k f fun _ => false).toReal = (f fun _ => false).toReal ^ (2 * k) ∧
    (1 ≤ k → 0 < (f fun _ => false).toReal → (f fun _ => false).toReal < 1 →
      (collapsedLaw k f fun _ => false).toReal < (f fun _ => false).toReal) ∧
    (∀ (q : PMF (Haplotype L)) (n : ℕ) (y : Haplotype L),
      ((independentDraws q n).toOuterMeasure {zs | ∃ i, zs i = y}).toReal =
        1 - (1 - (q y).toReal) ^ n) ∧
    (∀ (n : ℕ) (y : Haplotype L),
      1 - Real.exp (-(n * (collapsedLaw k f y).toReal)) ≤
        ((independentDraws (collapsedLaw k f) n).toOuterMeasure {zs | ∃ i, zs i = y}).toReal) ∧
    (∀ (n : ℕ) (y : Haplotype L) (ε : ℝ), 0 < ε → 0 < (collapsedLaw k f y).toReal →
      -Real.log ε / (collapsedLaw k f y).toReal ≤ n →
      1 - ε ≤
        ((independentDraws (collapsedLaw k f) n).toOuterMeasure {zs | ∃ i, zs i = y}).toReal) ∧
    (∀ {n : ℕ} (h : Fin n → Fin (2 * k) → Haplotype L), 0 < n * (2 * k) →
      ∃ qh : PMF (Haplotype L),
        (∀ y, (qh y).toReal =
          ((univ.filter fun p : Fin n × Fin (2 * k) => h p.1 p.2 = y).card : ℝ) /
            (n * (2 * k))) ∧
        ∀ q : PMF (Haplotype L), ∏ i, ∏ j, (q (h i j)).toReal ≤ ∏ i, ∏ j, (qh (h i j)).toReal) ∧
    (∀ [NeZero k] (R : Finset (Haplotype L)) {n : ℕ} (t : Fin n → Fin L → ℕ)
      (q : PMF (Haplotype L)), (∀ x, q x ≠ 0 → x ∈ R) → ∀ y : Haplotype L,
      emUpdate R k t (fun x => (q x).toReal) y =
        (∑ i, (2 * k : ℝ) *
          (((independentDraws q (2 * k)).toOuterMeasure
              {ys | ys 0 = y ∧ poolTotals k ys = t i}).toReal /
            ((independentDraws q (2 * k)).toOuterMeasure
              {ys | poolTotals k ys = t i}).toReal)) / (n * (2 * k))) := by
  have hlow : ∀ y : Haplotype L, y ≠ (fun _ => false) →
      2 * k * (f y).toReal * (f fun _ => false).toReal ^ (2 * k - 1) ≤
        (collapsedLaw k f y).toReal := fun y hy => by
    have := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lower_bound k f hy)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using this
  have hg1 : ∀ y, (collapsedLaw k f y).toReal ≤ 1 := fun y => by
    simpa using (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr
      (PMF.coe_le_one _ y)
  refine ⟨hlow, fun hk y hy hfy h0 => ?_, ?_, fun hk h0 h1 => ?_, capture_eq,
    fun n y => ?_, fun n y ε hε hg hn => ?_, fun h hN => complete_mle k h hN,
    fun R n t q hR y => emUpdate_eq R k t q hR y⟩
  · -- amplification
    have hm : 1 ≤ 2 * k - 1 := by omega
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hpow := lt_pow_of_rpow_lt (a := 1 / (2 * k : ℝ)) (x := (f fun _ => false).toReal)
      (by positivity) hm (by rw [hcast]; exact h0)
    have hkpos : (0 : ℝ) < 2 * k := by positivity
    have hgt : 1 < 2 * k * (f fun _ => false).toReal ^ (2 * k - 1) := by
      rw [div_lt_iff₀ hkpos] at hpow
      linarith
    calc (f y).toReal < 2 * k * (f fun _ => false).toReal ^ (2 * k - 1) * (f y).toReal :=
          lt_mul_left hfy hgt
      _ = 2 * k * (f y).toReal * (f fun _ => false).toReal ^ (2 * k - 1) := by ring
      _ ≤ _ := hlow y hy
  · -- ancestral mass
    rw [ancestral_eq, ENNReal.toReal_pow]
  · -- the ancestral mass decreases
    rw [ancestral_eq, ENNReal.toReal_pow]
    exact pow_lt_self_of_lt_one₀ h0 h1 (by omega)
  · rw [capture_eq]
    exact (capture_bounds n (ε := 1) (hg1 y)).1
  · rw [capture_eq]
    exact (capture_bounds n (hg1 y)).2 hε hg hn

end Domains.Biology.StatisticalGenetics.CollapsingAmplification
