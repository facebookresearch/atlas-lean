/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.Probability.Independence.SequenceConsequences

/-!
# Hoeffding's inequality when some variables depend on each other

The questions of a benchmark often come in groups, such as several questions on one passage,
and the scores within a group need not be independent. Which deviation bound does the sum or
the average of bounded scores still satisfy?

The answer used here covers the variables by families of independent variables. If every
variable has total weight one in the families, then the sum of the deviations from the means is
a weighted sum of sums of independent variables, and the bounds of the families combine without
any assumption on the dependence between the families.

* `measureReal_sum_sub_ge_le_of_cover`: on a probability space, for almost everywhere
  measurable variables $X_i \in [a_i, b_i]$ almost surely, covered by families of independent
  variables with weights $w_j \ge 0$ of total $W$ such that every variable has total weight one,
  the sum of the deviations from the means is at least $t \ge 0$ with probability at most
  $\exp(-2t^2/(W \sum_i (b_i - a_i)^2))$; the same bound holds for the lower tail, and twice the
  bound for the absolute value.
* `measureReal_sum_sub_ge_le_of_coloring`: if the almost everywhere measurable variables
  $X_v \in [a_v, b_v]$ almost surely on the vertices of a finite graph are independent on every
  set of pairwise nonadjacent vertices, a proper coloring with $K$ colors gives the bound with
  $W = K$, for the upper tail and, with a factor $2$, for the absolute value.
* `measureReal_avg_sub_ge_le_of_groups`: for $n$ almost everywhere measurable variables with
  values in $[a, b]$ almost surely, in groups of at most $m$ variables such that any choice of
  at most one variable per group gives independent variables, the average minus the average of
  the means is at least $t \ge 0$ with probability at most $\exp(-2(n/m)t^2/(b - a)^2)$, and is
  at least $t$ in absolute value with probability at most twice this.
* `measureReal_avg_sub_ge_le_of_windows`: the same bounds for $n$ observations
  $X_i = f_i(\xi_i, \dots, \xi_{i+m-1})$, where $\xi_0, \xi_1, \dots$ are independent measurable
  random variables, each $f_i$ is measurable, and $X_i \in [a, b]$ almost surely; the window for
  $X_i$ starts at $i$. For $m = 0$, $f_i$ takes an empty vector as input.

**Reading.** Under the condition of the third theorem with $m \ge 1$, $n$ scores in groups of at
most $m$ satisfy the Hoeffding bound with the number $n/m$ in place of the number of independent
scores, whatever the dependence inside the groups. The condition holds when the whole groups,
regarded as random vectors, are mutually independent; this sufficient condition is not necessary
(not formalized). The factor $m$ cannot be dropped: if each of two independent fair coins is counted
twice, the average of the $4$ scores is at least its mean plus $1/2$ with probability $1/4$, more
than the bound $e^{-2}$ for $4$ independent scores.

Not claimed: that the bound is good when the dependence inside the groups is weak, or a version with
variances. No conclusion is claimed when the assumption of joint independence for every choice of at
most one variable from each group fails.

## References

* S. Janson, *Large deviations for sums of partly dependent random variables*, Random Structures
  & Algorithms 24 (2004), 234–248 (not read; unverified).
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024) (not read; unverified).
* W. Hoeffding, "Probability inequalities for sums of bounded random variables", J. Amer. Statist.
  Assoc. 58 (1963) (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathlibExt.Probability.HoeffdingPartlyDependent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

-- A sub-Gaussian bound with parameter `c` holds with every larger parameter.
private theorem hasSubgaussianMGF_mono {X : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    (hc : c ≤ c') : HasSubgaussianMGF X c' μ :=
  ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (exp_le_exp.2 (by
    have : (c : ℝ) ≤ c' := hc
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith))⟩

-- Finite sums of sub-Gaussian variables, with any dependence: the square roots of the
-- parameters add up.
private theorem hasSubgaussianMGF_finset_sum [IsProbabilityMeasure μ] {κ : Type*}
    (s : Finset κ) {Y : κ → Ω → ℝ} {c : κ → ℝ≥0}
    (h : ∀ j ∈ s, HasSubgaussianMGF (Y j) (c j) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ j ∈ s, Y j ω) ((∑ j ∈ s, NNReal.sqrt (c j)) ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasSubgaussianMGF.fun_zero]
  | insert j s hj ih =>
    have hs := ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
    have hadd := (h j (Finset.mem_insert_self j s)).add hs
    simp only [NNReal.sqrt_sq] at hadd
    simp_rw [Finset.sum_insert hj]
    exact hadd

-- Weights of total one at every index turn a weighted sum of sums over the families into the
-- plain sum.
private theorem sum_cover {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : κ → Finset ι) (w : κ → R) (hcover : ∀ i, ∑ j with i ∈ A j, w j = 1)
    (y : ι → R) : ∑ j, w j * ∑ i ∈ A j, y i = ∑ i, y i := by
  calc ∑ j, w j * ∑ i ∈ A j, y i
      = ∑ j, ∑ i, if i ∈ A j then w j * y i else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ = ∑ i, ∑ j, if i ∈ A j then w j * y i else 0 := Finset.sum_comm
    _ = ∑ i, (∑ j with i ∈ A j, w j) * y i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ i, y i := by simp [hcover]

-- The upper tail of the first theorem.
private theorem upper_of_cover [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : ι → ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (A : κ → Finset ι) {w : κ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hcover : ∀ i, ∑ j with i ∈ A j, w j = 1)
    (hind : ∀ j, iIndepFun (fun i : A j ↦ X i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤
        exp (-2 * t ^ 2 / ((∑ j, w j) * ∑ i, (b i - a i) ^ 2)) := by
  set d : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2 with hd
  set c : κ → ℝ≥0 := fun j ↦ ∑ i ∈ A j, d i with hc
  set wN : κ → ℝ≥0 := fun j ↦ ⟨w j, hw j⟩ with hwN
  -- Each family gives a sub-Gaussian sum.
  have hfam : ∀ j, HasSubgaussianMGF (fun ω ↦ ∑ i ∈ A j, (X i ω - μ[X i])) (c j) μ := by
    intro j
    have hind' := (hind j).comp (fun i x ↦ x - μ[X (i : ι)]) (fun _ ↦ measurable_sub_const _)
    have h := HasSubgaussianMGF.sum_of_iIndepFun hind' (c := fun i : A j ↦ d i)
      (s := Finset.univ) (fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (hX i) (hab i))
    simp only [Finset.sum_coe_sort (A j) (fun i ↦ d i), Function.comp_apply] at h
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    exact Finset.sum_coe_sort (A j) (fun i ↦ X i ω - μ[X i])
  -- The weighted sum of the families.
  have hsum := hasSubgaussianMGF_finset_sum (μ := μ) Finset.univ
    (fun j _ ↦ (hfam j).const_mul (w j))
  -- It is the sum of the deviations.
  have hS := hsum.congr (ae_of_all _ fun ω ↦ sum_cover A w hcover fun i ↦ X i ω - μ[X i])
  -- Cauchy–Schwarz bounds its parameter.
  have hcoverN : ∀ i, ∑ j with i ∈ A j, wN j = 1 := fun i ↦ by
    apply NNReal.eq
    push_cast [NNReal.coe_sum]
    exact hcover i
  have hparam : (∑ j, NNReal.sqrt (⟨w j ^ 2, sq_nonneg _⟩ * c j)) ^ 2 ≤
      (∑ j, wN j) * ∑ i, d i := by
    have hsq : ∀ j, NNReal.sqrt (⟨w j ^ 2, sq_nonneg _⟩ * c j) = wN j * NNReal.sqrt (c j) := by
      intro j
      have : (⟨w j ^ 2, sq_nonneg _⟩ : ℝ≥0) = wN j ^ 2 := by
        ext
        change w j ^ 2 = ((wN j ^ 2 : ℝ≥0) : ℝ)
        rw [NNReal.coe_pow]
        rfl
      rw [this]
      exact (NNReal.sqrt_mul (wN j ^ 2) (c j)).trans (by rw [NNReal.sqrt_sq])
    simp_rw [hsq]
    calc (∑ j, wN j * NNReal.sqrt (c j)) ^ 2 ≤ (∑ j, wN j) * ∑ j, wN j * c j :=
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ by positivity)
            (fun _ _ ↦ by positivity)
            fun j _ ↦ by rw [mul_pow, NNReal.sq_sqrt, sq, mul_assoc]
      _ = (∑ j, wN j) * ∑ i, d i := by rw [sum_cover A wN hcoverN d]
  have htail := (hasSubgaussianMGF_mono hS hparam).measure_ge_le ht
  refine htail.trans_eq (congrArg exp ?_)
  have hdi : ∀ i, ((d i : ℝ≥0) : ℝ) = (b i - a i) ^ 2 / 4 := fun i ↦ by
    simp only [hd, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  have hwj : ∀ j, ((wN j : ℝ≥0) : ℝ) = w j := fun j ↦ rfl
  rw [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_sum]
  simp only [hwj, hdi]
  rw [← Finset.sum_div]
  ring

/-- **On a probability space, for almost everywhere measurable real random variables
$X_i \in [a_i, b_i]$ almost surely, indexed by a finite set and covered by finitely many families
$A_j$ of independent variables with weights $w_j \ge 0$ such that every variable has total weight
one, the sum of the deviations from the means is at least $t \ge 0$ with probability at most
$\exp(-2t^2/(W \sum_i (b_i - a_i)^2))$, $W = \sum_j w_j$; the lower tail has the same bound and the
absolute value twice the bound.** Let $(\Omega, P)$ be a probability space, $I$ and $J$ finite sets,
$X_i$ for $i \in I$ almost everywhere measurable real random variables with $a_i \le X_i \le b_i$
almost surely, $A_j \subseteq I$ for $j \in J$, and $w_j \ge 0$ such that
$\sum_{j : i \in A_j} w_j = 1$ for every $i \in I$ and the variables $X_i$, $i \in A_j$, are
independent for every $j$. Let $S = \sum_{i \in I} (X_i - \mathbb E X_i)$, $W = \sum_{j \in J} w_j$,
$D = \sum_{i \in I} (b_i - a_i)^2$ and $t \ge 0$. Then:

1. $P(S \ge t) \le \exp(-2t^2/(WD))$;
2. $P(S \le -t) \le \exp(-2t^2/(WD))$;
3. $P(|S| \ge t) \le 2\exp(-2t^2/(WD))$.

A quotient by $0$ is read as $0$: when $WD = 0$ the bounds of items 1 and 2 are $1$ and the bound of
item 3 is $2$.

Source: derived here, except that the case of a single family of weight one with $a_i = a$ and
$b_i = b$, read for the average, is F. Bach, *Learning Theory from First Principles*, MIT Press
(2024), Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet after
Corollary 1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58
(1963), Theorem 2 (not read; unverified), for the first item; W. Hoeffding, J. Amer. Statist. Assoc.
58 (1963), Theorem 2, applied to $-Z_i$ (not read; unverified); F. Bach, *Learning Theory from First
Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary 1.1 (not read; unverified), for the
second item; F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1,
Corollary 1.1 (stated for $Z_i \in [0, 1]$) and the first bullet after it (the range $[a, b]$) (not
read; unverified), for the third item. For the values at the coordinates of a product measure of a
measurable function with values in $[a, b]$, this case of the third item is also W. Hoeffding,
"Probability inequalities for sums of bounded random variables", J. Amer. Statist. Assoc. 58 (1963);
numbering of the preprint, Institute of Statistics Mimeo Series No. 326, University of North
Carolina at Chapel Hill (1962), Theorem 2, inequality (2.10), which is stated there for the upper
tail of a sum of independent random variables with values in bounded intervals, together with the
remark at (1.4) that the two-sided bound follows (not read; unverified); the form for the
coordinates of a product measure is derived here. Background: S. Janson, *Large deviations for sums
of partly dependent random variables*, Random Structures & Algorithms 24 (2004), 234–248 (not read;
unverified). -/
theorem measureReal_sum_sub_ge_le_of_cover [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : ι → ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (A : κ → Finset ι) {w : κ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hcover : ∀ i, ∑ j with i ∈ A j, w j = 1)
    (hind : ∀ j, iIndepFun (fun i : A j ↦ X i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤
        exp (-2 * t ^ 2 / ((∑ j, w j) * ∑ i, (b i - a i) ^ 2)) ∧
    μ.real {ω | ∑ i, (X i ω - μ[X i]) ≤ -t} ≤
        exp (-2 * t ^ 2 / ((∑ j, w j) * ∑ i, (b i - a i) ^ 2)) ∧
    μ.real {ω | t ≤ |∑ i, (X i ω - μ[X i])|} ≤
        2 * exp (-2 * t ^ 2 / ((∑ j, w j) * ∑ i, (b i - a i) ^ 2)) := by
  have hup := upper_of_cover hX hab A hw hcover hind ht
  have hlow : μ.real {ω | ∑ i, (X i ω - μ[X i]) ≤ -t} ≤
      exp (-2 * t ^ 2 / ((∑ j, w j) * ∑ i, (b i - a i) ^ 2)) := by
    have h := upper_of_cover (X := fun i ω ↦ -X i ω) (a := fun i ↦ -b i) (b := fun i ↦ -a i)
      (fun i ↦ (hX i).neg)
      (fun i ↦ by filter_upwards [hab i] with ω h using ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
      A hw hcover (fun j ↦ (hind j).comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) ht
    have hba : ∀ i, (-a i - -b i) ^ 2 = (b i - a i) ^ 2 := fun i ↦ by ring
    simp only [hba] at h
    refine le_of_eq_of_le (congrArg μ.real (Set.ext fun ω ↦ ?_)) h
    have e : ∑ i, (-X i ω - μ[fun ω ↦ -X i ω]) = -∑ i, (X i ω - μ[X i]) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_neg]; ring
    simp only [Set.mem_ofPred_eq, e]
    constructor <;> intro h <;> linarith
  refine ⟨hup, hlow, ?_⟩
  have hsub : {ω | t ≤ |∑ i, (X i ω - μ[X i])|} ⊆
      {ω | t ≤ ∑ i, (X i ω - μ[X i])} ∪ {ω | ∑ i, (X i ω - μ[X i]) ≤ -t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_abs'.mp hω with h | h
    · exact Or.inr h
    · exact Or.inl h
  calc _ ≤ μ.real ({ω | t ≤ ∑ i, (X i ω - μ[X i])} ∪ {ω | ∑ i, (X i ω - μ[X i]) ≤ -t}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hup hlow
    _ = _ := by ring

-- Classes of independent variables: the bounds with the number of classes as total weight.
private theorem tails_of_classes [IsProbabilityMeasure μ] {ι K : Type*} [Fintype ι]
    [Fintype K] [DecidableEq K] {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (c : ι → K)
    (hind : ∀ k, iIndepFun (fun i : (Finset.univ.filter fun i ↦ c i = k) ↦ X i) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤
        exp (-2 * t ^ 2 / (Fintype.card K * ∑ i, (b i - a i) ^ 2)) ∧
    μ.real {ω | t ≤ |∑ i, (X i ω - μ[X i])|} ≤
        2 * exp (-2 * t ^ 2 / (Fintype.card K * ∑ i, (b i - a i) ^ 2)) := by
  classical
  have hcover : ∀ i, ∑ k with i ∈ Finset.univ.filter (fun i ↦ c i = k), (1 : ℝ) = 1 := by
    intro i
    simp [Finset.filter_eq]
  have h := measureReal_sum_sub_ge_le_of_cover hX hab (fun k ↦ Finset.univ.filter fun i ↦ c i = k)
    (fun _ ↦ zero_le_one) hcover hind ht
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact ⟨h.1, h.2.2⟩

-- From sums to averages, for `n` variables with a common range.
private theorem avg_of_sum [IsProbabilityMeasure μ] {n m : ℕ} {Y : Fin n → Ω → ℝ} {a b t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ s : ℝ, 0 ≤ s →
      μ.real {ω | s ≤ ∑ i, (Y i ω - μ[Y i])} ≤
        exp (-2 * s ^ 2 / (m * ∑ _i : Fin n, (b - a) ^ 2)) ∧
      μ.real {ω | s ≤ |∑ i, (Y i ω - μ[Y i])|} ≤
        2 * exp (-2 * s ^ 2 / (m * ∑ _i : Fin n, (b - a) ^ 2))) :
    μ.real {ω | t ≤ (1 / n : ℝ) * ∑ i, Y i ω - (1 / n : ℝ) * ∑ i, μ[Y i]} ≤
        exp (-2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2) ∧
    μ.real {ω | t ≤ |(1 / n : ℝ) * ∑ i, Y i ω - (1 / n : ℝ) * ∑ i, μ[Y i]|} ≤
        2 * exp (-2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_div, mul_zero, zero_mul, exp_zero, mul_one]
    exact ⟨measureReal_le_one, measureReal_le_one.trans (by norm_num)⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have havg : ∀ ω, (1 / n : ℝ) * ∑ i, Y i ω - (1 / n : ℝ) * ∑ i, μ[Y i] =
      (∑ i, (Y i ω - μ[Y i])) / n := fun ω ↦ by
    rw [Finset.sum_sub_distrib]
    ring
  have hexp : -2 * ((n : ℝ) * t) ^ 2 / (m * ∑ _i : Fin n, (b - a) ^ 2) =
      -2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · simp [hm]
    rcases eq_or_ne (b - a) 0 with hba | hba
    · simp [hba]
    field_simp
  have h' := h (n * t) (by positivity)
  rw [hexp] at h'
  constructor
  · refine le_of_eq_of_le (congrArg μ.real (Set.ext fun ω ↦ ?_)) h'.1
    simp only [Set.mem_ofPred_eq, havg, le_div_iff₀ hn']
    rw [mul_comm]
  · refine le_of_eq_of_le (congrArg μ.real (Set.ext fun ω ↦ ?_)) h'.2
    simp only [Set.mem_ofPred_eq, havg, abs_div, abs_of_pos hn', le_div_iff₀ hn']
    rw [mul_comm]

/-- **If almost everywhere measurable real random variables $X_v \in [a_v, b_v]$ almost surely on
the vertices of a finite graph are independent on every set of pairwise nonadjacent vertices, then
for a proper coloring with $K$ colors the sum of the deviations from the means is at least $t \ge 0$
with probability at most $\exp(-2t^2/(K \sum_v (b_v - a_v)^2))$, and its absolute value with
probability at most twice this.** Let $(\Omega, P)$ be a measure space, $G$ a graph on a finite
vertex set $V$, and $X_v$ for $v \in V$ almost everywhere measurable real random variables with
$a_v \le X_v \le b_v$ almost surely, such that for every set $S \subseteq V$ of pairwise nonadjacent
vertices the variables $X_v$, $v \in S$, are independent. Let $c$ be a coloring of the vertices with
$K$ colors in which adjacent vertices have different colors, let
$S = \sum_{v} (X_v - \mathbb E X_v)$, $D = \sum_v (b_v - a_v)^2$ and $t \ge 0$. Then:

1. $P(S \ge t) \le \exp(-2t^2/(KD))$;
2. $P(|S| \ge t) \le 2\exp(-2t^2/(KD))$.

A quotient by $0$ is read as $0$: when $KD = 0$ the bound of item 1 is $1$ and that of item 2 is
$2$.

Source: derived here, except that the case of the graph without edges and one color, with $a_v = a$
and $b_v = b$, read for the average, is F. Bach, *Learning Theory from First Principles*, MIT Press
(2024), Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet after
Corollary 1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58
(1963), Theorem 2 (not read; unverified), for the first item; F. Bach, *Learning Theory from First
Principles*, MIT Press (2024), Section 1.2.1, Corollary 1.1 (stated for $Z_i \in [0, 1]$) and the
first bullet after it (the range $[a, b]$) (not read; unverified), for the second item. For the
values at the coordinates of a product measure of a measurable function with values in $[a, b]$,
this case of the second item is also W. Hoeffding, "Probability inequalities for sums of bounded
random variables", J. Amer. Statist. Assoc. 58 (1963); numbering of the preprint, Institute of
Statistics Mimeo Series No. 326, University of North Carolina at Chapel Hill (1962), Theorem 2,
inequality (2.10), which is stated there for the upper tail of a sum of independent random variables
with values in bounded intervals, together with the remark at (1.4) that the two-sided bound follows
(not read; unverified); the form for the coordinates of a product measure is derived here.
Background: S. Janson, *Large deviations for sums of partly dependent random variables*, Random
Structures & Algorithms 24 (2004), 234–248 (not read; unverified). -/
theorem measureReal_sum_sub_ge_le_of_coloring {V K : Type*} [Fintype V] [Fintype K]
    {X : V → Ω → ℝ} (hX : ∀ v, AEMeasurable (X v) μ) {a b : V → ℝ}
    (hab : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v)) (G : SimpleGraph V) (c : G.Coloring K)
    (hind : ∀ S : Finset V, G.IsIndepSet (S : Set V) → iIndepFun (fun v : S ↦ X v) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ v, (X v ω - μ[X v])} ≤
        exp (-2 * t ^ 2 / (Fintype.card K * ∑ v, (b v - a v) ^ 2)) ∧
    μ.real {ω | t ≤ |∑ v, (X v ω - μ[X v])|} ≤
        2 * exp (-2 * t ^ 2 / (Fintype.card K * ∑ v, (b v - a v) ^ 2)) := by
  classical
  have hP : IsProbabilityMeasure μ := (hind ∅ (by simp)).isProbabilityMeasure
  refine tails_of_classes hX hab c (fun k ↦ hind _ ?_) ht
  intro v hv w hw hvw hadj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
  exact c.valid hadj (hv.trans hw.symm)

/-- **For $n$ almost everywhere measurable real random variables with values in $[a, b]$ almost
surely, in groups of at most $m$ variables such that any choice of at most one variable per group
gives independent variables, the average minus the average of the means is at least $t \ge 0$ with
probability at most $\exp(-2(n/m)t^2/(b - a)^2)$, and at least $t$ in absolute value with
probability at most twice this.** Let $(\Omega, P)$ be a measure space, $n, m \in \mathbb N$,
$X_1, \dots, X_n$ almost everywhere measurable real random variables with $a \le X_i \le b$ almost
surely, and $g$ a map from $\{1, \dots, n\}$ to a set of groups such that every group contains at
most $m$ indices and, for every set $S$ of indices in pairwise different groups, the variables
$X_i$, $i \in S$, are independent. Let $\bar X = \frac1n \sum_i X_i - \frac1n \sum_i \mathbb E X_i$
and $t \ge 0$. Then:

1. $P(\bar X \ge t) \le \exp(-2(n/m)t^2/(b - a)^2)$;
2. $P(|\bar X| \ge t) \le 2\exp(-2(n/m)t^2/(b - a)^2)$.

A quotient by $0$ is read as $0$; in particular $\bar X = 0$ for $n = 0$. When the exponent is $0$,
the bound of item 1 is $1$ and that of item 2 is $2$.

Source: derived here, except that the case $m = 1$ (independent variables) is F. Bach, *Learning
Theory from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated for
$Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read;
unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified), for
the first item; F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1,
Corollary 1.1 (stated for $Z_i \in [0, 1]$) and the first bullet after it (the range $[a, b]$) (not
read; unverified), for the second item. For the values at the coordinates of a product measure of a
measurable function with values in $[a, b]$, this case of the second item is also W. Hoeffding,
"Probability inequalities for sums of bounded random variables", J. Amer. Statist. Assoc. 58 (1963);
numbering of the preprint, Institute of Statistics Mimeo Series No. 326, University of North
Carolina at Chapel Hill (1962), Theorem 2, inequality (2.10), which is stated there for the upper
tail of a sum of independent random variables with values in bounded intervals, together with the
remark at (1.4) that the two-sided bound follows (not read; unverified); the form for the
coordinates of a product measure is derived here. Background: S. Janson, *Large deviations for sums
of partly dependent random variables*, Random Structures & Algorithms 24 (2004), 234–248 (not read;
unverified). -/
theorem measureReal_avg_sub_ge_le_of_groups {n m : ℕ} {Γ : Type*} [DecidableEq Γ]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (g : Fin n → Γ)
    (hg : ∀ γ, (Finset.univ.filter fun i ↦ g i = γ).card ≤ m)
    (hind : ∀ S : Finset (Fin n), Set.InjOn g S → iIndepFun (fun i : S ↦ X i) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (1 / n : ℝ) * ∑ i, X i ω - (1 / n : ℝ) * ∑ i, μ[X i]} ≤
        exp (-2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2) ∧
    μ.real {ω | t ≤ |(1 / n : ℝ) * ∑ i, X i ω - (1 / n : ℝ) * ∑ i, μ[X i]|} ≤
        2 * exp (-2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2) := by
  classical
  have hP : IsProbabilityMeasure μ := (hind ∅ (by simp)).isProbabilityMeasure
  -- The rank of a variable in its group.
  set r : Fin n → ℕ := fun i ↦ (Finset.univ.filter fun i' ↦ g i' = g i ∧ i' < i).card with hr
  have hrm : ∀ i, r i < m := by
    intro i
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hg (g i))
    refine (Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨i, by simp, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hlt : ∀ i i', g i = g i' → i < i' → r i < r i' := by
    intro i i' hg' hii'
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨i, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hg', hx.2.trans hii'⟩
    · simp [hg', hii']
    · simp
  have hrinj : ∀ i i', g i = g i' → r i = r i' → i = i' := by
    intro i i' hg' hri
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd hri (hlt i i' hg' h).ne
    · exact h
    · exact absurd hri.symm (hlt i' i hg'.symm h).ne
  refine avg_of_sum ht fun s hs ↦ ?_
  have h := tails_of_classes (a := fun _ ↦ a) (b := fun _ ↦ b) hX hab
    (fun i ↦ (⟨r i, hrm i⟩ : Fin m)) (fun k ↦ hind _ ?_) hs
  · simpa only [Fintype.card_fin] using h
  intro i hi i' hi' hgi
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
  exact hrinj i i' hgi (congrArg Fin.val (hi.trans hi'.symm))

/-- **For independent measurable random variables $\xi_0, \xi_1, \dots$ and $n$ real random
variables $X_i = f_i(\xi_i, \dots, \xi_{i+m-1})$ with measurable $f_i$ and values in $[a, b]$ almost
surely, the average minus the average of the means is at least $t \ge 0$ with probability at most
$\exp(-2(n/m)t^2/(b - a)^2)$, and at least $t$ in absolute value with probability at most twice
this.** Let $(\Omega, P)$ be a measure space, $\xi_0, \xi_1, \dots$ independent measurable random
variables with values in a measurable space $E$, $n, m \in \mathbb N$, and for $0 \le i < n$ let
$f_i : E^m \to \mathbb R$ be measurable and $X_i = f_i(\xi_i, \dots, \xi_{i+m-1})$, with
$a \le X_i \le b$ almost surely. Let $\bar X = \frac1n \sum_i X_i - \frac1n \sum_i \mathbb E X_i$
and $t \ge 0$. Then:

1. $P(\bar X \ge t) \le \exp(-2(n/m)t^2/(b - a)^2)$;
2. $P(|\bar X| \ge t) \le 2\exp(-2(n/m)t^2/(b - a)^2)$.

A quotient by $0$ is read as $0$; in particular $\bar X = 0$ for $n = 0$. When the exponent is $0$,
the bound of item 1 is $1$ and that of item 2 is $2$.

Source: derived here, except that the case $m = 1$ (independent variables $f_i(\xi_i)$) is F. Bach,
*Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated
for $Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read;
unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified), for
the first item; F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1,
Corollary 1.1 (stated for $Z_i \in [0, 1]$) and the first bullet after it (the range $[a, b]$) (not
read; unverified), for the second item. For the values at the coordinates of a product measure of a
measurable function with values in $[a, b]$, this case of the second item is also W. Hoeffding,
"Probability inequalities for sums of bounded random variables", J. Amer. Statist. Assoc. 58 (1963);
numbering of the preprint, Institute of Statistics Mimeo Series No. 326, University of North
Carolina at Chapel Hill (1962), Theorem 2, inequality (2.10), which is stated there for the upper
tail of a sum of independent random variables with values in bounded intervals, together with the
remark at (1.4) that the two-sided bound follows (not read; unverified); the form for the
coordinates of a product measure is derived here. Background: S. Janson, *Large deviations for sums
of partly dependent random variables*, Random Structures & Algorithms 24 (2004), 234–248 (not read;
unverified). -/
theorem measureReal_avg_sub_ge_le_of_windows {E : Type*} [MeasurableSpace E] {n m : ℕ}
    {ξ : ℕ → Ω → E} (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ μ)
    {f : Fin n → (Fin m → E) → ℝ} (hf : ∀ i, Measurable (f i)) {a b : ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, f i (fun k ↦ ξ (i + k) ω) ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (1 / n : ℝ) * ∑ i, f i (fun k ↦ ξ (i + k) ω) -
        (1 / n : ℝ) * ∑ i, μ[fun ω ↦ f i (fun k ↦ ξ (i + k) ω)]} ≤
        exp (-2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2) ∧
    μ.real {ω | t ≤ |(1 / n : ℝ) * ∑ i, f i (fun k ↦ ξ (i + k) ω) -
        (1 / n : ℝ) * ∑ i, μ[fun ω ↦ f i (fun k ↦ ξ (i + k) ω)]|} ≤
        2 * exp (-2 * ((n : ℝ) / m) * t ^ 2 / (b - a) ^ 2) := by
  classical
  have hP : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, div_zero, mul_zero, zero_mul, zero_div, exp_zero, mul_one]
    exact ⟨measureReal_le_one, measureReal_le_one.trans (by norm_num)⟩
  have hXm : ∀ i : Fin n, Measurable fun ω ↦ f i (fun k ↦ ξ (i + k) ω) := fun i ↦
    (hf i).comp (Measurable.of_eval fun k ↦ hξ _)
  refine avg_of_sum ht fun s hs ↦ ?_
  refine tails_of_classes (a := fun _ ↦ a) (b := fun _ ↦ b)
    (X := fun i ω ↦ f i (fun k ↦ ξ (i + k) ω)) (fun i ↦ (hXm i).aemeasurable) hab
    (fun i ↦ (⟨i % m, Nat.mod_lt _ hm⟩ : Fin m)) (fun r ↦ ?_) hs |>.imp
    (fun h ↦ by simpa only [Fintype.card_fin] using h)
    (fun h ↦ by simpa only [Fintype.card_fin] using h)
  set S := Finset.univ.filter fun i : Fin n ↦ (⟨i % m, Nat.mod_lt _ hm⟩ : Fin m) = r
  -- The windows of the indices of one class are disjoint.
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun i : S ↦ {l : ℕ | ((i : Fin n) : ℕ) ≤ l ∧ l < (i : Fin n) + m})) := by
    intro i i' hii'
    have hmod : ((i : Fin n) : ℕ) % m = ((i' : Fin n) : ℕ) % m := by
      have h1 := (Finset.mem_filter.1 i.2).2
      have h2 := (Finset.mem_filter.1 i'.2).2
      exact congrArg Fin.val (h1.trans h2.symm)
    have hne : ((i : Fin n) : ℕ) ≠ ((i' : Fin n) : ℕ) := fun h ↦
      hii' (Subtype.ext (Fin.ext h))
    rw [Function.onFun, Set.disjoint_left]
    rintro l ⟨hl1, hl2⟩ ⟨hl3, hl4⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have hdvd : m ∣ ((i' : Fin n) : ℕ) - (i : Fin n) := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
        |> Nat.dvd_of_mod_eq_zero
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : m ∣ ((i : Fin n) : ℕ) - (i' : Fin n) := Nat.sub_mod_eq_zero_of_mod_eq hmod
        |> Nat.dvd_of_mod_eq_zero
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hblocks := CDIS.iIndep_biSup_of_pairwise_disjoint (P := μ)
    (m := fun l ↦ MeasurableSpace.comap (ξ l) inferInstance) (fun l ↦ (hξ l).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) hdisj
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hblocks fun i ↦ ?_
  calc MeasurableSpace.comap (fun ω ↦ f i (fun k ↦ ξ ((i : Fin n) + k) ω)) inferInstance
      = MeasurableSpace.comap (fun ω (k : Fin m) ↦ ξ ((i : Fin n) + k) ω)
          (MeasurableSpace.comap (f i) inferInstance) := MeasurableSpace.comap_comp.symm
    _ ≤ MeasurableSpace.comap (fun ω (k : Fin m) ↦ ξ ((i : Fin n) + k) ω) MeasurableSpace.pi :=
        MeasurableSpace.comap_mono (hf i).comap_le
    _ = ⨆ k : Fin m, MeasurableSpace.comap (ξ ((i : Fin n) + k)) inferInstance := by
        rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        simp_rw [MeasurableSpace.comap_comp]
        rfl
    _ ≤ _ := iSup_le fun k ↦ le_iSup₂ (f := fun l (_ : l ∈ {l : ℕ | ((i : Fin n) : ℕ) ≤ l ∧
        l < (i : Fin n) + m}) ↦ MeasurableSpace.comap (ξ l) inferInstance)
        (((i : Fin n) : ℕ) + k) ⟨by omega, by omega⟩

end MathlibExt.Probability.HoeffdingPartlyDependent
