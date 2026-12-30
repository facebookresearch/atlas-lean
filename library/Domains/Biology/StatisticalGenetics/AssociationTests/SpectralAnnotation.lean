/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral meta-scores for variant annotations

A binary class gives a between-class covariance of rank at most one. Scores in the same
block may remain dependent given the class. Only covariances across blocks are used to
recover the between-class matrix, including its diagonal and the signs of its entries.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)

namespace Domains.Biology.StatisticalGenetics.SpectralAnnotation

variable {ι B : Type*}

/-- The log-magnitude equations on pairs from distinct blocks. In the identification
theorem each of the covariances in these equations is nonzero. -/
def logSystem (b : ι → B) (Q : Matrix ι ι ℝ) (t : ι → ℝ) : Prop :=
  ∀ i j, b i ≠ b j → Real.log |Q i j| = t i + t j

/-- Three scores in distinct blocks recover the first log magnitude from the three
between-block covariances. -/
theorem logSystem.triangle {b : ι → B} {Q : Matrix ι ι ℝ} {t : ι → ℝ}
    (ht : logSystem b Q t) {i j k : ι} (ij : b i ≠ b j) (ik : b i ≠ b k) (jk : b j ≠ b k) :
    t i = (Real.log |Q i j| + Real.log |Q i k| - Real.log |Q j k|) / 2 := by
  rw [ht i j ij, ht i k ik, ht j k jk]
  ring

/-- With two blocks a common shift in one block and its negative in the other leave the
log equations unchanged. On a nonempty index set any nonzero shift changes the solution. -/
theorem logSystem.two_blocks [Nonempty ι] {b : ι → Bool} {Q : Matrix ι ι ℝ} {t : ι → ℝ}
    (ht : logSystem b Q t) {c : ℝ} (hc : c ≠ 0) :
    let s := fun i ↦ if b i then t i + c else t i - c
    s ≠ t ∧ logSystem b Q s := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have e := congrFun h i
    cases hbi : b i <;> simp [hbi, hc] at e
  · intro i j h
    rw [ht _ _ h]
    cases hi : b i <;> cases hj : b j <;> simp_all

private lemma outside [Fintype B] {b : ι → B} (onto : Function.Surjective b)
    (hB : 3 ≤ Fintype.card B) (i j : ι) : ∃ k, b i ≠ b k ∧ b j ≠ b k := by
  classical
  have h : ({b i, b j} : Finset B).card < (univ : Finset B).card := by
    have le := card_insert_le (b i) {b j}
    rw [card_singleton] at le
    rw [card_univ]
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨k, rfl⟩ := onto c
  exact ⟨k, fun e ↦ hc (by simp [e]), fun e ↦ hc (by simp [e])⟩

/-- **Blockwise identification.** Suppose at least three blocks are represented and the
entries of `Q` between distinct blocks equal $a u_i u_j \ne 0$ with $a>0$. Then `u` is
nonzero and the log system has a unique solution. Every entry of $R=a u u^{\mathsf T}$ has magnitude
$\exp(t_i+t_j)$. For any pair, even in the same block or on the diagonal, there is a score
outside both blocks. Every such score `h` gives the signed value $Q_{ih} Q_{jh}/\exp(2t_h)$.

Source: I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, *A spectral approach integrating
functional genomic annotations for coding and noncoding variants*, Nature Genetics 48:214–220
(2016), Methods, Lemma 1, <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313
(not read; unverified). The signed recovery formula is derived here. -/
theorem identify [Fintype B] {b : ι → B} (onto : Function.Surjective b) (hB : 3 ≤ Fintype.card B)
    {Q : Matrix ι ι ℝ} {a : ℝ} (ha : 0 < a) {u : ι → ℝ}
    (cross : ∀ i j, b i ≠ b j → Q i j = a * (u i * u j))
    (hne : ∀ i j, b i ≠ b j → Q i j ≠ 0) :
    u ≠ 0 ∧ (∃! t, logSystem b Q t) ∧
    ∀ t, logSystem b Q t → ∀ i j,
      |a * (u i * u j)| = Real.exp (t i + t j) ∧
      (∃ h, b i ≠ b h ∧ b j ≠ b h) ∧
      ∀ h, b i ≠ b h → b j ≠ b h →
        a * (u i * u j) = Q i h * Q j h / Real.exp (2 * t h) := by
  have nz (i : ι) : u i ≠ 0 := by
    obtain ⟨j, hij, _⟩ := outside onto hB i i
    intro e
    exact hne i j hij (by rw [cross i j hij, e, zero_mul, mul_zero])
  let t := fun i ↦ Real.log a / 2 + Real.log |u i|
  have pair (i j) : Real.log |a * (u i * u j)| = t i + t j := by
    simp only [t, Real.log_abs, Real.log_mul ha.ne' (mul_ne_zero (nz i) (nz j)),
      Real.log_mul (nz i) (nz j)]
    ring
  have ht : logSystem b Q t := fun i j e ↦ by rw [cross i j e, pair]
  have unique (s) (hs : logSystem b Q s) : s = t := by
    funext i
    obtain ⟨j, ij, _⟩ := outside onto hB i i
    obtain ⟨k, ik, jk⟩ := outside onto hB i j
    exact (hs.triangle ij ik jk).trans (ht.triangle ij ik jk).symm
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
  obtain ⟨i, _⟩ := onto c
  have hu : u ≠ 0 := fun e ↦ nz i (congrFun e i)
  refine ⟨hu, ⟨t, ht, unique⟩, fun s hs ↦ ?_⟩
  rw [unique s hs]
  have mag (i j) : |a * (u i * u j)| = Real.exp (t i + t j) := by
    rw [← pair, Real.exp_log (abs_pos.mpr (mul_ne_zero ha.ne' (mul_ne_zero (nz i) (nz j))))]
  intro i j
  refine ⟨mag i j, outside onto hB i j, fun h ih jh ↦ ?_⟩
  rw [two_mul, ← mag, abs_of_nonneg (mul_nonneg ha.le (mul_self_nonneg _)), cross _ _ ih,
    cross _ _ jh, eq_div_iff (mul_ne_zero ha.ne' (mul_ne_zero (nz h) (nz h)))]
  ring

variable [Fintype ι]

/-- **Rank and direction of the between-class term.** For a positive multiplier `a` and
nonzero mean vector `u`, $a u u^{\mathsf T}$ has rank one. Its positive eigenvalue is
$a\sum_i u_i^2$ with eigenvector `u`. Every real eigenvalue is bounded by this one, and
every eigenvector at the maximum is proportional to `u`. -/
theorem leading {a : ℝ} (ha : 0 < a) {u : ι → ℝ} (hu : u ≠ 0) :
    let R := a • vecMulVec u u
    let l := a * (u ⬝ᵥ u)
    R.rank = 1 ∧ 0 < l ∧ R *ᵥ u = l • u ∧
    ∀ (v : ι → ℝ) (r : ℝ), v ≠ 0 → R *ᵥ v = r • v →
      r ≤ l ∧ (r = l → ∃ c : ℝ, v = c • u) := by
  intro R l
  have pos : 0 < l := mul_pos ha (by simpa using (dotProduct_self_star_pos_iff.mpr hu))
  have act (v : ι → ℝ) : R *ᵥ v = (a * (u ⬝ᵥ v)) • u := by
    rw [show R = a • vecMulVec u u from rfl, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      mul_smul]
  have rk : R.rank ≤ 1 := by
    unfold R
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  have nr : 0 < R.rank := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨R *ᵥ u, u, rfl⟩, fun h ↦ ?_⟩
    exact smul_ne_zero pos.ne' hu ((act u).symm.trans (congrArg Subtype.val h))
  refine ⟨le_antisymm rk nr, pos, act u, fun v r hv he ↦ ?_⟩
  by_cases hr : r = 0
  · exact ⟨hr ▸ pos.le, fun e ↦ (pos.ne (hr.symm.trans e)).elim⟩
  have prop : ∃ c : ℝ, v = c • u := by
    refine ⟨r⁻¹ * (a * (u ⬝ᵥ v)), ?_⟩
    rw [mul_smul, ← act, he, inv_smul_smul₀ hr]
  refine ⟨le_of_eq (smul_left_injective ℝ hv ?_), fun _ ↦ prop⟩
  change r • v = l • v
  rw [← he]
  obtain ⟨c, rfl⟩ := prop
  rw [mulVec_smul, act, smul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {C : Set Ω} {Z : ι → Ω → ℝ}

-- Total expectation for the status event and its complement, with both classes present.
private lemma split_mean (hC : MeasurableSet C) (hp : P.real C ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    P.real C * (∫ ω, X ω ∂P[|C]) + (1 - P.real C) * (∫ ω, X ω ∂P[|Cᶜ]) = ∫ ω, X ω ∂P := by
  have part (S : Set Ω) (h : P.real S ≠ 0) :
      P.real S * (∫ ω, X ω ∂P[|S]) = ∫ ω in S, X ω ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← measureReal_def, mul_inv_cancel_left₀ h]
  have hq : 0 < P.real Cᶜ := by rw [probReal_compl_eq_one_sub hC]; exact sub_pos.mpr hp.2
  rw [← probReal_compl_eq_one_sub hC, part C hp.1.ne', part Cᶜ hq.ne', integral_add_compl hC hX]

/-- **Two-class annotation covariance.** For one row of standardized annotation scores,
`C` denotes functional status one. Both classes have positive probability. Write `p` for
its probability, `u` for the class-zero means and `v` for the class-one means. Each marginal
is the two-class mixture. The means satisfy $v=-(1-p)u/p$ and $v-u=-u/p$. The covariance
has unit diagonal and is the weighted sum of the two conditional covariances plus
$R=(1-p)u u^{\mathsf T}/p$. The within-class term is positive semidefinite, with trace equal
to the sum of the class-weighted variances. Whenever a pair of scores is independent in
each class, its covariance is just the corresponding entry of `R`. Under conditional
independence this holds for every distinct pair. Under the block assumption it holds
across blocks. These population identities apply to each row of an iid sample and need no
independence across rows.

Source: I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, *A spectral approach integrating
functional genomic annotations for coding and noncoding variants*, Nature Genetics 48:214–220
(2016), Methods, Eqs. (1)–(5), <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313
(not read; unverified). -/
theorem decomposition (hC : MeasurableSet C) (hp : P.real C ∈ Set.Ioo (0 : ℝ) 1)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hc : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    (hv : ∀ i, Var[Z i; P] = 1) :
    let p := P.real C
    let u := fun i ↦ ∫ ω, Z i ω ∂P[|Cᶜ]
    let v := fun i ↦ ∫ ω, Z i ω ∂P[|C]
    let Q := covMatrix P Z
    let R := ((1 - p) / p) • vecMulVec u u
    (∀ i (D : Set ℝ), P (Z i ⁻¹' D) =
      P[Z i ⁻¹' D | C] * P C + P[Z i ⁻¹' D | Cᶜ] * P Cᶜ) ∧
    (∀ i, v i = -((1 - p) / p) * u i ∧ v i - u i = -(1 / p) * u i) ∧
    (∀ i, Q i i = 1) ∧
    Q = p • covMatrix P[|C] Z + (1 - p) • covMatrix P[|Cᶜ] Z + R ∧
    (Q - R).PosSemidef ∧
    (Q - R).trace = ∑ i, (p * Var[Z i; P[|C]] + (1 - p) * Var[Z i; P[|Cᶜ]]) ∧
    ∀ i j, IndepFun (Z i) (Z j) P[|C] → IndepFun (Z i) (Z j) P[|Cᶜ] → Q i j = R i j := by
  intro p u v Q R
  have hp0 : 0 < p := hp.1
  have hq0 : 0 < P.real Cᶜ := by rw [probReal_compl_eq_one_sub hC]; exact sub_pos.mpr hp.2
  have a : P C ≠ 0 := (ENNReal.toReal_ne_zero.mp hp0.ne').1
  have b : P Cᶜ ≠ 0 := (ENNReal.toReal_ne_zero.mp hq0.ne').1
  have := cond_isProbabilityMeasure a
  have := cond_isProbabilityMeasure b
  have h₁ (i) : MemLp (Z i) 2 P[|C] :=
    ((hZ i).restrict C).smul_measure (ENNReal.inv_ne_top.mpr a)
  have h₀ (i) : MemLp (Z i) 2 P[|Cᶜ] :=
    ((hZ i).restrict Cᶜ).smul_measure (ENNReal.inv_ne_top.mpr b)
  have means (i) : v i = -((1 - p) / p) * u i ∧ v i - u i = -(1 / p) * u i := by
    have h : p * v i + (1 - p) * u i = 0 :=
      (split_mean hC hp ((hZ i).integrable (by norm_num))).trans (hc i)
    constructor <;> field_simp <;> linarith only [h]
  have eq : Q = p • covMatrix P[|C] Z + (1 - p) • covMatrix P[|Cᶜ] Z + R := by
    ext i j
    simp only [Q, covMatrix, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, R,
      vecMulVec_apply]
    rw [covariance_eq_sub (hZ i) (hZ j), covariance_eq_sub (h₁ i) (h₁ j),
      covariance_eq_sub (h₀ i) (h₀ j), hc, hc, ← split_mean hC hp ((hZ i).integrable_mul (hZ j))]
    change p * _ + (1 - p) * _ - 0 * 0 = p * (_ - v i * v j) +
      (1 - p) * (_ - u i * u j) + (1 - p) / p * (u i * u j)
    rw [(means i).1, (means j).1]
    field_simp
    ring
  refine ⟨fun _ _ ↦ (cond_add_cond_compl_eq hC P).symm, means, ?_, eq, ?_, ?_, ?_⟩
  · exact fun i ↦ (covariance_self (hZ i).aemeasurable).trans (hv i)
  · rw [eq, add_sub_cancel_right]
    exact ((posSemidef_covariance_matrix h₁).smul hp0.le).add
      ((posSemidef_covariance_matrix h₀).smul (sub_nonneg.mpr hp.2.le))
  · rw [eq, add_sub_cancel_right, Matrix.trace]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, covMatrix,
      of_apply, covariance_self (h₁ i).aemeasurable, covariance_self (h₀ i).aemeasurable]
  · intro i j hi hj
    rw [eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, covMatrix, of_apply,
      hi.covariance_eq_zero (h₁ i) (h₁ j), hj.covariance_eq_zero (h₀ i) (h₀ j), mul_zero, zero_add]

/-- Under the class-mean identity in `decomposition`, a leading eigenvector of the
nonzero between-class covariance orders annotations by absolute class separation, regardless
of the scale or orientation of the eigenvector. Here `u` and `v` are respectively the
class-zero and class-one means, and class one has probability `p` strictly between 0 and 1. -/
theorem weight_order {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {u v e : ι → ℝ} (hu : u ≠ 0)
    (sep : ∀ i, v i - u i = -(1 / p) * u i) (he : e ≠ 0)
    (eig : (((1 - p) / p) • vecMulVec u u) *ᵥ e = ((1 - p) / p * (u ⬝ᵥ u)) • e)
    (i j : ι) : |e i| < |e j| ↔ |v i - u i| < |v j - u j| := by
  have ha := div_pos (sub_pos.mpr hp.2) hp.1
  obtain ⟨c, rfl⟩ := ((leading ha hu).2.2.2 e _ he eig).2 rfl
  have hc : c ≠ 0 := fun h ↦ he (by rw [h, zero_smul])
  have hd : -(1 / p) ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero hp.1.ne')
  simp only [Pi.smul_apply, smul_eq_mul, sep, abs_mul,
    mul_lt_mul_iff_right₀ (abs_pos.mpr hc), mul_lt_mul_iff_right₀ (abs_pos.mpr hd)]

/-- **Rank-one covariance identification of annotation accuracies.** Let `Z` be a row of
centered, unit-variance scores. In both classes of a binary status `C`, each of positive
probability, scores from different blocks are independent. Suppose at least three blocks
are represented and every cross-block covariance is nonzero. Then the between-class
covariance `R` has rank one. There is a unique solution of the log-magnitude equations
on the cross-block entries of the population covariance `Q`. It determines every magnitude
of `R`; the signed entries, including the diagonal and within-block terms, follow using
only cross-block covariances and that solution. No within-block independence is required.

Source: I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, *A spectral approach integrating
functional genomic annotations for coding and noncoding variants*, Nature Genetics 48:214–220
(2016), Methods, Eqs. (1)–(5), Lemma 1 and the meta-predictor definition,
<https://doi.org/10.1038/ng.3477>, PMCID PMC4731313 (not read; unverified). -/
theorem blockwise [Fintype B] {b : ι → B} (onto : Function.Surjective b)
    (hB : 3 ≤ Fintype.card B) (hC : MeasurableSet C) (hp : P.real C ∈ Set.Ioo (0 : ℝ) 1)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hc : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    (hv : ∀ i, Var[Z i; P] = 1)
    (hind : ∀ i j, b i ≠ b j → IndepFun (Z i) (Z j) P[|C] ∧ IndepFun (Z i) (Z j) P[|Cᶜ])
    (hne : ∀ i j, b i ≠ b j → covMatrix P Z i j ≠ 0) :
    let u := fun i ↦ ∫ ω, Z i ω ∂P[|Cᶜ]
    let Q := covMatrix P Z
    let R := ((1 - P.real C) / P.real C) • vecMulVec u u
    R.rank = 1 ∧ (∃! t, logSystem b Q t) ∧
    ∀ t, logSystem b Q t → ∀ i j, |R i j| = Real.exp (t i + t j) ∧
      (∃ h, b i ≠ b h ∧ b j ≠ b h) ∧
      ∀ h, b i ≠ b h → b j ≠ b h → R i j = Q i h * Q j h / Real.exp (2 * t h) := by
  intro u Q R
  have ha := div_pos (sub_pos.mpr hp.2) hp.1
  obtain ⟨_, _, _, _, _, _, pair⟩ := decomposition hC hp hZ hc hv
  have cross (i j) (h : b i ≠ b j) : Q i j = R i j :=
    pair i j (hind i j h).1 (hind i j h).2
  obtain ⟨hu, result⟩ := identify (u := u) onto hB ha cross hne
  exact ⟨(leading ha hu).1, result⟩

/-- Squared residuals of the log-magnitude equations, summed over ordered pairs of scores
from different blocks. Only nonzero cross-block entries are used in `IsEigenScore`. -/
def logLoss (b : ι → B) (Q : Matrix ι ι ℝ) (t : ι → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j with b i ≠ b j, (Real.log |Q i j| - (t i + t j)) ^ 2

/-- An Eigen score for the rows of a data matrix `X`. For supplied sample covariance `Q`,
fit log magnitudes by least squares between blocks. The supplied positive semidefinite
rank-one estimate `R` has those fitted magnitudes. Take a leading eigenvector
`e` of `R` and form the score of row `i` as $\sum_j X_{ij} e_j$. The convention does not
fix the sign or scale of the eigenvector, or assert exact recovery from noisy samples.

Source: I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, *A spectral approach integrating
functional genomic annotations for coding and noncoding variants*, Nature Genetics 48:214–220
(2016), Methods, meta-predictor definition, <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313
(not read; unverified). -/
def IsEigenScore {ρ : Type*} (b : ι → B) (X : Matrix ρ ι ℝ) (Q R : Matrix ι ι ℝ)
    (e : ι → ℝ) (s : ρ → ℝ) : Prop :=
  (∀ i j, b i ≠ b j → Q i j ≠ 0) ∧
  (∃ t, IsMinOn (logLoss b Q) Set.univ t ∧ ∀ i j, |R i j| = Real.exp (t i + t j)) ∧
  R.PosSemidef ∧ R.rank = 1 ∧ e ≠ 0 ∧
  (∃ l : ℝ, R *ᵥ e = l • e ∧ ∀ (v : ι → ℝ) (r : ℝ), v ≠ 0 → R *ᵥ v = r • v → r ≤ l) ∧
  s = X *ᵥ e

/-- In the exact cross-block model with at least three represented blocks, positive
multiplier and nonzero cross-block entries, the mean direction gives an Eigen score for any
matrix of observations. The between-class matrix attains zero log residual. -/
theorem eigenScore_exact [Fintype B] {b : ι → B} (onto : Function.Surjective b)
    (hB : 3 ≤ Fintype.card B) {Q : Matrix ι ι ℝ} {a : ℝ} (ha : 0 < a) {u : ι → ℝ}
    (cross : ∀ i j, b i ≠ b j → Q i j = a * (u i * u j))
    (hne : ∀ i j, b i ≠ b j → Q i j ≠ 0) {ρ : Type*} (X : Matrix ρ ι ℝ) :
    IsEigenScore b X Q (a • vecMulVec u u) u (fun i ↦ ∑ j, X i j * u j) := by
  classical
  obtain ⟨hu, ⟨t, ht, _⟩, recov⟩ := identify onto hB ha cross hne
  obtain ⟨rk, _, he, hmax⟩ := leading ha hu
  refine ⟨hne, ⟨t, ?_, fun i j ↦ (recov t ht i j).1⟩, ?_, rk, hu,
    ⟨_, he, fun v r hv h ↦ (hmax v r hv h).1⟩, rfl⟩
  · have hz : logLoss b Q t = 0 := by
      refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ ?_
      rw [ht i j (mem_filter.mp hj).2, sub_self, zero_pow (by decide : 2 ≠ 0)]
    refine isMinOn_iff.mpr fun s _ ↦ ?_
    rw [hz]
    exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  · simpa only [star_trivial] using (posSemidef_vecMulVec_self_star u).smul ha.le

/-- **Eigen-PC approximation.** Write $R=a u u^{\mathsf T}$ with $a>0$ and $u\ne 0$. Suppose
$Q-R$ is positive semidefinite, as for the within-class term in `decomposition`. In any unit
direction the difference of the quadratic forms is at most $\operatorname{tr}(Q-R)$, the total
within-class variance in that model. For a unit principal component `e` maximizing the Rayleigh
quotient of `Q`, the same trace bounds $a$ times the squared length of the component of `u`
perpendicular to `e`. This gives a sign-independent error bound, derived here. -/
theorem eigenPC_bound {Q : Matrix ι ι ℝ} {a : ℝ} (ha : 0 < a) {u e : ι → ℝ}
    (hu : u ≠ 0) (hb : (Q - a • vecMulVec u u).PosSemidef) (he : e ⬝ᵥ e = 1)
    (top : IsMaxOn (fun w ↦ (w ⬝ᵥ (Q *ᵥ w)) / (w ⬝ᵥ w)) {w | w ≠ 0} e) :
    let D := Q - a • vecMulVec u u
    (∀ w : ι → ℝ, w ⬝ᵥ w = 1 → w ⬝ᵥ (D *ᵥ w) ∈ Set.Icc 0 D.trace) ∧
      a * (u ⬝ᵥ u - (u ⬝ᵥ e) ^ 2) ∈ Set.Icc 0 D.trace := by
  classical
  intro D
  have estimate (w : ι → ℝ) (hw : w ⬝ᵥ w = 1) : w ⬝ᵥ (D *ᵥ w) ∈ Set.Icc 0 D.trace := by
    refine ⟨by simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg w, ?_⟩
    let P := (1 : Matrix ι ι ℝ) - vecMulVec w w
    have proj : Pᴴ * P = P := by
      unfold P
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_trivial,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, vecMulVec_mul_vecMulVec,
        hw, one_smul, sub_self, sub_zero]
    have tr : 0 ≤ (P * D * Pᴴ).trace := (hb.mul_mul_conjTranspose_same P).trace_nonneg
    rw [trace_mul_cycle, proj, trace_mul_comm] at tr
    unfold P at tr
    rw [Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, trace_sub, trace_vecMulVec,
      dotProduct_comm, sub_nonneg] at tr
    exact tr
  refine ⟨estimate, mul_nonneg ha.le (sub_nonneg.mpr ?_), ?_⟩
  · have cs : (u ⬝ᵥ e) ^ 2 ≤ (u ⬝ᵥ u) * (e ⬝ᵥ e) := by
      simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ u e
    rwa [he, mul_one] at cs
  have pos : 0 < u ⬝ᵥ u := by simpa using (dotProduct_self_star_pos_iff.mpr hu)
  have htop := isMaxOn_iff.mp top u hu
  rw [he, div_one, div_le_iff₀ pos] at htop
  have form (w : ι → ℝ) : w ⬝ᵥ (D *ᵥ w) = w ⬝ᵥ (Q *ᵥ w) - a * (u ⬝ᵥ w) ^ 2 := by
    unfold D
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm w u, sq]
  have low : 0 ≤ u ⬝ᵥ (D *ᵥ u) := by simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg u
  have high := (estimate e he).2
  rw [form] at low high
  have lower : a * (u ⬝ᵥ u) ≤ e ⬝ᵥ (Q *ᵥ e) := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [htop, low]
  linarith only [lower, high]

end Domains.Biology.StatisticalGenetics.SpectralAnnotation
