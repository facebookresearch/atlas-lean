/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Calculus.QuadraticExpansionAtMaximum
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Statistics.CovarianceMatrix
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimating a spatial allele-frequency covariance from diploid genotypes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace SpatialAncestry

noncomputable section

/-- Half the observed diploid allele count, taking values `0`, `1/2`, or `1`.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720, equation (12). -/
abbrev halfDose (x : Fin 3) : ℝ := (x.val : ℝ) / 2

/-- The second factorial moment observation `(x²-x)/2` for a diploid count `x ∈ {0,1,2}`.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720, equation (13). -/
abbrev factorialDose (x : Fin 3) : ℝ := ((x.val : ℝ) ^ 2 - x.val) / 2

/-- For a column of diploid genotypes taking values in `{0,1,2}`, the estimated allele frequency
is the average half-dosage. The empty-column convention is zero.

Sources:
- A. Bhaskar, A. Javanmard, T. A. Courtade and D. Tse, Bioinformatics 33 (2017), 879–885,
  doi:10.1093/bioinformatics/btw720, Supplementary Theorem 1, equation (11). -/
def alleleMean {n : ℕ} (x : Fin n → Fin 3) : ℝ := 𝔼 i, halfDose (x i)

/-- For a genotype column at each locus and individuals `i,j`, average the product of their
half-dosages centered by the column's estimated allele frequency. An empty average is zero.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720,
  Supplementary Theorem 1, equation (12). -/
def pairEstimate {n p : ℕ} (x : Fin p → Fin n → Fin 3) (i j : Fin n) : ℝ :=
  𝔼 l, (halfDose (x l i) - alleleMean (x l)) * (halfDose (x l j) - alleleMean (x l))

/-- For diploid counts `x` at each individual and locus, estimate the common zero-lag covariance
by averaging over loci the difference between the within-locus average of `(x²-x)/2` and the
squared estimated allele frequency. An empty average is zero.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720,
  Supplementary Theorem 1, equation (13). -/
def originEstimate {n p : ℕ} (x : Fin p → Fin n → Fin 3) : ℝ :=
  𝔼 l, ((𝔼 i, factorialDose (x l i)) - alleleMean (x l) ^ 2)

private abbrev MomentIndex (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

private def raw {n : ℕ} (a : MomentIndex n) (x : Fin n → Fin 3) : ℝ :=
  a.elim (fun ij ↦ halfDose (x ij.1) * halfDose (x ij.2)) (fun i ↦ factorialDose (x i))

private lemma raw_mem {n : ℕ} (a : MomentIndex n) (x : Fin n → Fin 3) : raw a x ∈ Set.Icc 0 1 := by
  have hy (i : Fin n) : halfDose (x i) ∈ Set.Icc 0 1 := by
    obtain ⟨k, hk⟩ := x i
    interval_cases k <;> norm_num [halfDose, Set.mem_Icc]
  cases a with
  | inl ij => exact ⟨mul_nonneg (hy _).1 (hy _).1,
      (mul_le_of_le_one_right (hy _).1 (hy _).2).trans (hy _).2⟩
  | inr i =>
    change factorialDose (x i) ∈ Set.Icc 0 1
    obtain ⟨k, hk⟩ := x i
    interval_cases k <;> norm_num [factorialDose, Set.mem_Icc]

-- A common two-sided error bound for all raw second and factorial moments. Keeping the
-- two types of moment separate is important: squaring a single half-dose adds sampling noise.
private lemma raw_failure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hp : 0 < p) (hn : 0 < n)
    {X : Fin p → Ω → Fin n → Fin 3} (hX : iIndepFun X P) (hm : ∀ l, Measurable (X l)) :
    let t := Real.sqrt (2 * Real.log (n + 1) / p)
    let bad (a : MomentIndex n) := {ω | 5 / 4 * t ≤
      |(𝔼 l, raw a (X l ω)) - (𝔼 l, ∫ w, raw a (X l w) ∂P)|}
    P.real (⋃ a, bad a) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  intro t bad
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have ht : t ^ 2 = 2 * Real.log (n + 1) / p := Real.sq_sqrt (by positivity)
  have hpt : (p : ℝ) * t ^ 2 = 2 * Real.log (n + 1) := by rw [ht]; field_simp
  have htail (a : MomentIndex n) : P.real (bad a) ≤ 2 / ((n : ℝ) + 1) ^ 5 := by
    have hme : Measurable (raw a) := Measurable.of_discrete
    have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
      (hX.comp (fun _ ↦ raw a) (fun _ ↦ hme)) (fun l ↦ (hme.comp (hm l)).aemeasurable)
      (a := 0) (b := 1) (fun l ↦ ae_of_all _ fun ω ↦ raw_mem a (X l ω))
      (t := 5 / 4 * t) (by dsimp [t]; positivity)
    have he : -2 * (p : ℝ) * (5 / 4 * t) ^ 2 ≤ -5 * Real.log ((n : ℝ) + 1) := by
      nlinarith only [hpt, hlog]
    have hexp : Real.exp (-5 * Real.log ((n : ℝ) + 1)) = (((n : ℝ) + 1) ^ 5)⁻¹ := by
      rw [show -5 * Real.log ((n : ℝ) + 1) = -(5 * Real.log ((n : ℝ) + 1)) by ring,
        Real.exp_neg, show 5 * Real.log ((n : ℝ) + 1) = (5 : ℕ) * Real.log (n + 1) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN]
    have ha := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0 : ℝ) ≤ 2)
    rw [hexp] at ha
    have h' : P.real (bad a) ≤ 2 * Real.exp (-2 * (p : ℝ) * (5 / 4 * t) ^ 2) := by
      simpa only [bad, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul,
        one_div, inv_one, one_mul, mul_one, sub_zero, one_pow, div_one, Function.comp_apply] using h
    calc _ ≤ _ := h'
         _ ≤ 2 * (((n : ℝ) + 1) ^ 5)⁻¹ := ha
         _ = _ := (div_eq_mul_inv ..).symm
  calc P.real (⋃ a, bad a) ≤ ∑ a, P.real (bad a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : MomentIndex n, 2 / ((n : ℝ) + 1) ^ 5 := sum_le_sum fun a _ ↦ htail a
    _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      simp only [sum_const, card_univ, MomentIndex, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
      field_simp
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by positivity) 3,
        pow_nonneg (show (0 : ℝ) ≤ n by positivity) 4,
        pow_nonneg (show (0 : ℝ) ≤ n by positivity) 5]

private abbrev row {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) := 𝔼 j, A i j
private abbrev grand {n : ℕ} (A : Fin n → Fin n → ℝ) := 𝔼 i, row A i

private lemma avg_error {k : ℕ} [NeZero k] {f g : Fin k → ℝ} {s : ℝ}
    (h : ∀ i, |f i - g i| ≤ s) : |(𝔼 i, f i) - (𝔼 i, g i)| ≤ s := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ ↦ h i)

private lemma abs_inner_unit {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e u : E) (he : inner ℝ e e ≤ 1) : |inner ℝ e u| ≤ √(inner ℝ u u) := by
  rw [real_inner_self_eq_norm_sq] at he
  have hn : ‖e‖ ≤ 1 := by nlinarith [sq_nonneg (‖e‖ - 1), norm_nonneg e]
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]
  exact (abs_real_inner_le_norm e u).trans (mul_le_of_le_one_left (norm_nonneg u) hn)

private lemma covariance_row_bound {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosSemidef) (hd : ∀ i, K i i ≤ 1) (i : Fin n) : |row K i| ≤ √(grand K) := by
  let _ := K.toSeminormedAddCommGroup hK
  let _ := K.toInnerProductSpace hK
  let u : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  let e : Fin n → ℝ := Pi.single i 1
  have huu : inner ℝ u u = grand K := by
    change (K.mulVec u) ⬝ᵥ star u = _
    simp only [star_trivial, row, grand, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Matrix.mulVec, dotProduct, u, ← Finset.sum_mul, div_eq_mul_inv]
  have heu : inner ℝ e u = row K i := by
    change (K.mulVec u) ⬝ᵥ star e = _
    rw [star_trivial, show e = Pi.single i 1 from rfl, dotProduct_single_one]
    simp only [Matrix.mulVec, dotProduct, u, row, Fintype.expect_eq_sum_div_card,
      Fintype.card_fin, ← Finset.sum_mul, div_eq_mul_inv]
  have hee : inner ℝ e e = K i i := by
    change (K.mulVec e) ⬝ᵥ star e = _
    simp only [star_trivial, e, dotProduct_single_one, Matrix.mulVec]
  rw [← heu, ← huu]
  exact @abs_inner_unit _ (K.toSeminormedAddCommGroup hK) (K.toInnerProductSpace hK)
    e u (hee.trans_le (hd i))

private def products {n p : ℕ} (x : Fin p → Fin n → Fin 3) (i j : Fin n) :=
  𝔼 l, halfDose (x l i) * halfDose (x l j)

private lemma estimator_forms {n p : ℕ} (x : Fin p → Fin n → Fin 3) :
    (∀ i j, pairEstimate x i j = products x i j - row (products x) i - row (products x) j +
      grand (products x)) ∧
    originEstimate x = (𝔼 i, 𝔼 l, factorialDose (x l i)) - grand (products x) := by
  have hr (i : Fin n) : row (products x) i = 𝔼 l, halfDose (x l i) * alleleMean (x l) := by
    unfold row products
    rw [expect_comm]
    simp only [alleleMean, mul_expect]
  have hg : grand (products x) = 𝔼 l, alleleMean (x l) ^ 2 := by
    simp only [grand, hr]
    rw [expect_comm]
    simp only [← expect_mul, alleleMean, sq]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [pairEstimate, products, hr, hg, ← expect_sub_distrib, ← expect_add_distrib]
    apply expect_congr rfl
    intros
    ring
  · rw [originEstimate, expect_sub_distrib, expect_comm, hg]

-- Propagate componentwise raw-moment error through double centering. The rank-one average of
-- the covariance controls every row mean, even when the covariance matrix is singular.
private lemma propagate {n p : ℕ} [NeZero n] (x : Fin p → Fin n → Fin 3)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) {d m b s : ℝ}
    (hd : ∀ i, K i i = d) (hd' : d ≤ 1) (hb : |b| ≤ 1) (hs : 0 ≤ s)
    (hA : ∀ i j, |products x i j - (m + K i j + if i = j then b else 0)| ≤ s)
    (hB : ∀ i, |(𝔼 l, factorialDose (x l i)) - (m + d)| ≤ s) :
    (∀ i j, i ≠ j → |pairEstimate x i j - K i j| ≤ 4*s + 3*√(grand K) + 1/n) ∧
      |originEstimate x - d| ≤ 4*s + 3*√(grand K) + 1/n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr (i : Fin n) : |row (products x) i - (m + row K i + b/n)| ≤ s := by
    have he := avg_error (hA i)
    have hb' : (𝔼 j : Fin n, if i = j then b else 0) = b/n := by
      rw [Fintype.expect_eq_sum_div_card]; simp
    simpa only [expect_add_distrib, Fintype.expect_const, hb', row] using he
  have hg : |grand (products x) - (m + grand K + b/n)| ≤ s := by
    simpa only [grand, expect_add_distrib, Fintype.expect_const] using avg_error hr
  have hB' : |(𝔼 i, 𝔼 l, factorialDose (x l i)) - (m + d)| ≤ s := by
    simpa only [Fintype.expect_const] using avg_error hB
  have hc := covariance_row_bound K hK (fun i ↦ (hd i).trans_le hd')
  have hgc : |grand K| ≤ √(grand K) := (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun i _ ↦ hc i)
  have hbc : |b / (n : ℝ)| ≤ 1/n := by rw [abs_div, abs_of_pos hn]; gcongr
  have forms := estimator_forms x
  constructor
  · intro i j hij
    have h := hA i j
    simp only [hij, ite_false, add_zero] at h
    rw [forms.1, abs_le]
    have ri := abs_le.mp (hr i); have rj := abs_le.mp (hr j)
    have ci := abs_le.mp (hc i); have cj := abs_le.mp (hc j)
    have g := abs_le.mp hg; have c := abs_le.mp hgc; have b' := abs_le.mp hbc
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith
  · rw [forms.2, abs_le]
    have g := abs_le.mp hg; have c := abs_le.mp hgc; have b' := abs_le.mp hbc
    obtain ⟨h₁,h₂⟩ := abs_le.mp hB'
    constructor <;> linarith [Real.sqrt_nonneg (grand K)]

/-- **Simultaneous spatial covariance concentration.** For `n,p > 0`, let the measurable
columns of diploid genotypes be independent across loci. Let `μₗ` and `Kᵢⱼ = η(zᵢ-zⱼ)` be
moment parameters, with `K` positive semidefinite and `η(0) ≤ 1`. At locus `l`, assume
`E[XᵢXⱼ/4] = μₗ²+Kᵢⱼ+1ᵢ₌ⱼ bₗ` and `E[(Xᵢ²-Xᵢ)/2] = μₗ²+η(0)`, with `|bₗ| ≤ 1`.
These identities do not require a latent allele-frequency field. The allele-frequency mean and
covariance interpretation is given in `diploidCovarianceConcentration`. With
`κ = (∑ᵢⱼ Kᵢⱼ)/n` (the all-ones quadratic form normalized by `n`), simultaneously all distinct
pairs and the origin obey the bound `5√(2 log(n+1)/p) + 16√(κ/n) + 8/n`, except on a set of
probability at most `(n+1)⁻²`.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720,
  Supplementary Theorem 1, equations (11)–(15). The raw-moment proof is derived here. -/
theorem covarianceConcentration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (z : Fin n → ℝ × ℝ) (η : ℝ × ℝ → ℝ) (μ b : Fin p → ℝ)
    (X : Fin p → Ω → Fin n → Fin 3) (hm : ∀ l, Measurable (X l)) (hi : iIndepFun X P)
    (hk : (Matrix.of fun i j ↦ η (z i - z j)).PosSemidef) (hv : η 0 ≤ 1)
    (hb : ∀ l, |b l| ≤ 1)
    (hpair : ∀ l i j, (∫ w, halfDose (X l w i) * halfDose (X l w j) ∂P) =
      μ l ^ 2 + η (z i - z j) + if i = j then b l else 0)
    (hfac : ∀ l i, (∫ w, factorialDose (X l w i) ∂P) = μ l ^ 2 + η 0) :
    let κ := (∑ i, ∑ j, η (z i - z j)) / n
    let r := 5 * Real.sqrt (2 * Real.log (n + 1) / p) + 16 * Real.sqrt (κ / n) + 8 / n
    1 - 1 / ((n : ℝ) + 1) ^ 2 ≤ P.real {w |
      (∀ i j, i ≠ j → |pairEstimate (fun l ↦ X l w) i j - η (z i - z j)| ≤ r) ∧
      |originEstimate (fun l ↦ X l w) - η 0| ≤ r} := by
  intro κ r
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero p := ⟨hp.ne'⟩
  let K := Matrix.of fun i j ↦ η (z i - z j)
  let t := Real.sqrt (2 * Real.log (n + 1) / p)
  let s := 5 / 4 * t
  let bad (a : MomentIndex n) := {ω | s ≤
      |(𝔼 l, raw a (X l ω)) - (𝔼 l, ∫ w, raw a (X l w) ∂P)|}
  have hbad := raw_failure_le hp hn hi hm
  change P.real (⋃ a, bad a) ≤ _ at hbad
  let good := {w | (∀ i j, i ≠ j → |pairEstimate (fun l ↦ X l w) i j - η (z i - z j)| ≤ r) ∧
      |originEstimate (fun l ↦ X l w) - η 0| ≤ r}
  have hκ : grand K = κ/n := by
    simp only [grand, row, Fintype.expect_eq_sum_div_card, Fintype.card_fin, K, Matrix.of_apply, κ,
      ← Finset.sum_div]
  have hsub : Set.univ ⊆ good ∪ ⋃ a, bad a := by
    intro w _
    by_cases h : w ∈ ⋃ a, bad a
    · exact Or.inr h
    left
    have he (a : MomentIndex n) :
        |(𝔼 l, raw a (X l w)) - (𝔼 l, ∫ u, raw a (X l u) ∂P)| ≤ s := by
      exact le_of_lt (lt_of_not_ge fun hh ↦ h (Set.mem_iUnion.mpr ⟨a,hh⟩))
    have hp' (i j : Fin n) := he (Sum.inl (i,j))
    have hf' (i : Fin n) := he (Sum.inr i)
    simp only [raw, Sum.elim_inl, hpair, expect_add_distrib, Fintype.expect_const] at hp'
    simp only [raw, Sum.elim_inr, hfac, expect_add_distrib, Fintype.expect_const] at hf'
    have hA (i j : Fin n) : |products (fun l ↦ X l w) i j -
        ((𝔼 l, μ l ^ 2) + K i j + if i = j then (𝔼 l, b l) else 0)| ≤ s := by
      have hh := hp' i j
      split_ifs with hij <;> simpa [products, K, hij] using hh
    have hb' : |𝔼 l, b l| ≤ 1 := (abs_expect_le _ _).trans
      (expect_le univ_nonempty fun l _ ↦ hb l)
    have H := propagate (fun l ↦ X l w) K hk (fun i ↦ by simp [K]) hv hb'
      (by dsimp [s,t]; positivity) hA hf'
    have hr : 4*s + 3*√(grand K) + 1/n ≤ r := by
      rw [hκ]; dsimp only [r,s,t]; simp only [div_eq_mul_inv]
      linarith only [Real.sqrt_nonneg (κ*(n : ℝ)⁻¹), (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
    exact ⟨fun i j hij ↦ (H.1 i j hij).trans hr, H.2.trans hr⟩
  have hp₁ := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hp₁
  change _ ≤ P.real good
  linarith

/-- For a covariance function `η` on the plane which is `C³` near zero and has a local maximum
there, let the linear map `J` factor minus half its Hessian, meaning that
`‖Jh‖² = -D²η(0)[h,h]/2` for every displacement `h`. Then the difference between the covariance
loss `η(0)-η(h)` and `‖Jh‖²` is `O(‖h‖³)` as `h` tends to zero. This does not require `J` to be
invertible or assert that such a transformation alone recovers ancestry coordinates.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720, Supplementary
  Information, equations (16)–(17); the local smoothness hypothesis is made explicit here. -/
theorem smoothLocalDistance {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : ContDiffAt ℝ 3 η 0)
    (hm : IsLocalMax η 0) (J : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hJ : ∀ h, ‖J h‖ ^ 2 = -(iteratedFDeriv ℝ 2 η 0 (fun _ ↦ h)) / 2) :
    (fun h ↦ η 0 - η h - ‖J h‖ ^ 2) =O[nhds 0] fun h ↦ ‖h‖ ^ 3 := by
  simpa only [hJ, neg_div, sub_neg_eq_add, sub_zero] using
    MathlibExt.Analysis.Calculus.quadraticLossAtMax hc hm.fderiv_eq_zero

/-- Conditional diploid genotype law for an allele frequency `q ∈ [0,1]`: `Binomial(2,q)`
recorded in `Fin 3`. The binomial law is supported on `{0, 1, 2}`, where reduction modulo three
is injective.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720,
  Supplementary Information, probabilistic model preceding equation (8). -/
abbrev diploidLaw (q : unitInterval) : Measure (Fin 3) :=
  (binomial 2 q).map (fun k ↦ (⟨k % 3, Nat.mod_lt k (by decide)⟩ : Fin 3))

/-- For any frequency `q ∈ [0,1]`, the diploid count distribution has total mass one.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720, binomial sampling
  model in the Supplementary Information. -/
instance diploidProbability (q : unitInterval) : IsProbabilityMeasure (diploidLaw q) := by
  apply (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
  infer_instance

private lemma diploidIntegral (q : unitInterval) (f : Fin 3 → ℝ) :
    (∫ x, f x ∂diploidLaw q) = (1-q:ℝ)^2 * f 0 + 2*q*(1-q)*f 1 + (q:ℝ)^2*f 2 := by
  rw [diploidLaw, integral_map_of_stronglyMeasurable (measurable_of_countable _)
    (measurable_of_countable f).stronglyMeasurable, integral_binomial]
  norm_num [show Finset.Iic 2 = ({0,1,2} : Finset ℕ) by decide, Nat.choose, smul_eq_mul]
  ring

private lemma single_integral {n : ℕ} (q : Fin n → unitInterval) (i : Fin n) (f : Fin 3 → ℝ) :
    (∫ x, f (x i) ∂Measure.pi (fun j ↦ diploidLaw (q j))) = ∫ a, f a ∂diploidLaw (q i) := by
  have h := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun j ↦ diploidLaw (q j)))
    (measurable_pi_apply i) (measurable_of_countable f).stronglyMeasurable
  rw [(measurePreserving_eval (μ := fun j ↦ diploidLaw (q j)) i).map_eq] at h
  exact h.symm

private lemma diploid_pair {n : ℕ} (q : Fin n → unitInterval) (i j : Fin n) :
    (∫ x, halfDose (x i) * halfDose (x j) ∂Measure.pi (fun k ↦ diploidLaw (q k))) =
      if i = j then ((q i : ℝ)^2 + q i)/2 else (q i : ℝ)*q j := by
  by_cases h : i = j
  · subst j; simp only [ite_true]; rw [single_integral q i (fun x ↦ halfDose x * halfDose x),
      diploidIntegral]
    norm_num [halfDose]
    ring
  · have hm := (measurable_of_countable halfDose)
    have hi := (iIndepFun_pi (μ := fun k ↦ diploidLaw (q k)) (X := fun _ ↦ halfDose)
      (fun _ ↦ hm.aemeasurable)).indepFun h
    simp only [h, ite_false]; rw [hi.integral_fun_mul_eq_mul_integral
      ((hm.comp (measurable_pi_apply i)).aestronglyMeasurable)
      ((hm.comp (measurable_pi_apply j)).aestronglyMeasurable), single_integral, single_integral,
      diploidIntegral, diploidIntegral]
    norm_num [halfDose]
    ring

/-- **Concentration under conditionally independent binomial sampling.** Let `n,p > 0` and
fix locations in the plane. At each locus the measurable `[0,1]`-valued allele-frequency field
has spatially constant mean `μₗ` and common stationary covariance `η(z-z')`. The measurable
genotype columns are independent; their marginal laws are the mixtures, over the latent field,
of the products of `Binomial(2,qₗ(zᵢ))` across individuals. This mixture law is expressed by
integration against every real test function on the finite genotype-column space. Then, with
probability at least `1-(n+1)⁻²`, the distinct-pair and zero-lag covariance estimates have
absolute error at most `5√(2 log(n+1)/p) + 16√(κ/n) + 8/n` simultaneously, where
`κ = (∑ᵢⱼ η(zᵢ-zⱼ))/n`. There is no smoothness or invertibility assumption.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720, Supplementary
  Information, Theorem 1, equations (10)–(15). The proof using raw moments is derived here. -/
theorem diploidCovarianceConcentration {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (L : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (z : Fin n → ℝ × ℝ) (η : ℝ × ℝ → ℝ) (μ : Fin p → ℝ)
    (q : Fin p → ℝ × ℝ → S → unitInterval) (hq : ∀ l a, Measurable (q l a))
    (hmean : ∀ l a, (∫ u, (q l a u : ℝ) ∂L) = μ l)
    (hcov : ∀ l a c, cov[fun u ↦ (q l a u : ℝ), fun u ↦ (q l c u : ℝ); L] = η (a - c))
    (X : Fin p → Ω → Fin n → Fin 3) (hm : ∀ l, Measurable (X l)) (hi : iIndepFun X P)
    (hlaw : ∀ l (f : (Fin n → Fin 3) → ℝ), (∫ w, f (X l w) ∂P) =
      ∫ u, ∫ x, f x ∂Measure.pi (fun i ↦ diploidLaw (q l (z i) u)) ∂L) :
    let κ := (∑ i, ∑ j, η (z i - z j)) / n
    let r := 5 * Real.sqrt (2 * Real.log (n + 1) / p) + 16 * Real.sqrt (κ / n) + 8 / n
    1 - 1 / ((n : ℝ) + 1) ^ 2 ≤ P.real {w |
      (∀ i j, i ≠ j → |pairEstimate (fun l ↦ X l w) i j - η (z i - z j)| ≤ r) ∧
      |originEstimate (fun l ↦ X l w) - η 0| ≤ r} := by
  let l₀ : Fin p := ⟨0,hp⟩
  let Q (l : Fin p) (a : ℝ × ℝ) (u : S) : ℝ := q l a u
  have hme l a : Measurable (Q l a) := measurable_subtype_coe.comp (hq l a)
  have hmem l a : MemLp (Q l a) 2 L := memLp_of_bounded
    (ae_of_all _ fun u ↦ (q l a u).property) (hme l a).aestronglyMeasurable 2
  have hraw l a c : (∫ u, Q l a u * Q l c u ∂L) = μ l ^ 2 + η (a - c) := by
    have h := hcov l a c
    rw [covariance_eq_sub (hmem l a) (hmem l c), hmean, hmean] at h
    change (∫ u, Q l a u * Q l c u ∂L) - _ = _ at h
    linarith [sq (μ l)]
  have hsq l a : (∫ u, (Q l a u)^2 ∂L) = μ l ^ 2 + η 0 := by
    simpa only [sq, sub_self] using hraw l a a
  have hvar : Var[Q l₀ 0; L] = η 0 := by
    rw [← covariance_self (hme l₀ 0).aemeasurable]; simpa only [Q, sub_self] using hcov l₀ 0 0
  have hv := variance_le_sq_of_bounded (μ := L) (X := Q l₀ 0)
    (ae_of_all _ fun u ↦ (q l₀ 0 u).property) (hme l₀ 0).aemeasurable
  rw [hvar] at hv
  have hv₀ : 0 ≤ η 0 := hvar ▸ variance_nonneg _ _
  let b l := (μ l - (μ l ^ 2 + η 0)) / 2
  apply covarianceConcentration P hn hp z η μ b X hm hi
  · simpa only [Q, hcov] using posSemidef_covariance_matrix (fun i ↦ hmem l₀ (z i))
  · linarith
  · intro l
    have h₁ : 0 ≤ μ l := (hmean l 0) ▸ integral_nonneg (fun u ↦ (q l 0 u).property.1)
    have h₂ : μ l ≤ 1 := by
      rw [← hmean l 0]; exact (integral_mono ((hmem l 0).integrable one_le_two)
        (integrable_const (1:ℝ)) (fun u ↦ (q l 0 u).property.2)).trans_eq (by simp)
    dsimp [b]; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (μ l), mul_nonneg h₁ (sub_nonneg.mpr h₂)]
  · intro l i j
    rw [hlaw l (fun x ↦ halfDose (x i) * halfDose (x j))]; simp_rw [diploid_pair]
    by_cases h : i = j
    · subst j; simp only [ite_true, sub_self, integral_div]
      rw [integral_add ((hmem l (z i)).integrable_sq) ((hmem l (z i)).integrable one_le_two),
        hsq, hmean]; dsimp [b]; ring
    · simp only [h, ite_false, add_zero]; exact hraw l (z i) (z j)
  · intro l i
    rw [hlaw l (fun x ↦ factorialDose (x i))]
    have hf (u : S) : (∫ x, factorialDose (x i) ∂Measure.pi
        (fun j ↦ diploidLaw (q l (z j) u))) = (Q l (z i) u)^2 := by
      rw [single_integral _ i factorialDose, diploidIntegral]; norm_num [factorialDose, Q]
    simp_rw [hf]; exact hsq l (z i)

end

end SpatialAncestry
