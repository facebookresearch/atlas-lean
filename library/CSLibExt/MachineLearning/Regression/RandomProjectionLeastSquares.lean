/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Trace
import MathlibExt.Probability.Statistics.ExchangeableQuadraticForm

/-!
# Least squares after a random projection

Least squares with $N$ observations of $D$ features fits the noise in as many directions as the rank
of the inputs: for a linear target and uncorrelated noise of variance $\sigma^2$, its expected error
at the inputs is $\sigma^2 \min(D, N)/N$ for inputs in general position, which is large when $D$ is
comparable to $N$ or larger (not formalized). Compressed least squares first replaces each input
$x_i \in \mathbb R^D$ by $A x_i \in \mathbb R^M$, where $A$ is a random $M \times D$ matrix with $M$
small, and runs least squares on the projected inputs. The noise part of the error drops to at most
$\sigma^2 M/N$, and the price is an approximation error of order $1/M$, whatever $D$.

* `compressed_least_squares`: let the entries of $A$ be independent, centred, of variance $1/M$
  and of fourth moment at most $3/M^2$ (Gaussian entries, or random signs $\pm 1/\sqrt M$), and
  independent of the noise. For every $\alpha \in \mathbb R^D$, the expected error at the inputs
  is at most
  $\sigma^2 M/N + \frac1N\sum_i(\langle\alpha, x_i\rangle - f_i)^2 +
  \frac1{MN}\sum_i(\|\alpha\|^2\|x_i\|^2 + \langle\alpha, x_i\rangle^2)$.
  When $f_i = \langle\alpha, x_i\rangle$ this is at most $\sigma^2 M/N + 2\|\alpha\|^2 S/M$ with
  $S = \frac1N\sum_i\|x_i\|^2$, and for $M$ about $\|\alpha\|\sqrt{2SN}/\sigma$ it is at most
  $2\sigma\|\alpha\|\sqrt{2S/N} + \sigma^2/N$, of order $N^{-1/2}$. The dimension $D$ does not
  appear.

## Implementation notes

For a fixed projection, every least-squares fit is the orthogonal projection $P$ of the responses
onto the column space $W$ of the projected design, so the error splits as
$\|P\xi\|^2 + \|f - Pf\|^2$. The expected noise part is at most $\sigma^2$ times the trace of
$P$, which is $\dim W \le M$. The approximation part is at most
$\sum_i(\langle A\alpha, Ax_i\rangle - f_i)^2$, and the mean and the variance of
$\langle A\alpha, Ax_i\rangle$ come from the fourth moments $E[A_aA_bA_cA_d]$ of independent
entries. The fit may be any minimizer, chosen in any way: the error is a measurable function of
$A$ and $\xi$, because the distance to the column space is an infimum over rational coefficient
vectors. The independence of $A$ and $\xi$ enters through Fubini's theorem for the product of
their laws.

## References

* O.-A. Maillard and R. Munos, *Compressed Least-Squares Regression*, NIPS 2009 (not read;
  unverified).
* O.-A. Maillard and R. Munos, *Linear Regression with Random Projections*, Journal of Machine
  Learning Research 13 (2012) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.RandomProjectionLeastSquares

open Finset MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Moments of products of independent variables -/

-- `|x y z w| ≤ (x⁴ + y⁴ + z⁴ + w⁴) / 4`.
private lemma abs_mul4_le (x y z w : ℝ) :
    |x * y * z * w| ≤ (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) / 4 := by
  have h1 : 2 * (x ^ 2 * y ^ 2) ≤ x ^ 4 + y ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h2 : 2 * (z ^ 2 * w ^ 2) ≤ z ^ 4 + w ^ 4 := by nlinarith [sq_nonneg (z ^ 2 - w ^ 2)]
  have h3 : 2 * (|x * y| * |z * w|) ≤ (x * y) ^ 2 + (z * w) ^ 2 := by
    rw [← sq_abs (x * y), ← sq_abs (z * w)]
    nlinarith [sq_nonneg (|x * y| - |z * w|)]
  rw [show x * y * z * w = (x * y) * (z * w) by ring, abs_mul]
  nlinarith

section Moments

variable {P : Type*} [Fintype P] {Y : P → Ω → ℝ}
  (hY : ∀ p, Measurable (Y p)) (hind : iIndepFun Y μ) {s : ℝ}
  (h0 : ∀ p, ∫ ω, Y p ω ∂μ = 0) (h2 : ∀ p, ∫ ω, Y p ω ^ 2 ∂μ = s)
include hY hind h0 h2

omit [Fintype P] in
-- The fourth moments of independent centred variables of variance `s`:
-- `E[Y_a Y_b Y_c Y_d] = s² ([a = b][c = d] + [a = c][b = d] + [a = d][b = c])
--   + (E[Y_a⁴] - 3 s²) [a = b = c = d]`.
private lemma moment_four [Finite P] [DecidableEq P] (a b c d : P) :
    ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ =
      s ^ 2 * ((if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0)) +
      (if a = b ∧ a = c ∧ a = d then ∫ ω, Y a ω ^ 4 ∂μ - 3 * s ^ 2 else 0) := by
  have := hind.isProbabilityMeasure
  have := Fintype.ofFinite P
  set n : P → ℕ := fun p => (if p = a then 1 else 0) + (if p = b then 1 else 0) +
    (if p = c then 1 else 0) + (if p = d then 1 else 0) with hn
  set m : P → ℕ → ℝ := fun p k => ∫ ω, Y p ω ^ k ∂μ with hm
  have hprod : ∀ ω, Y a ω * Y b ω * Y c ω * Y d ω = ∏ p, Y p ω ^ n p := by
    intro ω
    simp only [hn, pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq',
      mem_univ, ↓reduceIte]
  have hint : ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ = ∏ p, m p (n p) := by
    simp_rw [hprod]
    exact hind.integral_fun_prod_comp (𝕜 := ℝ) (f := fun p (x : ℝ) => x ^ n p)
      (fun p => (hY p).aemeasurable) (fun p => (continuous_pow _).aestronglyMeasurable)
  have m0 : ∀ p, m p 0 = 1 := fun p => by simp [hm]
  have m1 : ∀ p, m p 1 = 0 := fun p => by simp [hm, h0]
  have m2 : ∀ p, m p 2 = s := fun p => h2 p
  rw [hint]
  have hsub : ∏ p, m p (n p) = ∏ p ∈ {a, b, c, d}, m p (n p) := by
    symm
    refine prod_subset (subset_univ _) fun p _ hp => ?_
    simp only [mem_insert, mem_singleton, not_or] at hp
    simp [hn, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, m0]
  rw [hsub]
  -- An index that occurs once gives `0`.
  by_cases ha : a ≠ b ∧ a ≠ c ∧ a ≠ d
  · obtain ⟨hab, hac, had⟩ := ha
    rw [prod_eq_zero (mem_insert_self a _) (by simp [hn, hab, hac, had, m1])]
    simp [hab, hac, had]
  by_cases hb : b ≠ a ∧ b ≠ c ∧ b ≠ d
  · obtain ⟨hba, hbc, hbd⟩ := hb
    rw [prod_eq_zero (by simp : b ∈ ({a, b, c, d} : Finset P))
      (by simp [hn, hba, hbc, hbd, m1])]
    simp [Ne.symm hba, hbc, hbd]
  by_cases hc : c ≠ a ∧ c ≠ b ∧ c ≠ d
  · obtain ⟨hca, hcb, hcd⟩ := hc
    rw [prod_eq_zero (by simp : c ∈ ({a, b, c, d} : Finset P))
      (by simp [hn, hca, hcb, hcd, m1])]
    simp [Ne.symm hca, Ne.symm hcb, hcd]
  by_cases hd : d ≠ a ∧ d ≠ b ∧ d ≠ c
  · obtain ⟨hda, hdb, hdc⟩ := hd
    rw [prod_eq_zero (by simp : d ∈ ({a, b, c, d} : Finset P))
      (by simp [hn, hda, hdb, hdc, m1])]
    simp [Ne.symm hda, Ne.symm hdb, Ne.symm hdc]
  push Not at ha hb hc hd
  -- Every index occurs at least twice: all equal, or two distinct pairs.
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a c with rfl | hac
    · have had : d = a := by
        by_contra h
        exact h (hd h h)
      subst had
      simp [hn]
      ring
    · have hcd : c = d := hc (Ne.symm hac) (Ne.symm hac)
      subst hcd
      have hpair : ({a, a, c, c} : Finset P) = {a, c} := by simp
      rw [hpair, prod_pair hac]
      simp [hn, hac, Ne.symm hac, m2]
      ring
  · rcases eq_or_ne a c with rfl | hac
    · have hbd : b = d := hb (Ne.symm hab) (Ne.symm hab)
      subst hbd
      have hpair : ({a, b, a, b} : Finset P) = {a, b} := by
        ext p; simp only [mem_insert, mem_singleton]; tauto
      rw [hpair, prod_pair hab]
      simp [hn, hab, Ne.symm hab, m2]
      ring
    · have had : a = d := ha hab hac
      subst had
      have hbc : b = c := by
        by_contra h
        exact hab (hb (Ne.symm hab) h).symm
      subst hbc
      have hpair : ({a, b, b, a} : Finset P) = {a, b} := by
        ext p; simp only [mem_insert, mem_singleton]; tauto
      rw [hpair, prod_pair hab]
      simp [hn, hab, Ne.symm hab, m2]
      ring

omit [Fintype P] in
-- The second moments: `E[Y_p Y_q] = s [p = q]`.
private lemma moment_two [DecidableEq P] (a b : P) :
    ∫ ω, Y a ω * Y b ω ∂μ = if a = b then s else 0 := by
  split_ifs with hab
  · subst hab
    simp_rw [← sq]
    exact h2 a
  · have h := (hind.indepFun hab).integral_mul_eq_mul_integral (hY a).aestronglyMeasurable
      (hY b).aestronglyMeasurable
    change ∫ ω, (Y a * Y b) ω ∂μ = 0
    rw [h, h0 a, zero_mul]

omit [Fintype P] hind h0 h2 in
-- Products of at most four of the variables are integrable when their fourth powers are.
private lemma integrable_mul4 (h4 : ∀ p, Integrable (fun ω => Y p ω ^ 4) μ) (a b c d : P) :
    Integrable (fun ω => Y a ω * Y b ω * Y c ω * Y d ω) μ := by
  refine Integrable.mono' (((((h4 a).add (h4 b)).add (h4 c)).add (h4 d)).div_const 4)
    ((((hY a).mul (hY b)).mul (hY c)).mul (hY d)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul4_le _ _ _ _

omit [Fintype P] hind h0 h2 in
-- Products of two of the variables are integrable when their fourth powers are.
private lemma integrable_mul2 [IsFiniteMeasure μ] (h4 : ∀ p, Integrable (fun ω => Y p ω ^ 4) μ)
    (a b : P) : Integrable (fun ω => Y a ω * Y b ω) μ := by
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add
    (((h4 a).add (h4 b)).div_const 4)))
    ((hY a).mul (hY b)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h := abs_mul4_le (Y a ω) (Y b ω) 1 1
  have h' : |Y a ω * Y b ω| ≤ 1 + |Y a ω * Y b ω| ^ 2 / 2 := by
    nlinarith [sq_nonneg (|Y a ω * Y b ω| - 1)]
  have h'' : |Y a ω * Y b ω| ^ 2 ≤ (Y a ω ^ 4 + Y b ω ^ 4) / 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (Y a ω ^ 2 - Y b ω ^ 2)]
  change |Y a ω * Y b ω| ≤ 1 + (Y a ω ^ 4 + Y b ω ^ 4) / 4
  linarith

-- The first two moments of a quadratic form `Q = ∑_{p, q} c_{pq} Y_p Y_q` of independent centred
-- variables of variance `s`: `E Q = s ∑_p c_{pp}` and
-- `E Q² = s² ((∑_p c_{pp})² + ∑_{p,q} c_{pq}² + ∑_{p,q} c_{pq} c_{qp})
--   + ∑_p (E[Y_p⁴] - 3 s²) c_{pp}²`.
private lemma quad_moments (h4 : ∀ p, Integrable (fun ω => Y p ω ^ 4) μ) (c : P → P → ℝ) :
    Integrable (fun ω => ∑ p, ∑ q, c p q * (Y p ω * Y q ω)) μ ∧
    Integrable (fun ω => (∑ p, ∑ q, c p q * (Y p ω * Y q ω)) ^ 2) μ ∧
    ∫ ω, ∑ p, ∑ q, c p q * (Y p ω * Y q ω) ∂μ = s * ∑ p, c p p ∧
    ∫ ω, (∑ p, ∑ q, c p q * (Y p ω * Y q ω)) ^ 2 ∂μ =
      s ^ 2 * ((∑ p, c p p) ^ 2 + ∑ p, ∑ q, c p q ^ 2 + ∑ p, ∑ q, c p q * c q p) +
        ∑ p, (∫ ω, Y p ω ^ 4 ∂μ - 3 * s ^ 2) * c p p ^ 2 := by
  classical
  have := hind.isProbabilityMeasure
  have i2 := integrable_mul2 hY h4
  have i4 := integrable_mul4 hY h4
  have hsq : ∀ ω, (∑ p, ∑ q, c p q * (Y p ω * Y q ω)) ^ 2 =
      ∑ p, ∑ q, ∑ r, ∑ u, c p q * c r u * (Y p ω * Y q ω * Y r ω * Y u ω) := by
    intro ω
    simpa only [mul_assoc] using
      MathlibExt.Probability.Statistics.ExchangeableQuadraticForm.sq_quadraticForm c
        (fun p => Y p ω)
  refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (i2 p q).const_mul _, ?_, ?_, ?_⟩
  · simp_rw [hsq]
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun u _ =>
        (i4 p q r u).const_mul _
  · rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (i2 p q).const_mul _]
    simp_rw [integral_finsetSum _ fun q _ => (i2 _ q).const_mul _, integral_const_mul,
      moment_two hY hind h0 h2]
    simp [mul_comm, mul_sum]
  · simp_rw [hsq]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun u _ =>
        (i4 p q r u).const_mul _]
    simp_rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun u _ => (i4 _ q r u).const_mul _]
    simp_rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun u _ =>
      (i4 _ _ r u).const_mul _]
    simp_rw [integral_finsetSum _ fun u _ => (i4 _ _ _ u).const_mul _, integral_const_mul,
      moment_four hY hind h0 h2]
    have e : ∀ p q r u, c p q * c r u * (s ^ 2 * ((if p = q ∧ r = u then (1 : ℝ) else 0) +
        (if p = r ∧ q = u then 1 else 0) + (if p = u ∧ q = r then 1 else 0)) +
        (if p = q ∧ p = r ∧ p = u then ∫ ω, Y p ω ^ 4 ∂μ - 3 * s ^ 2 else 0)) =
        s ^ 2 * (if p = q ∧ r = u then c p q * c r u else 0) +
        s ^ 2 * (if p = r ∧ q = u then c p q * c r u else 0) +
        s ^ 2 * (if p = u ∧ q = r then c p q * c r u else 0) +
        (if p = q ∧ p = r ∧ p = u then (∫ ω, Y p ω ^ 4 ∂μ - 3 * s ^ 2) * c p q * c r u
          else 0) := by
      intro p q r u
      split_ifs <;> ring
    simp_rw [e, sum_add_distrib, ← mul_sum]
    have S1 : ∑ p, ∑ q, ∑ r, ∑ u, (if p = q ∧ r = u then c p q * c r u else 0) =
        (∑ p, c p p) ^ 2 := by
      simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        ↓reduceIte, sq, sum_mul_sum]
    have S2 : ∑ p, ∑ q, ∑ r, ∑ u, (if p = r ∧ q = u then c p q * c r u else 0) =
        ∑ p, ∑ q, c p q ^ 2 := by
      simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        ↓reduceIte, sq]
    have S3 : ∑ p, ∑ q, ∑ r, ∑ u, (if p = u ∧ q = r then c p q * c r u else 0) =
        ∑ p, ∑ q, c p q * c q p := by
      simp only [ite_and, sum_ite_eq, mem_univ, ↓reduceIte]
    have S4 : ∑ p, ∑ q, ∑ r, ∑ u, (if p = q ∧ p = r ∧ p = u then
        (∫ ω, Y p ω ^ 4 ∂μ - 3 * s ^ 2) * c p q * c r u else 0) =
        ∑ p, (∫ ω, Y p ω ^ 4 ∂μ - 3 * s ^ 2) * c p p ^ 2 := by
      simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        ↓reduceIte, sq, mul_assoc]
    rw [S1, S2, S3, S4]
    ring

end Moments

/-! ### The projected regression coefficients -/

section Projection

variable {M D : ℕ} {A : Ω → Fin M → Fin D → ℝ}
  (hA : ∀ m d, Measurable fun ω => A ω m d)
  (hAind : iIndepFun (fun p : Fin M × Fin D => fun ω => A ω p.1 p.2) μ)
  (hA0 : ∀ m d, ∫ ω, A ω m d ∂μ = 0) (hA2 : ∀ m d, ∫ ω, A ω m d ^ 2 ∂μ = 1 / M)
  (hA4 : ∀ m d, Integrable (fun ω => A ω m d ^ 4) μ)
  (hA4le : ∀ m d, ∫ ω, A ω m d ^ 4 ∂μ ≤ 3 / M ^ 2)
include hA hAind hA0 hA2 hA4 hA4le

-- The inner product `⟨A x, A α⟩` of two projected vectors is centred at `⟨x, α⟩`, with second
-- moment around `t` at most `(⟨x, α⟩ - t)² + (‖x‖² ‖α‖² + ⟨x, α⟩²) / M`.
private lemma proj_moment (hM : 0 < M) (x α : Fin D → ℝ) (t : ℝ) :
    Integrable (fun ω => (∑ m, (∑ d, x d * A ω m d) * (∑ e, A ω m e * α e) - t) ^ 2) μ ∧
    ∫ ω, (∑ m, (∑ d, x d * A ω m d) * (∑ e, A ω m e * α e) - t) ^ 2 ∂μ ≤
      (∑ d, x d * α d - t) ^ 2 +
        ((∑ d, x d ^ 2) * (∑ d, α d ^ 2) + (∑ d, x d * α d) ^ 2) / M := by
  have := hAind.isProbabilityMeasure
  set Y : Fin M × Fin D → Ω → ℝ := fun p ω => A ω p.1 p.2 with hYdef
  set c : Fin M × Fin D → Fin M × Fin D → ℝ :=
    fun p q => if p.1 = q.1 then x p.2 * α q.2 else 0 with hc
  have hT : ∀ ω, ∑ m, (∑ d, x d * A ω m d) * (∑ e, A ω m e * α e) =
      ∑ p, ∑ q, c p q * (Y p ω * Y q ω) := by
    intro ω
    symm
    simp only [hc, hYdef, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_irrel,
      sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    ring
  obtain ⟨hint1, hint2, hE1, hE2⟩ := quad_moments (fun p => hA p.1 p.2) hAind
    (fun p => hA0 p.1 p.2) (fun p => hA2 p.1 p.2) (fun p => hA4 p.1 p.2) c
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- The sums of coefficients.
  have hdiag : ∑ p, c p p = M * ∑ d, x d * α d := by
    simp [hc, Fintype.sum_prod_type]
  have hsq : ∑ p, ∑ q, c p q ^ 2 = M * ((∑ d, x d ^ 2) * ∑ d, α d ^ 2) := by
    simp only [hc, Fintype.sum_prod_type, ite_pow]
    simp [mul_pow, sum_mul_sum]
  have hcross : ∑ p, ∑ q, c p q * c q p = M * (∑ d, x d * α d) ^ 2 := by
    have h : ∀ p q, c p q * c q p =
        if p.1 = q.1 then x p.2 * α p.2 * (x q.2 * α q.2) else 0 := by
      intro p q
      by_cases hpq : p.1 = q.1
      · simp only [hc, hpq, ↓reduceIte]
        ring
      · simp [hc, hpq, Ne.symm hpq]
    simp only [h, Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
      ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq, sum_mul_sum]
  have hκ : ∑ p, (∫ ω, Y p ω ^ 4 ∂μ - 3 * (1 / (M : ℝ)) ^ 2) * c p p ^ 2 ≤ 0 :=
    sum_nonpos fun p _ => mul_nonpos_of_nonpos_of_nonneg
      (by
        have h1 := hA4le p.1 p.2
        have h2 : 3 * (1 / (M : ℝ)) ^ 2 = 3 / M ^ 2 := by ring
        simp only [hYdef]
        linarith)
      (sq_nonneg _)
  have hfun : (fun ω => (∑ m, (∑ d, x d * A ω m d) * (∑ e, A ω m e * α e) - t) ^ 2) =
      fun ω => (∑ p, ∑ q, c p q * (Y p ω * Y q ω)) ^ 2 -
        2 * t * ∑ p, ∑ q, c p q * (Y p ω * Y q ω) + t ^ 2 := by
    funext ω
    rw [hT]
    ring
  rw [hfun]
  have h1 : Integrable (fun ω => (∑ p, ∑ q, c p q * (Y p ω * Y q ω)) ^ 2 -
      2 * t * ∑ p, ∑ q, c p q * (Y p ω * Y q ω)) μ := hint2.sub (hint1.const_mul _)
  refine ⟨h1.add (integrable_const _), ?_⟩
  · rw [integral_add h1 (integrable_const _), integral_sub hint2 (hint1.const_mul _),
      integral_const_mul, hE1, hE2, hdiag, hsq, hcross, integral_const]
    simp only [probReal_univ, one_smul]
    have e2 : (1 / (M : ℝ)) ^ 2 * ((M * ∑ d, x d * α d) ^ 2 +
        M * ((∑ d, x d ^ 2) * ∑ d, α d ^ 2) + M * (∑ d, x d * α d) ^ 2) =
        (∑ d, x d * α d) ^ 2 + ((∑ d, x d ^ 2) * (∑ d, α d ^ 2) + (∑ d, x d * α d) ^ 2) / M := by
      field_simp
      ring
    have e3 : 1 / (M : ℝ) * (M * ∑ d, x d * α d) = ∑ d, x d * α d := by field_simp
    rw [e2, e3]
    nlinarith [hκ]

end Projection

/-! ### Orthogonal projections -/

section Geometry

variable {N : ℕ}

-- Projecting `u + v` and subtracting `u`: `‖P (u + v) - u‖² = ‖P v‖² + ‖u - P u‖²`.
private lemma norm_proj_add_sub_sq (K : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (u v : EuclideanSpace ℝ (Fin N)) :
    ‖K.starProjection (u + v) - u‖ ^ 2 =
      ‖K.starProjection v‖ ^ 2 + ‖u - K.starProjection u‖ ^ 2 := by
  have h0 : inner ℝ (K.starProjection v) (u - K.starProjection u) = 0 := by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero u _ (K.starProjection_apply_mem v)
  have e : K.starProjection (u + v) - u = K.starProjection v - (u - K.starProjection u) := by
    rw [map_add]
    abel
  rw [e, sq, sq, sq, norm_sub_sq_eq_norm_sq_add_norm_sq_real h0]

-- Pythagoras for a projection: `‖P v‖² = ‖v‖² - ‖v - P v‖²`.
private lemma norm_proj_sq (K : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖K.starProjection v‖ ^ 2 = ‖v‖ ^ 2 - ‖v - K.starProjection v‖ ^ 2 := by
  have h0 : inner ℝ (K.starProjection v) (v - K.starProjection v) = 0 := by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero v _ (K.starProjection_apply_mem v)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [add_sub_cancel] at h
  rw [sq, sq, sq, h]
  ring

-- The squared norm of a projection is the quadratic form `⟨v, P v⟩`.
private lemma norm_proj_sq_eq_inner (K : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖K.starProjection v‖ ^ 2 = inner ℝ v (K.starProjection v) := by
  have h0 := K.starProjection_inner_eq_zero v _ (K.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero] at h0
  rw [h0, real_inner_self_eq_norm_sq]

-- The distance from `v` to the range of a linear map `L` is an infimum over rational
-- coefficient vectors.
private lemma norm_sub_proj_eq_iInf {M : ℕ}
    (L : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖v - (LinearMap.range L).starProjection v‖ =
      ⨅ q : Fin M → ℚ, ‖v - L (WithLp.toLp 2 fun m => (q m : ℝ))‖ := by
  set K := LinearMap.range L
  have hbdd : BddBelow (Set.range fun q : Fin M → ℚ =>
      ‖v - L (WithLp.toLp 2 fun m => (q m : ℝ))‖) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun q => ?_
    rw [K.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      (⟨L _, LinearMap.mem_range_self L _⟩ : K)
  · obtain ⟨β₀, hβ₀⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem v)
    have hL := LinearMap.continuous_of_finiteDimensional L
    set φ : (Fin M → ℝ) → ℝ := fun w => ‖v - L (WithLp.toLp 2 w)‖ with hφ
    have hφc : Continuous φ :=
      continuous_norm.comp (continuous_const.sub (hL.comp (PiLp.continuous_toLp 2 _)))
    have hdense : DenseRange (Pi.map fun _ : Fin M => ((↑) : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨q, hq⟩ := hdense.exists_mem_open (isOpen_lt hφc continuous_const)
      (⟨WithLp.ofLp β₀, by
        change φ (WithLp.ofLp β₀) < ‖v - K.starProjection v‖ + ε
        simp only [hφ, WithLp.toLp_ofLp, hβ₀]
        linarith⟩ : ∃ w, w ∈ {w | φ w < ‖v - K.starProjection v‖ + ε})
    exact (ciInf_le hbdd q).trans_lt hq

-- The expected squared norm of the projection of uncorrelated noise of variance at most `σ²`
-- onto a subspace is at most `σ²` times its dimension.
private lemma integral_norm_proj_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin N))) {σ : ℝ} {ξ : Ω → Fin N → ℝ}
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξc : ∀ i j, i ≠ j → ∫ ω, ξ ω i * ξ ω j ∂P = 0)
    (hξ2 : ∀ i, ∫ ω, ξ ω i ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun ω => ‖K.starProjection (WithLp.toLp 2 (ξ ω))‖ ^ 2) P ∧
    ∫ ω, ‖K.starProjection (WithLp.toLp 2 (ξ ω))‖ ^ 2 ∂P ≤ σ ^ 2 * Module.finrank ℝ K := by
  set b := EuclideanSpace.basisFun (Fin N) ℝ
  set c : Fin N → Fin N → ℝ := fun i j => inner ℝ (b i) (K.starProjection (b j)) with hc
  have hexp : ∀ v : EuclideanSpace ℝ (Fin N),
      ‖K.starProjection v‖ ^ 2 = ∑ i, ∑ j, c i j * (v i * v j) := by
    intro v
    rw [norm_proj_sq_eq_inner]
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      EuclideanSpace.basisFun_repr, conj_trivial, hc, mul_sum, b]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j, Integrable (fun ω => ξ ω i * ξ ω j) P :=
    fun i j => (hξ i).integrable_mul (hξ j)
  have hfun : (fun ω => ‖K.starProjection (WithLp.toLp 2 (ξ ω))‖ ^ 2) =
      fun ω => ∑ i, ∑ j, c i j * (ξ ω i * ξ ω j) := by
    funext ω
    rw [hexp]
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hint _ j).const_mul _, integral_const_mul]
  have hdiag : ∀ i, ∑ j, c i j * ∫ ω, ξ ω i * ξ ω j ∂P = c i i * ∫ ω, ξ ω i ^ 2 ∂P := by
    intro i
    rw [sum_eq_single i (fun j _ hji => by rw [hξc i j (Ne.symm hji), mul_zero])
      (fun h => absurd (mem_univ i) h)]
    simp_rw [sq]
  simp_rw [hdiag]
  have hcpos : ∀ i, 0 ≤ c i i := fun i => by
    simp only [hc]
    rw [← norm_proj_sq_eq_inner]
    positivity
  have htr : ∑ i, c i i = Module.finrank ℝ K := by
    have hproj : LinearMap.IsProj K (K.starProjection : _ →ₗ[ℝ] _) :=
      ⟨fun x => K.starProjection_apply_mem x,
        fun x hx => (K.starProjection_eq_self_iff).mpr hx⟩
    rw [← hproj.trace, LinearMap.trace_eq_sum_inner _ b]
    rfl
  calc ∑ i, c i i * ∫ ω, ξ ω i ^ 2 ∂P ≤ ∑ i, c i i * σ ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hξ2 i) (hcpos i)
    _ = σ ^ 2 * Module.finrank ℝ K := by rw [← sum_mul, htr, mul_comm]

-- The distance from a response vector to the column space of the projected design
-- `X Aᵀ` is a measurable function of the projection matrix and the response.
private lemma measurable_dist_range {N D M : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    Measurable fun p : (Fin M → Fin D → ℝ) × (Fin N → ℝ) =>
      ‖WithLp.toLp 2 p.2 - (LinearMap.range (X * (Matrix.of p.1)ᵀ).toEuclideanLin).starProjection
        (WithLp.toLp 2 p.2)‖ := by
  simp_rw [norm_sub_proj_eq_iInf]
  refine Measurable.iInf fun q => Continuous.measurable ?_
  simp only [Matrix.toLpLin_apply]
  refine continuous_norm.comp (((PiLp.continuous_toLp 2 _).comp continuous_snd).sub
    ((PiLp.continuous_toLp 2 _).comp ?_))
  refine Continuous.matrix_mulVec ?_ continuous_const
  exact continuous_const.matrix_mul (continuous_fst.matrix_transpose)

end Geometry

/-! ### Compressed least squares -/

/-- **Least squares after a random projection has an expected error of order $N^{-1/2}$ in any
dimension.** Let $x_1, \dots, x_N \in \mathbb R^D$ be fixed inputs, the rows of a matrix $X$, let
$f \in \mathbb R^N$ be the values of a target at them, and let $y = f + \xi$ be noisy responses,
where the noise has finite second moments, $E[\xi_i\xi_j] = 0$ for $i \ne j$ and
$E[\xi_i^2] \le \sigma^2$. Let $M \ge 1$ and let $A$ be a random $M \times D$ matrix, independent of
$\xi$, whose entries are independent, measurable, with $E[A_{md}] = 0$, $E[A_{md}^2] = 1/M$ and
$E[A_{md}^4] \le 3/M^2$. For each outcome let $\hat\beta \in \mathbb R^M$ be any minimizer of
$\sum_i (y_i - \langle\beta, Ax_i\rangle)^2$, chosen in any way, and let
$R = E\bigl[\frac1N\sum_i(\langle\hat\beta, Ax_i\rangle - f_i)^2\bigr]$ be the expected error at the
inputs. Write $\|\cdot\|$ for the Euclidean norm and $S = \frac1N\sum_i\|x_i\|^2$. Then for every
$\alpha \in \mathbb R^D$:

1. $R \le \sigma^2 M/N + \frac1N\sum_i(\langle\alpha, x_i\rangle - f_i)^2 +
   \frac1{MN}\sum_i(\|\alpha\|^2\|x_i\|^2 + \langle\alpha, x_i\rangle^2)$;
2. if $f_i = \langle\alpha, x_i\rangle$ for every $i$, then
   $R \le \sigma^2 M/N + 2\|\alpha\|^2 S/M$;
3. if moreover $\sigma > 0$ and $m_0 \le M \le m_0 + 1$, where
   $m_0 = \|\alpha\|\sqrt{2SN}/\sigma$, then $R \le 2\sigma\|\alpha\|\sqrt{2S/N} + \sigma^2/N$.

The dimension $D$ does not appear in these bounds, and the last one is of order $N^{-1/2}$. For
comparison, least squares on the original inputs, with uncorrelated noise of variance exactly
$\sigma^2$, has expected error $\sigma^2 r/N$ at the inputs when $f_i = \langle\alpha, x_i\rangle$,
where $r$ is the rank of $X$, that is $\min(D, N)$ for inputs in general position (not formalized).

Source: derived here. Background, on least squares with random projections: O.-A. Maillard and R.
Munos, *Compressed Least-Squares Regression*, NIPS 2009 (not read; unverified); O.-A. Maillard and
R. Munos, *Linear Regression with Random Projections*, Journal of Machine Learning Research 13
(2012) (not read; unverified). -/
theorem compressed_least_squares {N D M : ℕ} (hM : 0 < M) (X : Matrix (Fin N) (Fin D) ℝ)
    (f : Fin N → ℝ) {σ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → Fin M → Fin D → ℝ} {ξ : Ω → Fin N → ℝ}
    (hA : ∀ m d, Measurable fun ω => A ω m d)
    (hAind : iIndepFun (fun p : Fin M × Fin D => fun ω => A ω p.1 p.2) P)
    (hA0 : ∀ m d, ∫ ω, A ω m d ∂P = 0) (hA2 : ∀ m d, ∫ ω, A ω m d ^ 2 ∂P = 1 / M)
    (hA4 : ∀ m d, Integrable (fun ω => A ω m d ^ 4) P)
    (hA4le : ∀ m d, ∫ ω, A ω m d ^ 4 ∂P ≤ 3 / M ^ 2)
    (hξ : ∀ k, MemLp (fun ω => ξ ω k) 2 P)
    (hξc : ∀ k l, k ≠ l → ∫ ω, ξ ω k * ξ ω l ∂P = 0) (hξ2 : ∀ k, ∫ ω, ξ ω k ^ 2 ∂P ≤ σ ^ 2)
    (hind : IndepFun A ξ P) {β : Ω → Fin M → ℝ}
    (hβ : ∀ ω, β ω ∈ LeastSquares.rssMinimizers (X * (Matrix.of (A ω))ᵀ) (f + ξ ω))
    (α : Fin D → ℝ) :
    ∫ ω, (∑ k, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) k - f k) ^ 2) / N ∂P ≤
        σ ^ 2 * M / N + (∑ k, ((X *ᵥ α) k - f k) ^ 2) / N +
          (∑ k, ((∑ d, α d ^ 2) * ∑ d, X k d ^ 2 + (X *ᵥ α) k ^ 2)) / (M * N) ∧
    (f = X *ᵥ α → ∫ ω, (∑ k, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) k - f k) ^ 2) / N ∂P ≤
        σ ^ 2 * M / N + 2 * (∑ d, α d ^ 2) * ((∑ k, ∑ d, X k d ^ 2) / N) / M) ∧
    (f = X *ᵥ α → 0 < σ →
      √(∑ d, α d ^ 2) * √(2 * ((∑ k, ∑ d, X k d ^ 2) / N) * N) / σ ≤ M →
      (M : ℝ) ≤ √(∑ d, α d ^ 2) * √(2 * ((∑ k, ∑ d, X k d ^ 2) / N) * N) / σ + 1 →
      ∫ ω, (∑ k, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) k - f k) ^ 2) / N ∂P ≤
        2 * σ * √(∑ d, α d ^ 2) * √(2 * ((∑ k, ∑ d, X k d ^ 2) / N) / N) + σ ^ 2 / N) := by
  have := hAind.isProbabilityMeasure
  -- The general bound.
  have hgen : ∫ ω, (∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - f i) ^ 2) / N ∂P ≤
      σ ^ 2 * M / N + (∑ i, ((X *ᵥ α) i - f i) ^ 2) / N +
        (∑ i, ((∑ d, α d ^ 2) * ∑ d, X i d ^ 2 + (X *ᵥ α) i ^ 2)) / (M * N) := by
    classical
    -- `δ a e`: the distance from `e` to the column space of `X aᵀ`.
    obtain ⟨δ, hδ⟩ : ∃ δ : (Fin M → Fin D → ℝ) → (Fin N → ℝ) → ℝ, ∀ a e, δ a e =
        ‖WithLp.toLp 2 e - (LinearMap.range (X * (Matrix.of a)ᵀ).toEuclideanLin).starProjection
          (WithLp.toLp 2 e)‖ := ⟨_, fun _ _ => rfl⟩
    -- `Φ (a, e)`: the loss of least squares with projection `a` and noise `e`.
    obtain ⟨Φ, hΦfun⟩ : ∃ Φ : (Fin M → Fin D → ℝ) × (Fin N → ℝ) → ℝ,
        Φ = fun p => (∑ i, p.2 i ^ 2 - δ p.1 p.2 ^ 2) + δ p.1 f ^ 2 := ⟨_, rfl⟩
    have hΦ : ∀ a e, Φ (a, e) = (∑ i, e i ^ 2 - δ a e ^ 2) + δ a f ^ 2 := fun a e => by
      rw [hΦfun]
    have hδm : Measurable fun p : (Fin M → Fin D → ℝ) × (Fin N → ℝ) => δ p.1 p.2 := by
      simp_rw [hδ]
      exact measurable_dist_range X
    have hδf : Measurable fun a => δ a f := hδm.comp (measurable_id.prodMk measurable_const)
    have hΦm : Measurable Φ := by
      rw [hΦfun]
      exact ((Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).pow_const 2).sub
          (hδm.pow_const 2)).add ((hδf.comp measurable_fst).pow_const 2)
    -- The loss is `Φ (A, ξ)`.
    have hloss : ∀ ω, ∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - f i) ^ 2 = Φ (A ω, ξ ω) := by
      intro ω
      have hfit := LeastSquares.fit_eq_starProjection_of_mem_rssMinimizers (hβ ω)
      have e1 : ∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - f i) ^ 2 =
          ‖WithLp.toLp 2 ((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) - WithLp.toLp 2 f‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      rw [e1, hfit, WithLp.toLp_add, norm_proj_add_sub_sq, norm_proj_sq,
        EuclideanSpace.real_norm_sq_eq, hΦ, hδ, hδ]
    -- `‖P v‖² ≤ ‖v‖²` and `δ ≥ 0`.
    have hΦa : ∀ a e, Φ (a, e) =
        ‖(LinearMap.range (X * (Matrix.of a)ᵀ).toEuclideanLin).starProjection
          (WithLp.toLp 2 e)‖ ^ 2 + δ a f ^ 2 := by
      intro a e
      rw [norm_proj_sq, EuclideanSpace.real_norm_sq_eq, hΦ, hδ]
    -- The noise term, for a fixed projection.
    have hnoise : ∀ a, Integrable (fun ω => Φ (a, ξ ω)) P ∧
        ∫ ω, Φ (a, ξ ω) ∂P ≤ σ ^ 2 * M + δ a f ^ 2 := by
      intro a
      obtain ⟨hi, hle⟩ := integral_norm_proj_sq_le
        (LinearMap.range (X * (Matrix.of a)ᵀ).toEuclideanLin) hξ hξc hξ2
      simp_rw [hΦa]
      refine ⟨hi.add (integrable_const _), ?_⟩
      rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
      have hrank : Module.finrank ℝ (LinearMap.range (X * (Matrix.of a)ᵀ).toEuclideanLin) ≤ M :=
        (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
      have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hrank) (sq_nonneg σ)
      linarith
    -- The approximation term, for a fixed projection.
    have hδle : ∀ a, δ a f ^ 2 ≤
        ∑ i, (∑ m, (∑ d, X i d * a m d) * (∑ e, a m e * α e) - f i) ^ 2 := by
      intro a
      set w := (X * (Matrix.of a)ᵀ).toEuclideanLin (WithLp.toLp 2 (Matrix.of a *ᵥ α))
      have h1 : δ a f ≤ ‖WithLp.toLp 2 f - w‖ := by
        rw [hδ, Submodule.starProjection_minimal]
        exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
          (⟨w, LinearMap.mem_range_self _ _⟩ : LinearMap.range _)
      have h2 : ‖WithLp.toLp 2 f - w‖ ^ 2 =
          ∑ i, (∑ m, (∑ d, X i d * a m d) * (∑ e, a m e * α e) - f i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine sum_congr rfl fun i _ => ?_
        simp only [w, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul]
        ring
      rw [← h2]
      exact pow_le_pow_left₀ (by rw [hδ]; exact norm_nonneg _) h1 2
    -- Measurability, integrability and independence.
    have hAm : Measurable A :=
      Measurable.of_eval fun m => Measurable.of_eval fun d => hA m d
    have hξm : AEMeasurable ξ P :=
      AEMeasurable.of_eval fun i => (hξ i).aestronglyMeasurable.aemeasurable
    have hpair : AEMeasurable (fun ω => (A ω, ξ ω)) P := hAm.aemeasurable.prodMk hξm
    have hmap : P.map (fun ω => (A ω, ξ ω)) = (P.map A).prod (P.map ξ) :=
      (indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable hξm).mp hind
    have hT := fun i => proj_moment hA hAind hA0 hA2 hA4 hA4le hM (X i) α (f i)
    have hTsum : Integrable (fun ω =>
        ∑ i, (∑ m, (∑ d, X i d * A ω m d) * (∑ e, A ω m e * α e) - f i) ^ 2) P :=
      integrable_finsetSum _ fun i _ => (hT i).1
    have hδint : Integrable (fun ω => δ (A ω) f ^ 2) P :=
      hTsum.mono' ((hδf.comp hAm).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hδle (A ω))
    have hΦint : Integrable (fun ω => Φ (A ω, ξ ω)) P := by
      have hsum : Integrable (fun ω => ∑ i, ξ ω i ^ 2) P :=
        integrable_finsetSum _ fun i _ => (hξ i).integrable_sq
      refine Integrable.mono' (hsum.add hδint) (hΦm.comp_aemeasurable hpair).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [hΦa, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h := norm_proj_sq (LinearMap.range (X * (Matrix.of (A ω))ᵀ).toEuclideanLin)
        (WithLp.toLp 2 (ξ ω))
      have e : ‖WithLp.toLp 2 (ξ ω)‖ ^ 2 = ∑ i, ξ ω i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
      rw [e] at h
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ‖WithLp.toLp 2 (ξ ω) -
        (LinearMap.range (X * (Matrix.of (A ω))ᵀ).toEuclideanLin).starProjection
          (WithLp.toLp 2 (ξ ω))‖]
    have hΦprod : Integrable Φ ((P.map A).prod (P.map ξ)) := by
      rw [← hmap]
      exact (integrable_map_measure hΦm.aestronglyMeasurable hpair).mpr hΦint
    have hinner : ∀ a, ∫ e, Φ (a, e) ∂(P.map ξ) = ∫ ω, Φ (a, ξ ω) ∂P := fun a =>
      integral_map hξm (hΦm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    -- The expected loss.
    have hE : ∫ ω, Φ (A ω, ξ ω) ∂P ≤ σ ^ 2 * M + ∑ i, ((∑ d, X i d * α d - f i) ^ 2 +
        ((∑ d, X i d ^ 2) * (∑ d, α d ^ 2) + (∑ d, X i d * α d) ^ 2) / M) := by
      calc ∫ ω, Φ (A ω, ξ ω) ∂P = ∫ p, Φ p ∂(P.map fun ω => (A ω, ξ ω)) :=
            (integral_map hpair hΦm.aestronglyMeasurable).symm
        _ = ∫ a, ∫ e, Φ (a, e) ∂(P.map ξ) ∂(P.map A) := by rw [hmap, integral_prod _ hΦprod]
        _ ≤ ∫ a, (σ ^ 2 * M + δ a f ^ 2) ∂(P.map A) := by
            refine integral_mono hΦprod.integral_prod_left ((integrable_const _).add
              ((integrable_map_measure (hδf.pow_const 2).aestronglyMeasurable
                hAm.aemeasurable).mpr hδint)) fun a => ?_
            rw [hinner]
            exact (hnoise a).2
        _ = ∫ ω, (σ ^ 2 * M + δ (A ω) f ^ 2) ∂P :=
            integral_map hAm.aemeasurable
              (measurable_const.add (hδf.pow_const 2)).aestronglyMeasurable
        _ = σ ^ 2 * M + ∫ ω, δ (A ω) f ^ 2 ∂P := by
            rw [integral_add (integrable_const _) hδint, integral_const, probReal_univ,
              one_smul]
        _ ≤ σ ^ 2 * M + ∫ ω,
              ∑ i, (∑ m, (∑ d, X i d * A ω m d) * (∑ e, A ω m e * α e) - f i) ^ 2 ∂P := by
            exact add_le_add le_rfl (integral_mono hδint hTsum fun ω => hδle (A ω))
        _ = σ ^ 2 * M + ∑ i, ∫ ω,
              (∑ m, (∑ d, X i d * A ω m d) * (∑ e, A ω m e * α e) - f i) ^ 2 ∂P := by
            rw [integral_finsetSum _ fun i _ => (hT i).1]
        _ ≤ _ := by
            gcongr with i
            exact (hT i).2
    have hfun : (fun ω => (∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - f i) ^ 2) / N) =
        fun ω => Φ (A ω, ξ ω) / N := funext fun ω => by rw [hloss]
    rw [hfun, integral_div]
    refine (div_le_div_of_nonneg_right hE (Nat.cast_nonneg N)).trans_eq ?_
    have e : ∀ i, (∑ d, X i d * α d - f i) ^ 2 +
        ((∑ d, X i d ^ 2) * (∑ d, α d ^ 2) + (∑ d, X i d * α d) ^ 2) / M =
        ((X *ᵥ α) i - f i) ^ 2 + ((∑ d, α d ^ 2) * ∑ d, X i d ^ 2 + (X *ᵥ α) i ^ 2) / M :=
      fun i => by
        simp only [Matrix.mulVec, dotProduct]
        ring
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← sum_div]
    ring
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set a2 := ∑ d, α d ^ 2 with ha2
  set Sx := ∑ i, ∑ d, X i d ^ 2 with hSx
  -- The well-specified bound.
  have hwell : f = X *ᵥ α →
      ∫ ω, (∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - f i) ^ 2) / N ∂P ≤
        σ ^ 2 * M / N + 2 * a2 * (Sx / N) / M := by
    intro hf
    refine hgen.trans ?_
    have hbias : ∑ i, ((X *ᵥ α) i - f i) ^ 2 = 0 := by simp [hf]
    have hcs : ∀ i, (X *ᵥ α) i ^ 2 ≤ a2 * ∑ d, X i d ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun d => X i d) α
      simp only [Matrix.mulVec, dotProduct, ha2]
      linarith
    have hvar : ∑ i, (a2 * ∑ d, X i d ^ 2 + (X *ᵥ α) i ^ 2) ≤ 2 * a2 * Sx := by
      rw [hSx, mul_sum]
      exact sum_le_sum fun i _ => by linarith [hcs i]
    rw [hbias, zero_div, add_zero]
    have e : 2 * a2 * (Sx / N) / M = 2 * a2 * Sx / (M * N) := by
      ring
    rw [e]
    gcongr
  refine ⟨hgen, hwell, fun hf hσ hlo hhi => (hwell hf).trans ?_⟩
  -- The tuned bound: both terms are at most `σ ‖α‖ √(2 S / N)`.
  set r := √a2 with hr
  rcases eq_or_lt_of_le hN with hN0 | hNpos
  · simp [← hN0]
  set S := Sx / N with hS
  have hS0 : 0 ≤ S := div_nonneg (sum_nonneg fun i _ => sum_nonneg fun d _ => sq_nonneg _) hN
  set u := √(2 * S / N) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * S / N := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = a2 := Real.sq_sqrt (sum_nonneg fun d _ => sq_nonneg _)
  have hsq : √(2 * S * N) = u * N := by
    rw [show 2 * S * N = (2 * S / N) * N ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hN]
  rw [hsq] at hlo hhi
  have hkey : 2 * a2 * S = (r * u) ^ 2 * N := by
    rw [mul_pow, hr2, hu2]
    field_simp
  rw [hkey]
  have h1 : σ ^ 2 * M / N ≤ σ * (r * u) + σ ^ 2 / N := by
    rw [div_le_iff₀ hNpos]
    calc σ ^ 2 * M ≤ σ ^ 2 * (r * (u * N) / σ + 1) :=
          mul_le_mul_of_nonneg_left hhi (sq_nonneg σ)
      _ = (σ * (r * u) + σ ^ 2 / N) * N := by field_simp
  have h2 : (r * u) ^ 2 * N / M ≤ σ * (r * u) := by
    rcases eq_or_lt_of_le (mul_nonneg hr0 hu0) with h0 | hpos
    · rw [← h0]
      simp
    · rw [div_le_iff₀ hMr]
      calc (r * u) ^ 2 * N = σ * (r * u) * (r * (u * N) / σ) := by
            field_simp
        _ ≤ σ * (r * u) * M := mul_le_mul_of_nonneg_left hlo (by positivity)
  linarith

end Cslib.MachineLearning.RandomProjectionLeastSquares
