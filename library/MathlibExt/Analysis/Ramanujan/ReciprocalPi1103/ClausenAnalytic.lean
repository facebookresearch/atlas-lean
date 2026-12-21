/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.HypergeometricCoefficients
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ClausenFormal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clausen's relation for `₂F₁(1/4, 3/4; 1; x)` on the real line

For real `x` with `(1 - √2)/2 < x < 1/2`,
`₂F₁(1/4, 3/4; 1; x)² = ₃F₂(1/2, 1/4, 3/4; 1, 1; 4x(1 - x))`
(`clausen_relation`). Here `₂F₁` is Mathlib's `ordinaryHypergeometric` and `₃F₂` is the sum of
the generalized hypergeometric series `generalizedHypergeometricSeries {1/2, 1/4, 3/4} {1, 1}`;
on this interval `|x| < 1` and `|4x(1 - x)| < 1`, so both are sums of absolutely convergent
series.

The formal identity `powerSeries_clausen` gives the equality for `0 < x < 1/5`, where the
double series is absolutely convergent; the identity theorem for real analytic functions then
extends it to the whole interval.
-/

@[expose] public section

open PowerSeries Nat Filter Topology Set MetaMathlibExt.GeneralizedHypergeometric
namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

open scoped Ramanujan1103

namespace Clausen1103

noncomputable section

/-! ### The power series of the formal identity -/

/- The power series of `₂F₁(1/4, 3/4; 1; ·)`. -/
private def fSer : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1)

/- The substituted polynomial `y = 4X(1 - X)`. -/
private def ySer : ℝ⟦X⟧ := 4 * PowerSeries.X * (1 - PowerSeries.X)

private lemma hasSubst_y : HasSubst ySer :=
  HasSubst.of_constantCoeff_zero' (by simp [ySer])

/- The pulled back series `G(4X(1 - X))`. -/
private def VSer : ℝ⟦X⟧ := (PowerSeries.mk ramanujanCoeff).subst ySer

private lemma fSer_sq_eq : fSer * fSer = VSer := by
  rw [← sq]
  exact powerSeries_clausen

/-! ### The series of `₂F₁(1/4, 3/4; 1; ·)` -/

/- Mathlib's hypergeometric series for the parameters `1/4, 3/4, 1`. -/
private abbrev Fp : FormalMultilinearSeries ℝ ℝ ℝ :=
  ordinaryHypergeometricSeries ℝ (1 / 4 : ℝ) (3 / 4) 1

private lemma Fp_radius : Fp.radius = 1 := by
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

private lemma Fp_apply (x : ℝ) (n : ℕ) :
    (Fp n fun _ => x) = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n := by
  rw [Fp, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma mem_eball_of_abs_lt {x : ℝ} {r : ENNReal} (hr : 1 ≤ r) (hx : |x| < 1) :
    x ∈ Metric.eball (0 : ℝ) r := by
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
  exact lt_of_lt_of_le (by rwa [ENNReal.ofReal_lt_one]) hr

private lemma F_eq_tsum (x : ℝ) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x =
      ∑' n, ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n := by
  change Fp.sum x = _
  simp only [FormalMultilinearSeries.sum, Fp_apply]

private lemma summable_norm_A (x : ℝ) (hx : |x| < 1) :
    Summable fun n => ‖ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n‖ := by
  have := Fp.summable_norm_apply (x := x) (mem_eball_of_abs_lt (by rw [Fp_radius]) hx)
  simpa only [Fp_apply] using this

private lemma F_sq_eq_tsum (x : ℝ) (hx : |x| < 1) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      ∑' m, coeff m (fSer * fSer) * x ^ m := by
  rw [F_eq_tsum, sq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_A x hx)
      (summable_norm_A x hx)]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : p.1 + p.2 = m := by simpa using hp
  simp only [fSer, coeff_mk]
  rw [← hp, pow_add]
  ring

/-! ### Polynomials evaluated through their coefficients -/

private lemma hasSum_coe_poly (P : Polynomial ℝ) (x : ℝ) :
    HasSum (fun m => coeff m (P : ℝ⟦X⟧) * x ^ m) (P.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  have : HasSum (fun m => coeff m (P : ℝ⟦X⟧) * x ^ m)
      (∑ m ∈ Finset.range (P.natDegree + 1), coeff m (P : ℝ⟦X⟧) * x ^ m) :=
    hasSum_sum_of_ne_finset_zero ?_
  · simpa only [Polynomial.coeff_coe] using this
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    simp [Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m)]

/- `4X - 4X²` as a polynomial (it equals `4X(1 - X)`). -/
private def yPoly : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X - Polynomial.C 4 * Polynomial.X ^ 2

/- `4X + 4X²` as a polynomial (coefficientwise absolute value of `yPoly`). -/
private def yAbsPoly : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2

private lemma yPoly_coe : (yPoly : ℝ⟦X⟧) = ySer := by
  simp only [yPoly, ySer, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_pow]
  rw [map_ofNat]
  ring

private lemma abs_coeff_y_le (n : ℕ) : |coeff n ySer| ≤ coeff n (yAbsPoly : ℝ⟦X⟧) := by
  rw [← yPoly_coe, Polynomial.coeff_coe, Polynomial.coeff_coe]
  rcases n with _ | _ | _ | n <;>
    simp [yPoly, yAbsPoly, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/- Coefficients of powers are dominated by the powers of a dominating series. -/
private lemma abs_coeff_pow_le (p q : ℝ⟦X⟧) (h : ∀ n, |coeff n p| ≤ coeff n q) (d : ℕ) :
    ∀ m, |coeff m (p ^ d)| ≤ coeff m (q ^ d) := by
  induction d with
  | zero =>
    intro m
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ d ih =>
    intro m
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (ih _))

private lemma coeff_ySer_pow_eq_zero {d m : ℕ} (h : m < d) : coeff m (ySer ^ d) = 0 := by
  have : ySer = PowerSeries.X * (4 - 4 * PowerSeries.X) := by simp only [ySer]; ring
  rw [this, mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

/-! ### The rearrangement for small `x` -/

private lemma rhs_small (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5) :
    ∑' d, ramanujanCoeff d * (4 * x * (1 - x)) ^ d = ∑' m, coeff m VSer * x ^ m := by
  set s : ℕ → ℕ → ℝ := fun d m => ramanujanCoeff d * (coeff m (ySer ^ d) * x ^ m) with hs
  set g : ℕ → ℕ → ℝ :=
    fun d m => ramanujanCoeff d * (coeff m ((yAbsPoly : ℝ⟦X⟧) ^ d) * x ^ m) with hg
  have hrow : ∀ d, HasSum (s d) (ramanujanCoeff d * (4 * x * (1 - x)) ^ d) := by
    intro d
    have := (hasSum_coe_poly (yPoly ^ d) x).mul_left (ramanujanCoeff d)
    simp only [Polynomial.coe_pow, yPoly_coe, Polynomial.eval_pow] at this
    convert this using 2
    simp [yPoly]; ring
  have hgrow : ∀ d, HasSum (g d) (ramanujanCoeff d * (4 * x + 4 * x ^ 2) ^ d) := by
    intro d
    have := (hasSum_coe_poly (yAbsPoly ^ d) x).mul_left (ramanujanCoeff d)
    simp only [Polynomial.coe_pow, Polynomial.eval_pow] at this
    convert this using 2
    simp [yAbsPoly]
  have hbound : ∀ d m, ‖s d m‖ ≤ g d m := by
    intro d m
    simp only [hs, hg, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Ramanujan1103.ramanujanCoeff_nonneg d),
      abs_of_nonneg (pow_nonneg hx0.le m)]
    gcongr
    · exact Ramanujan1103.ramanujanCoeff_nonneg d
    · exact abs_coeff_pow_le _ _ abs_coeff_y_le d m
  have hg0 : 0 ≤ Function.uncurry g := by
    intro p
    exact (norm_nonneg _).trans (hbound p.1 p.2)
  have hr0 : 0 ≤ 4 * x + 4 * x ^ 2 := by positivity
  have hr1 : 4 * x + 4 * x ^ 2 < 1 := by nlinarith
  have hgsum : Summable (Function.uncurry g) := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun d => (hgrow d).summable, ?_⟩
    simp only [Function.uncurry_apply_pair, fun d => (hgrow d).tsum_eq]
    refine Summable.of_nonneg_of_le
      (fun d => mul_nonneg (Ramanujan1103.ramanujanCoeff_nonneg d) (pow_nonneg hr0 d))
      (fun d => ?_) (summable_geometric_of_lt_one hr0 hr1)
    calc ramanujanCoeff d * (4 * x + 4 * x ^ 2) ^ d ≤ 1 * (4 * x + 4 * x ^ 2) ^ d :=
          mul_le_mul_of_nonneg_right (Ramanujan1103.ramanujanCoeff_le_one d) (pow_nonneg hr0 d)
      _ = _ := one_mul _
  have hssum : Summable (Function.uncurry s) :=
    Summable.of_norm_bounded hgsum (fun p => hbound p.1 p.2)
  calc ∑' d, ramanujanCoeff d * (4 * x * (1 - x)) ^ d = ∑' d, ∑' m, s d m :=
        tsum_congr fun d => (hrow d).tsum_eq.symm
    _ = ∑' m, ∑' d, s d m := (hssum.tsum_comm).symm
    _ = ∑' m, coeff m VSer * x ^ m := by
      refine tsum_congr fun m => ?_
      have hz : ∀ d ∉ Finset.range (m + 1), s d m = 0 := by
        intro d hd
        simp only [Finset.mem_range, not_lt] at hd
        simp [hs, coeff_ySer_pow_eq_zero (by omega : m < d)]
      rw [tsum_eq_sum hz, VSer, coeff_subst' hasSubst_y,
        finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), Finset.sum_mul]
      · refine Finset.sum_congr rfl fun d _ => ?_
        simp [hs, smul_eq_mul]; ring
      · intro d hd
        simp only [Function.mem_support] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hcon
        exact hd (by rw [coeff_ySer_pow_eq_zero (by omega), smul_zero])

/- Clausen's relation near `0`. -/
private theorem clausen_small (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      ∑' d, ramanujanCoeff d * (4 * x * (1 - x)) ^ d := by
  rw [F_sq_eq_tsum x (by rw [abs_lt]; constructor <;> linarith), fSer_sq_eq, rhs_small x hx0 hx1]

/-! ### Analytic continuation -/

/- The series of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
private abbrev Gp : FormalMultilinearSeries ℝ ℝ ℝ :=
  generalizedHypergeometricSeries (A := ℝ) ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ)
    ({1, 1} : Multiset ℝ)

private lemma one_le_Gp_radius : 1 ≤ Gp.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [Gp, generalizedHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm,
    Real.norm_eq_abs, abs_of_nonneg (Ramanujan1103.ramanujanCoeff_nonneg n)]
  have hr' : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
  calc ramanujanCoeff n * (r : ℝ) ^ n ≤ 1 * 1 :=
        mul_le_mul (Ramanujan1103.ramanujanCoeff_le_one n) (pow_le_one₀ r.2 hr'.le)
          (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- **Clausen's relation for $_2F_1(1/4, 3/4; 1)$.** For every real $x$ with
$(1 - \sqrt{2})/2 < x < 1/2$,
$$
{}_2F_1\Bigl(\tfrac14, \tfrac34; 1; x\Bigr)^2
  = {}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; 4x(1-x)\Bigr).
$$
Here ${}_2F_1$ is `ordinaryHypergeometric`, and ${}_3F_2(a; b; z)$ is the sum at $z$ of the
generalized hypergeometric series with upper parameters $a$ and lower parameters $b$, that is,
$$
{}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; z\Bigr)
  = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} z^n,
$$
with $(y)_n = y(y+1)\cdots(y+n-1)$ the rising factorial. On this interval $|x| < 1$ and
$|4x(1-x)| < 1$, so both sides are sums of absolutely convergent series; the interval is the set
of real $x < 1/2$ with $|4x(1-x)| < 1$.

Source: J. Guillera, "The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials", arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$, stated there for
$\operatorname{Re} x < 1/2$). -/
theorem clausen_relation (x : ℝ) (hx0 : (1 - Real.sqrt 2) / 2 < x) (hx1 : x < 1 / 2) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      (generalizedHypergeometricSeries (A := ℝ) ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ)
        ({1, 1} : Multiset ℝ)).sum (4 * x * (1 - x)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3 : Real.sqrt 2 < 3 := by nlinarith
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  set U := Ioo ((1 - Real.sqrt 2) / 2) (1 / 2 : ℝ) with hU
  have hyr : ∀ t ∈ U, |4 * t * (1 - t)| < 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hneg : (2 * t - 1 - Real.sqrt 2) * (2 * t - 1 + Real.sqrt 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [abs_lt]; constructor <;> nlinarith
  have htr : ∀ t ∈ U, |t| < 1 := by
    intro t ht
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hF :
      AnalyticOnNhd ℝ (fun t : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 t ^ 2) U := by
    intro t ht
    have hb := Fp.hasFPowerSeriesOnBall (by rw [Fp_radius]; exact zero_lt_one)
    exact (hb.analyticAt_of_mem (mem_eball_of_abs_lt (by rw [Fp_radius]) (htr t ht))).pow 2
  have hG : AnalyticOnNhd ℝ (fun t : ℝ => Gp.sum (4 * t * (1 - t))) U := by
    intro t ht
    have hb := Gp.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one one_le_Gp_radius)
    have h1 : AnalyticAt ℝ Gp.sum (4 * t * (1 - t)) :=
      hb.analyticAt_of_mem (mem_eball_of_abs_lt one_le_Gp_radius (hyr t ht))
    have h2 : AnalyticAt ℝ (fun t : ℝ => 4 * t * (1 - t)) t := by fun_prop
    exact AnalyticAt.comp (f := fun t : ℝ => 4 * t * (1 - t)) h1 h2
  have hev : (fun t : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 t ^ 2) =ᶠ[𝓝 (1 / 10 : ℝ)]
      (fun t : ℝ => Gp.sum (4 * t * (1 - t))) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1 / 5)] with t ht
    rw [clausen_small t ht.1 ht.2, Ramanujan1103.ramanujanSeries_eq_tsum]
  have h10 : (1 / 10 : ℝ) ∈ U := ⟨by linarith, by norm_num⟩
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ioo h10 hev ⟨hx0, hx1⟩

end

end Clausen1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
