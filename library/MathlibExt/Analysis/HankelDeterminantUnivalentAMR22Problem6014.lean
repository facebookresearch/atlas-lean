/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.Analysis.TaylorCoeffAtZero
public import MathlibExt.Analysis.UnivalentClassSSharedDefs
import MathlibExt.Analysis.Complex.HankelMomentBound
import MathlibExt.Analysis.Complex.UnivalentAnchorEstimate
import MathlibExt.Analysis.Complex.UnivalentMomentCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Analysis.HankelDeterminantUnivalentAMR22Problem6014Wanted

/-!
# Hankel determinants of normalized univalent functions

Write the coefficients as disk moments. On the resulting product integral, the squared
Vandermonde cancels the pairwise losses in the simultaneous evaluation bound. The weighted
local moment estimate then gives an exponent gain for each row.

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 6.14. UnsolvedMath record UM-02306014 (`AMR-022-6014`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Class `S` is `IsNormalizedUnivalent` (`MathlibExt.Analysis.UnivalentClassSSharedDefs`): holomorphic
and injective on the unit disc with `f 0 = 0` and `f' 0 = 1`; `a_n = f⁽ⁿ⁾(0)/n!` is `taylorCoeff`
from `MathlibExt.Analysis.TaylorCoeffAtZero`, shared with Problem 6.9.
The target is the theorem of Pommerenke that the list's Update 6.14 records as the answer:
`A_n^{(k)} = O(n^{3/2-k/2-kβ})` for every `k ≥ 2` with one constant `β > 1/4000`, the `O`-constant
depending on `f` and `k`. Taking `k`-th roots it gives `j_k = 3/(2k) - 1/2 - β`, which is below
`-1/2` once `k > 3/(2β)`; that consequence is not stated as a separate target.
-/

open MathlibExt.Analysis.UnivalentClassSShared
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

/-- The Hankel determinant `A_n^{(k)} = det (a_{n+i+j})_{0 ≤ i, j < k}` of the Taylor coefficients
`a_n = taylorCoeff f n = f⁽ⁿ⁾(0) / n!` of `f`. -/
noncomputable def hankelDet (f : ℂ → ℂ) (k n : ℕ) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin k => taylorCoeff f (n + i + j))

/-- Pommerenke's Hankel determinant bound (Hayman–Lingham Update 6.14): there is a constant
`β > 1/4000` such that for every `k ≥ 2` and every `f ∈ S`, `A_n^{(k)} = O(n^{3/2 - k/2 - kβ})` as
`n → ∞`. -/
def hankelDeterminantBound : Prop :=
  ∃ β : ℝ, 1 / 4000 < β ∧ ∀ k : ℕ, 2 ≤ k → ∀ f : ℂ → ℂ, IsNormalizedUnivalent f →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖hankelDet f k n‖ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - k / 2 - k * β)

open Metric MeasureTheory Filter Real
open scoped ComplexConjugate

local notation "δ" => (573 / 1148 : ℝ)

private lemma hankel_estimate {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f)
    {k : ℕ} (hk : 0 < k) :
    ∃ K C : ℝ, 0 < K ∧ ∀ (m : ℕ) (R L : ℝ), 1 / 2 ≤ R → R < 1 → 1 ≤ L →
      -Real.log (1 - R) = L →
      (π * (R ^ 2) ^ (2 * (m + 1 + 2 * k))) ^ k * ‖hankelDet f k (m + 1)‖ ≤
        ((42 ^ k : ℝ) ^ k) ^ 2 * rexp (L + (C + L) / (4 * δ)) *
          (K * L ^ 3 * ((m : ℝ) + 1) ^ (δ - 1)) ^ k := by
  obtain ⟨g, hg, hg0, he⟩ := Complex.exists_log_regularPart hf
  obtain ⟨K, C, hK, hc⟩ := Complex.exists_moment_density hf hg hg0 he
  refine ⟨K, C, hK, fun m R L hr hr1 hL hl => ?_⟩
  obtain ⟨ha, ⟨w, hw, hE⟩, hm⟩ := hc R L hr hr1 hL hl.le
  obtain ⟨d, hd, hn, hdi, h⟩ := hm m
  have hr0 : 0 < R := by linarith
  let V := ((42 ^ k : ℝ) ^ k) ^ 2 * rexp (L + (C + L) / (4 * δ))
  have hv : 0 ≤ V := by unfold V; positivity
  have hdn : 0 ≤ ∫ z in closedBall (0 : ℂ) (R ^ 2), d z := integral_nonneg hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdn hdi k) hv)
  refine Complex.norm_det_taylor_le_of_majorant (m := m) (k := k) hf.1
    (pow_pos hr0 2) (by nlinarith) hd fun t ht => ?_
  choose u hu htu hdu using fun i => h (t i) (ht i)
  have hvd := Complex.norm_vandermonde_sq_mul_le ha (by simp [hg0]) hk hu htu
    (by norm_num : 0 < δ) (by norm_num) hw hr1 hE
  rw [sub_eq_add_neg C, hl] at hvd
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => hdu i)) (sq_nonneg _)).trans ?_
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hvd (Finset.prod_nonneg (fun i _ => hn (t i)))

private lemma radius_lower {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    rexp (-24) ≤ ((1 - (n : ℝ)⁻¹) ^ 2) ^ (2 * (n + 2 * k)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  let R := 1 - (n : ℝ)⁻¹
  have hr : 1 / 2 ≤ R := by
    unfold R
    have h : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  have hr0 : 0 < R := by linarith
  have he : -Real.log R ≤ 2 / n := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at h
    refine h.trans ?_
    rw [inv_eq_one_div, div_sub_one hr0.ne', div_le_div_iff₀ hr0 hn0]
    have hx : (1 - R) * n = 1 := by unfold R; field_simp; ring
    linarith
  change rexp (-24) ≤ (R ^ 2) ^ (2 * (n + 2 * k))
  rw [← Real.exp_log (by positivity : 0 < (R ^ 2) ^ (2 * (n + 2 * k))), Real.exp_le_exp,
    Real.log_pow, Real.log_pow]
  push_cast
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * ((n : ℝ) + 2 * k) by positivity)
  have h' : 4 * ((n : ℝ) + 2 * k) * (2 / n) ≤ 24 := by
    rw [← mul_div_assoc, div_le_iff₀ hn0]
    linarith
  linarith

private lemma exponent_bound {k : ℕ} (hk : 2 ≤ k) :
    1 + 1 / (4 * δ) + (1 / 20000 + (δ - 1)) * k ≤ 3 / 2 - (k : ℝ) / 2 - k * (1 / 3000) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private lemma eventual_bound {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ‖hankelDet f k n‖ ≤
      B * (n : ℝ) ^ ((3 : ℝ) / 2 - k / 2 - k * (1 / 3000)) := by
  obtain ⟨K, C, hK, H⟩ := hankel_estimate hf (show 0 < k by omega)
  let A := ((42 ^ k : ℝ) ^ k) ^ 2 * rexp (C / (4 * δ)) * K ^ k
  let U := (π * rexp (-24)) ^ k
  have hA : 0 < A := by unfold A; positivity
  have hU : 0 < U := by unfold U; positivity
  refine ⟨A / U, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 20000)
  filter_upwards [eventually_ge_atTop k, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 1), ht.eventually (hlog.bound zero_lt_one)] with n hn hl hlogn
  have hn2 := hk.trans hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  let R := 1 - (n : ℝ)⁻¹
  have hr : 1 / 2 ≤ R := by
    have h : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    unfold R
    linarith
  have hr1 : R < 1 := sub_lt_self _ (by positivity)
  have hl' : -Real.log (1 - R) = Real.log n := by simp [R, Real.log_inv]
  change 1 ≤ Real.log n at hl
  have hl0 : 0 < Real.log n := by linarith
  have hp : Real.log n ^ 3 ≤ (n : ℝ) ^ (1 / 20000 : ℝ) := by
    simpa only [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.log n ^ 3), one_mul,
      abs_of_pos (by positivity : 0 < (n : ℝ) ^ (1 / 20000 : ℝ))] using hlogn
  have hb := H (n - 1) R (Real.log n) hr hr1 hl hl'
  rw [show (↑(n - 1) : ℝ) + 1 = n by rw [Nat.cast_sub (by omega)]; simp,
    Nat.sub_add_cancel (by omega : 1 ≤ n)] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀' hU]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (radius_lower hn2 hn) pi_pos.le) k) (norm_nonneg _)).trans (hb.trans ?_)
  have hexp : rexp (Real.log n + (C + Real.log n) / (4 * δ)) =
      rexp (C / (4 * δ)) * (n : ℝ) ^ (1 + 1 / (4 * δ)) := by
    rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have hx := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith) (exponent_bound hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hA.le)
  rw [Real.rpow_add hn0 (1 + 1 / (4 * δ)), Real.rpow_mul_natCast hn0.le,
    Real.rpow_add hn0 (1 / 20000) (δ - 1)]
  unfold A
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK.le)
      (show 0 ≤ (n : ℝ) ^ (δ - 1) by positivity)) k)
    (show 0 ≤ ((42 ^ k : ℝ) ^ k) ^ 2 * (rexp (C / (4 * δ)) *
      (n : ℝ) ^ (1 + 1 / (4 * δ))) by positivity) using 1
  simp only [mul_pow]
  ring

/--
**Pommerenke's Hankel determinant bound for univalent functions.**
There is a constant $\beta > 1/4000$ such that for every $k \ge 2$ and every $f$ in the class $S$ of
normalized univalent functions $f(z) = z + \sum_{n \ge 2} a_n z^n$ on the unit disc, the Hankel
determinants $A_n^{(k)}$ of the coefficients of $f$, the $k \times k$ determinants with first row
$a_n, \dots, a_{n+k-1}$ and last entry $a_{n+2k-2}$, satisfy
$|A_n^{(k)}| \le C n^{3/2 - k/2 - k\beta}$ for every $n \ge 1$, with $C$ depending on $f$ and $k$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 120. Problem 6.14: "If $f(z)$ in $S$, set" the
determinant $A_n^{(k)}$ with rows $a_n, a_{n+1}, \dots, a_{n+k-1}$ to
$a_{n+k-1}, a_{n+k}, \dots, a_{n+2k-2}$. Update 6.14: "Pommerenke [650] has proved that for
$k = 2, 3, \dots$, $A_n^{(k)} = O\big(n^{\frac32 - \frac12 k - k\beta}\big)$, as $n \to \infty$ for
some constant $\beta$, where $\beta > \frac{1}{4000}$."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 6.14 and Update 6.14, p. 120; Ch. Pommerenke, On the
Hankel determinants of univalent functions, Mathematika 14 (1967), 108–112, as cited there.
-/
public theorem hankelDeterminantBound_holds : hankelDeterminantBound := by
  refine ⟨1 / 3000, by norm_num, fun k hk f hf => ?_⟩
  obtain ⟨B, hb⟩ := eventual_bound hf hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let e : ℝ := 3 / 2 - (k : ℝ) / 2 - k * (1 / 3000)
  obtain ⟨A, hA⟩ := ((Set.finite_Iic N).image
    (fun n => ‖hankelDet f k n‖ / (n : ℝ) ^ e)).bddAbove
  refine ⟨max A B, fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rcases le_total n N with h|h
  · exact (div_le_iff₀ hp).mp ((hA (Set.mem_image_of_mem _ h)).trans (le_max_left _ _))
  · exact (hN n h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)

end MathlibExt.Analysis.HankelDeterminantUnivalentAMR22Problem6014Wanted
