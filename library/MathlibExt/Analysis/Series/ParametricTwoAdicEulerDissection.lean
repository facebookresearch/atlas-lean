/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Real parametric dissection of the Euler product

Split each positive Euler product into residue classes modulo a base `b ≥ 2`. In logarithms,
a factor of the parametric dissection is the difference of two successive weighted Euler
logarithms. The dyadic case gives a common summable bound for every base at each real
parameter, including negative ones.

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 19, equation (150).
-/

open Filter
open scoped Topology

namespace MetaMathlibExt
namespace parametricEulerDissectionProof

private def term (a r : ℝ) (k : ℕ) : ℝ := 1 - a * r ^ k

private noncomputable def logProduct (a r : ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (term a r k)

private theorem term_pos {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (k : ℕ) : 0 < term a r k := by
  have h : a * r ^ k ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hr hr₁)
  dsimp [term]
  linarith

private theorem summable_log_term (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℕ => Real.log (term a r k) := by
  have h := (summable_geometric_of_lt_one hr hr₁).mul_left (-a)
  simpa only [term, neg_mul, sub_eq_add_neg] using Real.summable_log_one_add_of_summable h

private theorem tprod_term_eq_exp {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hr : 0 ≤ r)
    (hr₁ : r < 1) : (∏' k : ℕ, term a r k) = Real.exp (logProduct a r) := by
  exact (Real.rexp_tsum_eq_tprod (term_pos ha ha₁ hr hr₁.le)
    (summable_log_term a hr hr₁)).symm

-- Uniformly for `x ≤ q`, the negative logarithm is bounded by a multiple of `x`.
private theorem log_one_sub_bound {q x : ℝ} (hq : q < 1) (hx : 0 ≤ x) (hxq : x ≤ q) :
    ‖Real.log (1 - x)‖ ≤ x / (1 - q) := by
  have hx' : 0 < 1 - x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hx'.le (by linarith)), ← Real.log_inv]
  calc
    Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
    _ = x / (1 - x) := by field_simp [hx'.ne']; ring
    _ ≤ x / (1 - q) := div_le_div_of_nonneg_left hx (by linarith) (by linarith)

private theorem logProduct_bound {q r : ℝ} (hq : q < 1) (hr : 0 ≤ r) (hrq : r ≤ q) :
    ‖logProduct r r‖ ≤ (1 - q)⁻¹ ^ 2 * r := by
  have hr₁ : r < 1 := hrq.trans_lt hq
  have hg := (summable_geometric_of_lt_one hr hr₁).mul_left (r / (1 - q))
  have hpoint (k : ℕ) : ‖Real.log (term r r k)‖ ≤ (r / (1 - q)) * r ^ k := by
    rw [div_mul_eq_mul_div]
    exact log_one_sub_bound hq (mul_nonneg hr (pow_nonneg hr _))
      ((mul_le_of_le_one_right hr (pow_le_one₀ hr hr₁.le)).trans hrq)
  calc
    ‖logProduct r r‖ ≤ ∑' k : ℕ, (r / (1 - q)) * r ^ k :=
      tsum_of_norm_bounded hg.hasSum hpoint
    _ = (r / (1 - q)) * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr₁]
    _ ≤ (r / (1 - q)) * (1 - q)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hr (by linarith))
      exact inv_anti₀ (by linarith) (by linarith)
    _ = _ := by rw [div_eq_mul_inv]; ring

-- The last residue class consists of multiples of b, hence gives the next Euler logarithm.
private theorem logProduct_split {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (b : ℕ) (hb : 0 < b) :
    logProduct r r = (∑ i ∈ Finset.range (b - 1), logProduct (r ^ (i + 1)) (r ^ b)) +
      logProduct (r ^ b) (r ^ b) := by
  have : NeZero b := ⟨hb.ne'⟩
  let e := (Equiv.prodComm (Fin b) ℕ).trans (Nat.divModEquiv b).symm
  have h := e.hasSum_iff.mpr (summable_log_term r hr hr₁).hasSum
  let g (i : ℕ) := logProduct (r ^ (i + 1)) (r ^ b)
  have hf := h.prod_fiberwise (g := fun i => g i.val) (by
    intro i
    have hpow := pow_lt_one₀ hr hr₁ hb.ne'
    apply (summable_log_term (r ^ (i.val + 1)) (pow_nonneg hr _) hpow).hasSum.congr_fun
    intro n
    change Real.log (1 - r * r ^ (n * b + i.val)) =
      Real.log (1 - r ^ (i.val + 1) * (r ^ b) ^ n)
    rw [pow_add, Nat.mul_comm n b, pow_mul, pow_succ]
    congr 1
    ring)
  have v := hf.unique (hasSum_fintype _)
  rw [← Finset.sum_range g] at v
  have last := Finset.sum_range_succ g (b - 1)
  simp only [Nat.sub_add_cancel hb, g] at last
  exact v.trans last

private def dyadic (q : ℝ) (j : ℕ) : ℝ := q ^ (2 ^ j : ℕ)

private theorem dyadic_succ (q : ℝ) (j : ℕ) : dyadic q (j + 1) = dyadic q j ^ 2 := by
  rw [dyadic, pow_succ (2 : ℕ), pow_mul, dyadic]

private theorem dyadic_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (j : ℕ) :
    dyadic q j ≤ q := by
  simpa only [dyadic, pow_one] using pow_le_pow_of_le_one hq₀ hq₁
    (Nat.succ_le_iff.mpr (show 0 < (2 : ℕ) ^ j by positivity))

-- The ratio of neighboring bounds is `|p| * q^(2^j)`, tending to zero for every real `p`.
private theorem summable_dyadic_majorant {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (p : ℝ) :
    Summable fun j : ℕ => |p| ^ j * dyadic q j := by
  have hlim : Tendsto (fun j : ℕ => |p| * q ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁)
  have hsmall := hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hsmall] with j hj
  have hnonneg (n : ℕ) : 0 ≤ |p| ^ n * dyadic q n :=
    mul_nonneg (pow_nonneg (abs_nonneg p) _) (pow_nonneg hq₀ _)
  have hqj : dyadic q j ≤ q ^ j :=
    pow_le_pow_of_le_one hq₀ hq₁.le (show j < 2 ^ j from Nat.lt_two_pow_self).le
  have hj' : |p| * dyadic q j ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hqj (abs_nonneg p)).trans hj.le
  simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  calc
    |p| ^ (j + 1) * dyadic q (j + 1) = (|p| * dyadic q j) * (|p| ^ j * dyadic q j) := by
      rw [pow_succ, dyadic_succ]; ring
    _ ≤ 1 / 2 * (|p| ^ j * dyadic q j) := mul_le_mul_of_nonneg_right hj' (hnonneg j)

private noncomputable def weightedLog (b : ℕ) (q p : ℝ) (j : ℕ) : ℝ :=
  p ^ j * logProduct (q ^ b ^ j) (q ^ b ^ j)

private theorem summable_weightedLog {b : ℕ} (hb : 2 ≤ b) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (p : ℝ) : Summable (weightedLog b q p) := by
  apply ((summable_dyadic_majorant hq₀ hq₁ p).mul_left ((1 - q)⁻¹ ^ 2)).of_norm_bounded
  intro j
  have hle : q ^ b ^ j ≤ dyadic q j :=
    pow_le_pow_of_le_one hq₀ hq₁.le (Nat.pow_le_pow_left hb j)
  rw [weightedLog, norm_mul, norm_pow, Real.norm_eq_abs p, mul_left_comm ((1 - q)⁻¹ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (logProduct_bound hq₁ (pow_nonneg hq₀ _) (hle.trans (dyadic_le hq₀ hq₁.le j))).trans
    (mul_le_mul_of_nonneg_left hle (sq_nonneg _))

-- The logarithm of one dissection factor is the difference of consecutive weighted logs.
private theorem factor_eq_exp {b : ℕ} (hb : 0 < b) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (p : ℝ) (j : ℕ) :
    ((∏ i ∈ Finset.range (b - 1), ∏' k : ℕ, term (q ^ ((i + 1) * b ^ j)) (q ^ b ^ (j + 1)) k) /
        (∏' k : ℕ, term (q ^ b ^ (j + 1)) (q ^ b ^ (j + 1)) k) ^ (p - 1)) ^ (p ^ j) =
      Real.exp (weightedLog b q p j - weightedLog b q p (j + 1)) := by
  let r := q ^ b ^ j
  have hr₀ : 0 ≤ r := (pow_pos hq₀ _).le
  have hr₁ : r < 1 := pow_lt_one₀ hq₀.le hq₁ (pow_pos hb j).ne'
  have hs₀ := pow_nonneg hr₀ b
  have hs₁ := pow_lt_one₀ hr₀ hr₁ hb.ne'
  have hnum : (∏ i ∈ Finset.range (b - 1), ∏' k : ℕ, term (q ^ ((i + 1) * b ^ j)) (r ^ b) k) =
      Real.exp (∑ i ∈ Finset.range (b - 1), logProduct (r ^ (i + 1)) (r ^ b)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mul_comm (i + 1), pow_mul]
    exact tprod_term_eq_exp (pow_nonneg hr₀ _) (pow_lt_one₀ hr₀ hr₁ (Nat.succ_ne_zero i)) hs₀ hs₁
  unfold weightedLog
  rw [show q ^ b ^ (j + 1) = r ^ b by rw [pow_succ b, pow_mul], hnum,
    tprod_term_eq_exp hs₀ hs₁ hs₀ hs₁, ← Real.exp_mul, ← Real.exp_sub, ← Real.exp_mul,
    logProduct_split hr₀ hr₁ b hb, pow_succ p]
  congr 1
  ring

end parametricEulerDissectionProof

open parametricEulerDissectionProof in
/-- **Parametric Euler dissection in any base.** For a natural number $b \ge 2$ and real
numbers $q,p$ with $0 < q < 1$, put $r_j = q^{b^j}$ and
$(x;y)_\infty = \prod_{k \ge 0}(1 - x y^k)$. Then
$$\prod_{j \ge 0}\left(\frac{\prod_{i=1}^{b-1}(r_j^i;r_{j+1})_\infty}
{(r_{j+1};r_{j+1})_\infty^{p-1}}\right)^{p^j} = (q;q)_\infty,$$
where the products are unconditional and the outer powers are real. -/
public theorem tprod_qPochhammer_baseAdic_parametric (b : ℕ) (hb : 2 ≤ b) (q p : ℝ)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏ i ∈ Finset.range (b - 1), ∏' k : ℕ,
          (1 - q ^ ((i + 1) * b ^ j) * (q ^ b ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ b ^ (j + 1) * (q ^ b ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k) := by
  have hw := (summable_weightedLog hb hq₀.le hq₁ p).hasSum
  have hd := hw.sub ((hasSum_nat_add_iff' 1).mpr hw)
  rw [sub_sub_cancel, Finset.sum_range_one] at hd
  refine (tprod_congr (factor_eq_exp (by omega : 0 < b) hq₀ hq₁ p)).trans ?_
  refine hd.rexp.tprod_eq.trans ?_
  simpa only [weightedLog, term, pow_zero, pow_one, one_mul] using
    (tprod_term_eq_exp hq₀.le hq₁ hq₀.le hq₁).symm

/-- **Parametric 2-adic dissection of the Euler function for real q.** Let $q$ and $p$ be real
numbers with $0 < q < 1$, and write $(a; r)_\infty = \prod_{k \ge 0} (1 - a r^k)$ for real $a$
and $r$ (an unconditional infinite product). Then, with real exponents $p - 1$ and $p^j$,
$$\prod_{j \ge 0} \left( \frac{(q^{2^j}; q^{2^{j+1}})_\infty}
{(q^{2^{j+1}}; q^{2^{j+1}})_\infty^{\,p-1}} \right)^{p^j} = (q; q)_\infty.$$

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 19, second display, real case (`jis-2024-24.5.5-prop-19`). -/
public theorem tprod_qPochhammer_twoAdic_parametric (q p : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 2 ^ j * (q ^ 2 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 2 ^ (j + 1) * (q ^ 2 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k) := by
  simpa only [show 2 - 1 = (1 : ℕ) by decide, Finset.prod_range_one, zero_add, one_mul] using
    tprod_qPochhammer_baseAdic_parametric 2 (by decide) q p hq₀ hq₁

end MetaMathlibExt
