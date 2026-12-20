/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.SanfordSymmetricSeries

/-!
# Lucas dilogarithm series with negative second parameter

For the roots $\alpha > 0 > \beta$ and odd $k$, use the symmetric series with
$u = \alpha^k$ and $v = (-\beta)^k$. Binet's formulas identify $u^m - v^m$ with
$\sqrt{D}\,U_{km}$ for even $m$ and $V_{km}$ for odd $m$. The normalization and parity
split follow `rogersDilog_pell_negative_series` in `BridgemanPellNegativeSeries`, here
retaining the factor $(uv)^{m-1}$ since $uv$ need not be one.
-/

open Real

namespace MetaMathlibExt

-- Homogeneous form of the symmetric series, with convergence for splitting by parity.
private theorem hasSum_rogersDilog_of_ratio {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    let L : ℝ → ℝ := fun x => (∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + log x * log (1 - x) / 2
    HasSum (fun n : ℕ => L ((u - v) ^ 2 * (u * v) ^ (n + 1) /
      (u ^ (n + 2) - v ^ (n + 2)) ^ 2)) (L (v / u)) := by
  intro L
  have hu := hv.trans hvu
  let c := u + v
  have hc : 0 < c := add_pos hu hv
  let a := (u - v) / c
  have ha₀ : 0 < a := div_pos (sub_pos.mpr hvu) hc
  have ha₁ : a < 1 := (div_lt_one hc).mpr (by dsimp only [c]; linarith)
  have hminus : 1 / 2 - a / 2 = v / c := by dsimp only [a, c]; field_simp; ring
  have hplus : 1 / 2 + a / 2 = u / c := by dsimp only [a, c]; field_simp; ring
  have hratio : (1 - a) / (1 + a) = v / u := by
    rw [← div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0) (1 - a) (1 + a),
      sub_div, add_div, hminus, hplus, div_div_div_cancel_right₀ hc.ne']
  let f (n : ℕ) := L ((u - v) ^ 2 * (u * v) ^ (n + 1) / (u ^ (n + 2) - v ^ (n + 2)) ^ 2)
  have hs : ∑' n, f n = L (v / u) := by
    rw [← hratio]
    refine (tsum_congr fun n => ?_).trans (rogersDilog_sanford_symmetric_series ha₀ ha₁)
    apply congrArg L
    have hnum : a ^ 2 * (v / c) ^ (n + 1) * (u / c) ^ (n + 1) =
        (u - v) ^ 2 * (u * v) ^ (n + 1) / (c ^ (n + 2)) ^ 2 := by
      dsimp only [a]
      rw [mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm v u, ← sq c, div_pow, div_pow,
        div_mul_div_comm, pow_right_comm c 2 (n + 1), ← mul_pow, ← pow_succ']
    rw [hminus, hplus, hnum, div_pow u, div_pow v, ← sub_div, div_pow,
      div_div_div_cancel_right₀ (by positivity)]
  -- The log product is strictly positive, so this cannot be a divergent sum with value zero.
  have h₀ := div_pos hv hu
  have h₁ := (div_lt_one hu).mpr hvu
  have hpos : 0 < L (v / u) :=
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => by positivity)
      (div_pos (mul_pos_of_neg_of_neg (log_neg h₀ h₁)
        (log_neg (sub_pos.mpr h₁) (sub_lt_self _ h₀))) two_pos)
  have hf : Summable f := by
    by_contra h
    exact hpos.ne' (hs.symm.trans (tsum_eq_zero_of_not_summable h))
  exact hs ▸ hf.hasSum

/-- **Sanford's Lucas-sequence dilogarithm series for $Q < 0$.** Write
$L(x) = \sum_{m \ge 1} x^m/m^2 + \frac{1}{2} \log x \log(1 - x)$ for the Rogers dilogarithm on
$[0, 1]$ (with $\log 0 = 0$). Let $(P, Q)$ be Lucas sequence parameters with $P > 0$ and $Q < 0$,
let $U = U(P, Q)$ be the Lucas sequence and $V = V(P, Q)$ its companion, and put $D = P^2 - 4Q$
and $\alpha = (P + \sqrt{D})/2$. Then for every odd natural number $k$,
$$
\sum_{n \ge 1} L\left(-\frac{V_k^2 Q^{k(2n-1)}}{D\,U_{2kn}^2}\right) +
\sum_{n \ge 1} L\left(\frac{V_k^2 Q^{2kn}}{V_{k(2n+1)}^2}\right) =
L\left(-\frac{Q^k}{\alpha^{2k}}\right).
$$

Source: Chance Sanford, *A Dilogarithm Series and a Generalization of a Theorem of Bridgeman*,
INTEGERS 25 (2025), Article A52,
Theorem 5 (9) (`integers-2025-A52-thm-5`) (not read; unverified). -/
public theorem rogersDilog_lucasUV_series_of_neg (params : LucasSequenceParams)
    (hP : 0 < params.p) (hQ : params.q < 0) {k : ℕ} (hk : Odd k) :
    let L : ℝ → ℝ := fun x => (∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + log x * log (1 - x) / 2
    let D : ℤ := params.p ^ 2 - 4 * params.q
    let α : ℝ := (params.p + √(D : ℝ)) / 2
    ∑' n : ℕ, L (-(lucasV params k : ℝ) ^ 2 * (params.q : ℝ) ^ (k * (2 * n + 1)) /
        ((D : ℝ) * (lucasU params (2 * k * (n + 1)) : ℝ) ^ 2)) +
      ∑' n : ℕ, L ((lucasV params k : ℝ) ^ 2 * (params.q : ℝ) ^ (2 * k * (n + 1)) /
        (lucasV params (k * (2 * n + 3)) : ℝ) ^ 2) =
      L (-(params.q : ℝ) ^ k / α ^ (2 * k)) := by
  intro L D α
  have hp : (0 : ℝ) < params.p := by exact_mod_cast hP
  have hq : (params.q : ℝ) < 0 := by exact_mod_cast hQ
  have hD : (D : ℝ) = (params.p : ℝ) ^ 2 - 4 * (params.q : ℝ) := by
    dsimp only [D]; push_cast; rfl
  have hlt : (params.p : ℝ) ^ 2 < (D : ℝ) := by rw [hD]; linarith
  have hD₀ := (sq_nonneg _).trans_lt hlt
  let β := ((params.p : ℝ) - √(D : ℝ)) / 2
  have hβ : β < 0 := by dsimp only [β]; linarith [lt_sqrt_of_sq_lt hlt]
  have hsum : α + β = params.p := by dsimp only [α, β]; ring
  have hdiff : α - β = √(D : ℝ) := by dsimp only [α, β]; ring
  have hprod : α * β = params.q := by
    dsimp only [α, β]
    linear_combination -((sq_sqrt hD₀.le).trans hD) / 4
  have hbinet := (lucas_binet_formulas_of_field params α β hsum hprod).1 (by linarith)
  let u := α ^ k
  let v := (-β) ^ k
  have hv : 0 < v := pow_pos (neg_pos.mpr hβ) _
  have hvu : v < u := pow_lt_pow_left₀ (by linarith : -β < α) (neg_nonneg.mpr hβ.le) hk.pos.ne'
  have hβk : β ^ k = -v := by dsimp only [v]; rw [hk.neg_pow, neg_neg]
  have huv : u * v = -(params.q : ℝ) ^ k := by rw [← hprod, mul_pow, hβk, mul_neg, neg_neg]
  have hratio : v / u = -(params.q : ℝ) ^ k / α ^ (2 * k) := by
    have hu := hv.trans hvu
    rw [← huv, pow_mul' α 2 k]
    change v / u = u * v / u ^ 2
    field_simp
  -- The sign of the conjugate power selects the Lucas sequence or its companion.
  have hU (m : ℕ) : (D : ℝ) * (lucasU params (k * (2 * m)) : ℝ) ^ 2 =
      (u ^ (2 * m) - v ^ (2 * m)) ^ 2 := by
    rw [(hbinet _).1, hdiff, div_pow, sq_sqrt hD₀.le, mul_div_cancel₀ _ hD₀.ne',
      pow_mul α, pow_mul β, hβk, (even_two_mul m).neg_pow]
  have hV (m : ℕ) (hm : Odd m) : (lucasV params (k * m) : ℝ) = u ^ m - v ^ m := by
    rw [(hbinet _).2, pow_mul α, pow_mul β, hβk, hm.neg_pow, sub_eq_add_neg]
  have hVk : (lucasV params k : ℝ) = u - v := by simpa using hV 1 odd_one
  let f (n : ℕ) := L ((u - v) ^ 2 * (u * v) ^ (n + 1) / (u ^ (n + 2) - v ^ (n + 2)) ^ 2)
  have hs : HasSum f (L (v / u)) := hasSum_rogersDilog_of_ratio hv hvu
  have hi := mul_right_injective₀ (two_ne_zero' ℕ)
  have split := tsum_even_add_odd (f := f) (hs.summable.comp_injective hi)
    (hs.summable.comp_injective ((add_left_injective 1).comp hi))
  rw [← hratio, ← hs.tsum_eq, ← split]
  refine congrArg₂ (· + ·) (tsum_congr fun n => ?_) (tsum_congr fun n => ?_)
  · dsimp only [f]
    rw [show 2 * k * (n + 1) = k * (2 * (n + 1)) by ring, hU, hVk, huv,
      (odd_two_mul_add_one n).neg_pow, ← pow_mul (params.q : ℝ), mul_neg, neg_mul,
      show 2 * (n + 1) = 2 * n + 2 by omega]
  · dsimp only [f]
    have hodd : Odd (2 * n + 3) := ⟨n + 1, by omega⟩
    rw [hV _ hodd, hVk, huv,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega, (even_two_mul (n + 1)).neg_pow,
      ← pow_mul (params.q : ℝ), show 2 * k * (n + 1) = k * (2 * (n + 1)) by ring]

end MetaMathlibExt
