/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Cui–Gu `p`-dissection of `f_1`

This module proves the Cui–Gu `p`-dissection of the Euler product `f_1`, expressing it as
a sum of Ramanujan theta values plus a multiple of `f_{p^2}`.

## Main statements

* `MetaMathlibExt.qPochhammer_prime_dissection`

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 5, eq. (8), quoting S. Cui and N. Gu,
*Arithmetic Properties of ℓ-Regular Partitions*, Adv. Appl. Math. 51 (2013), 507–523,
Theorem 2.2. The same identity is Nayaka, Dharmendra and Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 4,
eq. (43).
-/

namespace MetaMathlibExt

@[expose] public section

/-- Halving an even nonnegative integer `x` and reading the result as a natural number loses
nothing: twice the result is `x`. -/
private theorem two_mul_half {x : ℤ} (hx : Even x) (h0 : 0 ≤ x) :
    2 * ((x / 2).toNat : ℤ) = x := by
  obtain ⟨r, rfl⟩ := hx
  omega

/-- For every integer `k`, twice the pentagonal exponent `k(3k+1)/2` is `k(3k+1)`. -/
private theorem two_mul_pent (k : ℤ) :
    2 * ((k * (3 * k + 1) / 2).toNat : ℤ) = k * (3 * k + 1) := by
  rw [← pentagonal_neg, two_mul_natCast_pentagonal_neg]

/-- The theta exponents of the dissection are exact halves: if `p` is an odd natural number, `j`
is an odd integer with `-3p ≤ j`, and `x = 3p² + jp`, then twice the natural number `x / 2` is
`x`. The dissection uses `j = 6k + 1` and `j = -(6k + 1)`. -/
private theorem two_mul_theta_exp {p : ℕ} (hp : Odd p) {j x : ℤ} (hj : Odd j)
    (h : -(3 * p) ≤ j) (hx : x = 3 * (p : ℤ) ^ 2 + j * p) :
    2 * ((x / 2).toNat : ℤ) = x := by
  have hp' : Odd (p : ℤ) := (Int.odd_natCast p).mpr hp
  refine two_mul_half (hx ▸ ((by decide : Odd (3 : ℤ)).mul hp'.pow).add_odd (hj.mul hp')) ?_
  nlinarith

/-- For a prime `p ≥ 5`, let `s` be `(p - 1) / 6` if `p % 6 = 1` and `(-p - 1) / 6` otherwise. Then
`6s + 1` is `p` or `-p`. -/
private theorem six_s_eq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (s : ℤ)
    (hs : s = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    6 * s + 1 = (p : ℤ) ∨ 6 * s + 1 = -(p : ℤ) := by
  have h2 := Nat.prime_dvd_prime_iff_eq Nat.prime_two hp
  have h3 := Nat.prime_dvd_prime_iff_eq Nat.prime_three hp
  have h : p % 6 = 1 ∨ p % 6 = 5 := by omega
  split_ifs at hs <;> omega

/-- The summand of the theta function at `-q^a` and `-q^b`, times `q^c`, is a signed power of `q`:
if `2e = 2c + a n(n+1) + b n(n-1)` for natural numbers `a`, `b`, `c`, `e` and an integer `n`, then
it equals `(-1)^n q^e`. -/
private theorem pow_mul_thetaTerm (q : ℂ) {a b c e : ℕ} {n : ℤ}
    (h : 2 * (e : ℤ) = 2 * c + a * (n * (n + 1)) + b * (n * (n - 1))) :
    q ^ c * ramanujanThetaTerm (-q ^ a) (-q ^ b) n = (-1 : ℂ) ^ n * q ^ e := by
  have hT := two_mul_half (Int.even_mul_succ_self n) (by nlinarith [sq_nonneg (2 * n + 1)])
  have hU := two_mul_half (Int.even_mul_pred_self n) (by nlinarith [sq_nonneg (2 * n - 1)])
  rw [ramanujanThetaTerm]
  set T := (n * (n + 1) / 2).toNat
  set U := (n * (n - 1) / 2).toNat
  have he : e = c + a * T + b * U := by
    have h2 : 2 * (e : ℤ) = 2 * (c + a * T + b * U) := by
      linear_combination h - a * hT - b * hU
    exact_mod_cast mul_left_cancel₀ two_ne_zero h2
  have hsign : (-1 : ℂ) ^ (T + U) = (-1 : ℂ) ^ n := by
    rw [← zpow_natCast, show ((T + U : ℕ) : ℤ) = n * n by push_cast; linarith,
      ← Int.cast_negOnePow, Int.negOnePow_mul_self, Int.cast_negOnePow]
  rw [neg_pow, neg_pow (q ^ b), he, ← hsign]
  ring

/-- **Euler's pentagonal number theorem** in the form used below: for `‖q‖ < 1`,
`(q; q)_∞ = ∑_{n ∈ ℤ} (-1)^n q^{n(3n+1)/2}`. This is Mathlib's
`hasSum_eulerFunction_pentagonal` and `eulerFunction_eq_tprod`, reindexed by `n ↦ -n`. -/
private theorem hasSum_pent (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2).toNat)
      (QPochhammer.qPochhammerInfRaw q q) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_eulerFunction_pentagonal hq)
  have hprod : eulerFunction q = QPochhammer.qPochhammerInfRaw q q := by
    rw [eulerFunction_eq_tprod hq, QPochhammer.qPochhammerInfRaw_eq_tprod]
    exact tprod_congr fun n => by rw [pow_succ']
  rw [hprod] at h
  refine h.congr_fun fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, pentagonal_neg]
  rw [Int.negOnePow_neg, Int.cast_negOnePow]

/-- For `p ≥ 5`, every integer is `p m + k` for exactly one integer `m` and one `k` in the
symmetric residue range `(1 - p) / 2 ≤ k ≤ (p - 1) / 2`: the balanced quotient and remainder. -/
private def symm_equiv (p : ℕ) (hp5 : 5 ≤ p) :
    ↥(Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2)) × ℤ ≃ ℤ where
  toFun x := p * x.2 + x.1
  invFun n := ⟨⟨n.bmod p, Finset.mem_Icc.mpr
    ⟨by have := Int.le_bmod (x := n) (m := p) (by omega); omega,
      Int.bmod_le (by omega)⟩⟩, n.bdiv p⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, m⟩
    rw [Finset.mem_Icc] at hk
    have hmod : (p * m + k).bmod p = k := by
      rw [Int.mul_add_bmod_self_left, Int.bmod_eq_of_le (by omega) (by omega)]
    have hdiv := Int.bdiv_add_bmod (p * m + k) p
    rw [hmod, add_left_inj] at hdiv
    simp only [hmod, mul_left_cancel₀ (by omega) hdiv]
  right_inv n := Int.bdiv_add_bmod n p

/-- For `p ≥ 5` and `‖q‖ < 1`, Euler's pentagonal series for `(q; q)_∞` splits into the finite sum,
over `k` in the symmetric residue range `(1 - p) / 2 ≤ k ≤ (p - 1) / 2`, of its parts with index
`p m + k`. -/
private theorem dissection_split (p : ℕ) (hp5 : 5 ≤ p) (q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInfRaw q q
      = ∑ k ∈ Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2),
        ∑' m : ℤ, (-1 : ℂ) ^ ((p : ℤ) * m + k)
          * q ^ (((p : ℤ) * m + k) * (3 * ((p : ℤ) * m + k) + 1) / 2).toNat := by
  have h := (symm_equiv p hp5).hasSum_iff.mpr (hasSum_pent q hq)
  rw [← h.tsum_eq, h.summable.tsum_prod, tsum_fintype]
  exact Finset.sum_coe_sort _ fun k : ℤ => ∑' m : ℤ, (-1 : ℂ) ^ ((p : ℤ) * m + k)
    * q ^ (((p : ℤ) * m + k) * (3 * ((p : ℤ) * m + k) + 1) / 2).toNat

/-- For a prime `p ≥ 5`, `k` in the symmetric residue range `(1 - p) / 2 ≤ k ≤ (p - 1) / 2` and any
complex `q`, the part of Euler's pentagonal series with index `p m + k` is `(-1)^k q^{k(3k+1)/2}`
times the theta value at `-q^{(3p² + (6k+1)p)/2}` and `-q^{(3p² - (6k+1)p)/2}`. -/
private theorem fiber_eq_theta (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℤ)
    (hk : k ∈ Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2))
    (q : ℂ) :
    (∑' m : ℤ, (-1 : ℂ) ^ ((p : ℤ) * m + k)
        * q ^ (((p : ℤ) * m + k) * (3 * ((p : ℤ) * m + k) + 1) / 2).toNat)
      = (-1 : ℂ) ^ k * q ^ (k * (3 * k + 1) / 2).toNat
        * ramanujanThetaRaw (-q ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
          (-q ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) := by
  have hodd := hp.odd_of_ne_two (by omega)
  rw [Finset.mem_Icc] at hk
  have hA := two_mul_theta_exp hodd (j := 6 * k + 1) ⟨3 * k, by ring⟩ (by omega) rfl
  have hB := two_mul_theta_exp hodd (j := -(6 * k + 1)) ⟨-(3 * k) - 1, by ring⟩ (by omega)
    (x := 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) (by ring)
  rw [mul_assoc, ramanujanThetaRaw, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [pow_mul_thetaTerm q (e := (((p : ℤ) * m + k) * (3 * ((p : ℤ) * m + k) + 1) / 2).toNat),
    zpow_add₀ (by simp), zpow_mul, ((Int.odd_natCast p).mpr hodd).neg_one_zpow]
  · ring
  · refine mul_left_cancel₀ two_ne_zero ?_
    linear_combination 2 * two_mul_pent (p * m + k) - 2 * two_mul_pent k
      - m * (m + 1) * hA - m * (m - 1) * hB

/-- For `‖Q‖ < 1`, the theta value at `-Q²` and `-Q` is `(Q; Q)_∞`. -/
private theorem theta_pent_eq (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ramanujanThetaRaw (-Q ^ 2) (-Q) = QPochhammer.qPochhammerInfRaw Q Q := by
  rw [← (hasSum_pent Q hQ).tsum_eq, ramanujanThetaRaw]
  refine tsum_congr fun n => ?_
  simpa using pow_mul_thetaTerm Q (a := 2) (b := 1) (c := 0) (n := n)
    (by rw [two_mul_pent]; push_cast; ring)

/-- If `p` is nonzero, `6s + 1` is `p` or `-p`, and `‖q‖ < 1`, then the theta value at
`-q^{(3p² + (6s+1)p)/2}` and `-q^{(3p² - (6s+1)p)/2}` is `(q^{p²}; q^{p²})_∞`. -/
private theorem theta_s_eq (p : ℕ) (hp : p ≠ 0) (s : ℤ)
    (h6 : 6 * s + 1 = (p : ℤ) ∨ 6 * s + 1 = -(p : ℤ)) (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ ((3 * (p : ℤ) ^ 2 + (6 * s + 1) * p) / 2).toNat)
        (-q ^ ((3 * (p : ℤ) ^ 2 - (6 * s + 1) * p) / 2).toNat)
      = QPochhammer.qPochhammerInfRaw (q ^ (p ^ 2)) (q ^ (p ^ 2)) := by
  have half {x : ℤ} {m : ℕ} (h : x = 2 * m) : (x / 2).toNat = m := by omega
  rw [← theta_pent_eq (q ^ (p ^ 2))
    (norm_pow q _ ▸ pow_lt_one₀ (norm_nonneg _) hq (pow_ne_zero 2 hp)), ← pow_mul]
  rcases h6 with h6 | h6 <;> rw [h6]
  · rw [half (m := p ^ 2 * 2) (by push_cast; ring), half (m := p ^ 2) (by push_cast; ring)]
  · rw [half (m := p ^ 2) (by push_cast; ring), half (m := p ^ 2 * 2) (by push_cast; ring),
      ramanujanThetaRaw_symm]

/-- If `6s + 1` is `p` or `-p`, then the pentagonal exponent `s(3s+1)/2` is `(p² - 1) / 24`. -/
private theorem s_pent_eq (p : ℕ) (s : ℤ)
    (h6 : 6 * s + 1 = (p : ℤ) ∨ 6 * s + 1 = -(p : ℤ)) :
    (s * (3 * s + 1) / 2).toNat = (p ^ 2 - 1) / 24 := by
  have h : 12 * (s * (3 * s + 1)) + 1 = ((p ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [← sq_eq_sq_iff_eq_or_eq_neg] at h6
    linear_combination h6
  omega

/-- **Cui–Gu $p$-dissection of $f_1$.** Let $p \ge 5$ be a prime, let $s = (p - 1)/6$ if
$p \equiv 1 \pmod 6$ and $s = (-p - 1)/6$ otherwise, and let $q$ be a complex number with
$|q| < 1$. Write $f_k = (q^k; q^k)_\infty = \prod_{m \ge 1} (1 - q^{km})$, let
$f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$ be Ramanujan's theta function, and
let $K$ be the set of integers $k$ with $(1 - p)/2 \le k \le (p - 1)/2$ and $k \ne s$. Then
$$
f_1 = \sum_{k \in K} (-1)^k q^{k(3k+1)/2}
f\bigl(-q^{(3p^2 + (6k+1)p)/2}, -q^{(3p^2 - (6k+1)p)/2}\bigr) +
(-1)^s q^{(p^2-1)/24} f_{p^2}.
$$
All the divisions are exact and all the exponents of $q$ are nonnegative integers.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 5, eq. (8) (`integers-2024-A86-lem-5`),
quoting S. Cui and N. Gu, *Arithmetic Properties of ℓ-Regular Partitions*, Adv. Appl. Math. 51
(2013), 507–523, Theorem 2.2. The same identity is Nayaka, Dharmendra and Mahesh Kumar,
*Divisibility Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80,
Lemma 4, eq. (43) (`integers-2024-A80-lem-4`). -/
public theorem qPochhammer_prime_dissection (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (s : ℤ) (hs : s = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6)
    (q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInfRaw q q =
      ∑ k ∈ (Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2)).erase s,
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 1) / 2).toNat *
            ramanujanThetaRaw (-q ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
              (-q ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) +
        (-1 : ℂ) ^ s * q ^ ((p ^ 2 - 1) / 24) *
          QPochhammer.qPochhammerInfRaw (q ^ (p ^ 2)) (q ^ (p ^ 2)) := by
  have h6 := six_s_eq p hp hp5 s hs
  rw [dissection_split p hp5 q hq,
    Finset.sum_congr rfl fun k hk => fiber_eq_theta p hp hp5 k hk q,
    ← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr (by omega : _ ∧ s ≤ _)),
    theta_s_eq p hp.ne_zero s h6 q hq, s_pent_eq p s h6]

end

end MetaMathlibExt
