/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.RankProduct
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise closed form of the rank product recursions

On the band from $n^p$ to $n^{p+1}$ the recursion has the form
$e + x P(\log(x/n^p))$. The coefficients below use one log centre per band.
The choice $d=1$ gives the integral upper bound. No lower bound is asserted for $d=0$.
-/

noncomputable section

open Polynomial MeasureTheory

namespace Domains.Biology.Omics.RankProduct

/-- **Unified rank product recursion.** For a natural rank limit $n$ and a real weight $d$,
start with $G_0(x)=\mathbf 1[x\ge 1]$. For natural $k$, set $G_{k+1}(x)=0$ below $1$ and
otherwise set
$$G_{k+1}(x)=d G_k(x)+(1-d)G_k(\max(1,x/n))+\int_1^{\min(x,n)}G_k(x/r)\,dr.$$
The intended weights are $1$ and $0$. The latter uses a clamped argument and need not give a
lower bound on the count. Division by zero gives zero and integrals are oriented.

Source: [T. Heskes, R. Eisinga and R. Breitling, *A fast algorithm for determining bounds and
accurate approximate p-values of the rank product statistic for replicate experiments*,
BMC Bioinformatics 15 (2014) 367 (Eqs (4)–(5)) (not read; unverified)][heskes2014rankproduct]. -/
public def rankProductRecursion (n : ℕ) (d : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1 else 0
  | k + 1, x => if 1 ≤ x then
      d * rankProductRecursion n d k x + (1 - d) * rankProductRecursion n d k (max 1 (x / n)) +
        ∫ r in (1 : ℝ)..min x n, rankProductRecursion n d k (x / r)
    else 0

private def prim (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, C (P.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)

private lemma derivative_prim (P : ℝ[X]) : derivative (prim P) = P := by
  rw [prim, derivative_sum]
  refine Eq.trans ?_ P.as_sum_support_C_mul_X_pow.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity)]

/-- **Log polynomial coefficients of the rank product recursion.** For natural $n,k,p$ and
real $d$, the pair $(e,P)$ represents $e+xP(\log(x/n^p))$ on band $p$ of level $k$.
For $p\ge k$ it is $(n^k,0)$. Write $I$ for the linear map taking $X^m$ to
$X^{m+1}/(m+1)$. At level $k+1$, let $(a,A)$ be the previous pair on the same band.
On band zero the new pair is
$$((1-d)A(0),\ dA+IA+a).$$
For $1\le p\le k$, let $(b,B)$ be the previous pair on band $p-1$. The new pair is
$$\left((d-1)a+(1-d+n)b,\ dA+\frac{1-d}{n}B+IA-IB+
\frac{a-b}{n^p}+(IB)(\log n)\right).$$
These single-centre rules are derived here. Division by zero gives zero. -/
public def rankProductBandCoefficients (n : ℕ) (d : ℝ) : ℕ → ℕ → ℝ × ℝ[X]
  | 0, _ => (1, 0)
  | k + 1, 0 =>
    let u := rankProductBandCoefficients n d k 0
    ((1 - d) * u.2.eval 0, C d * u.2 + prim u.2 + C u.1)
  | k + 1, p + 1 =>
    if k ≤ p then ((n : ℝ) ^ (k + 1), 0) else
      let u := rankProductBandCoefficients n d k (p + 1)
      let v := rankProductBandCoefficients n d k p
      ((d - 1) * u.1 + (1 - d + n) * v.1,
        C d * u.2 + C ((1 - d) / n) * v.2 + prim u.2 - prim v.2 +
          C ((u.1 - v.1) / (n : ℝ) ^ (p + 1) + (prim v.2).eval (Real.log n)))

private def value (u : ℝ × ℝ[X]) (a x : ℝ) : ℝ := u.1 + x * u.2.eval (Real.log (x / a))

private lemma integrate {x a l h : ℝ} (hx : 0 < x) (ha : 0 < a) (hl : 0 < l) (hlh : l ≤ h)
    (u : ℝ × ℝ[X]) (f : ℝ → ℝ) (hf : ∀ r ∈ Set.Icc l h, f r = value u a (x / r)) :
    IntervalIntegrable f volume l h ∧
    (∫ r in l..h, f r) = (h * u.1 - x * (prim u.2).eval (Real.log (x / h / a))) -
      (l * u.1 - x * (prim u.2).eval (Real.log (x / l / a))) := by
  have hc : ContinuousOn f (Set.Icc l h) := by
    apply ContinuousOn.congr (f := fun r => value u a (x / r)) _ hf
    intro r hr
    have hr' := hl.trans_le hr.1
    unfold value
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.add ((continuousAt_const.div continuousAt_id hr'.ne').mul
      ((u.2.hasDerivAt _).continuousAt.comp
        (((continuousAt_const.div continuousAt_id hr'.ne').div_const a).log
          (by change x / r / a ≠ 0; positivity))))
  have hi := hc.intervalIntegrable_of_Icc hlh (μ := volume)
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => r * u.1 - x * (prim u.2).eval (Real.log (x / r / a))) ?_ hi⟩
  intro r hr
  rw [Set.uIcc_of_le hlh] at hr
  have hr' := hl.trans_le hr.1
  have hd := (((hasDerivAt_const r x).div (hasDerivAt_id' r) hr'.ne').div_const a).log
    (by change x / r / a ≠ 0; positivity)
  have hp := ((prim u.2).hasDerivAt _).comp r hd
  rw [derivative_prim] at hp
  rw [hf r hr, value]
  convert ((hasDerivAt_id' r).mul_const u.1).sub (hp.const_mul x) using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  ring

private lemma prim_zero (P : ℝ[X]) : (prim P).eval 0 = 0 := by
  simp [prim, eval_finsetSum]

private lemma at_one (n : ℕ) (hn : (1 : ℝ) ≤ n) (d : ℝ) (k : ℕ) :
    rankProductRecursion n d k 1 = 1 := by
  induction k with
  | zero => simp [rankProductRecursion]
  | succ k ih =>
    rw [rankProductRecursion, ite_eq_left le_rfl, max_eq_left (div_le_self zero_le_one hn),
      min_eq_left hn, intervalIntegral.integral_same, ih]
    ring

private lemma saturated (n : ℕ) (hn : (1 : ℝ) ≤ n) (d : ℝ) (k : ℕ) {x : ℝ}
    (hx : (n : ℝ) ^ k ≤ x) : rankProductRecursion n d k x = (n : ℝ) ^ k := by
  induction k generalizing x with
  | zero => simpa [rankProductRecursion] using (show 1 ≤ x by simpa using hx)
  | succ k ih =>
    have hn0 := zero_lt_one.trans_le hn
    rw [pow_succ] at hx ⊢
    have hp : 1 ≤ (n : ℝ) ^ k := one_le_pow₀ hn
    have hnx := (le_mul_of_one_le_left hn0.le hp).trans hx
    have hkx := (le_mul_of_one_le_right (zero_le_one.trans hp) hn).trans hx
    have hdiv := (le_div_iff₀ hn0).mpr hx
    have hi : (∫ r in (1 : ℝ)..n, rankProductRecursion n d k (x / r)) =
        ∫ _ in (1 : ℝ)..n, (n : ℝ) ^ k := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hn] at hr
      exact ih ((le_div_iff₀ (zero_lt_one.trans_le hr.1)).mpr
        ((mul_le_mul_of_nonneg_left hr.2 (zero_le_one.trans hp)).trans hx))
    rw [rankProductRecursion, ite_eq_left (hn.trans hnx), min_eq_right hnx,
      max_eq_right (hp.trans hdiv), ih hkx, ih hdiv, hi, intervalIntegral.integral_const,
      smul_eq_mul]
    ring

private def band (n : ℕ) (d : ℝ) (k p : ℕ) (x : ℝ) : ℝ :=
  value (rankProductBandCoefficients n d k p) ((n : ℝ) ^ p) x

private def Matches (n : ℕ) (d : ℝ) (k : ℕ) : Prop :=
  ∀ (p : ℕ) (x : ℝ), (n : ℝ) ^ p ≤ x → x ≤ (n : ℝ) ^ (p + 1) →
    rankProductRecursion n d k x = band n d k p x

private lemma bottom {n k : ℕ} {d x : ℝ} (hn : (1 : ℝ) ≤ n) (ih : Matches n d k)
    (hx : 1 ≤ x) (hxn : x ≤ n) :
    rankProductRecursion n d (k + 1) x = band n d (k + 1) 0 x ∧
    band n d (k + 1) 0 x = d * band n d k 0 x + (1 - d) +
      ∫ r in (1 : ℝ)..x, band n d k 0 (x / r) := by
  have h0 (y : ℝ) (hy : 1 ≤ y) (hyn : y ≤ n) :
      rankProductRecursion n d k y = band n d k 0 y :=
    ih 0 y (by simpa using hy) (by simpa using hyn)
  have he : (∫ r in (1 : ℝ)..x, rankProductRecursion n d k (x / r)) =
      ∫ r in (1 : ℝ)..x, band n d k 0 (x / r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hx] at hr
    exact h0 _ ((one_le_div (zero_lt_one.trans_le hr.1)).mpr hr.2)
      ((div_le_self (zero_le_one.trans hx) hr.1).trans hxn)
  rw [rankProductRecursion, ite_eq_left hx, min_eq_left hxn,
    max_eq_left ((div_le_one (zero_lt_one.trans_le hn)).mpr hxn), at_one n hn, he,
    h0 x hx hxn, mul_one]
  apply (fun {a b : ℝ} (h : b = a) => And.intro h.symm h)
  have hx0 := zero_lt_one.trans_le hx
  have hi := (integrate hx0 (a := (n : ℝ) ^ 0) (by simp) zero_lt_one hx
    (rankProductBandCoefficients n d k 0) (fun r => band n d k 0 (x / r))
    (fun _ _ => rfl)).2
  have h1 := (h0 1 le_rfl hn).symm.trans (at_one n hn d k)
  rw [hi]
  simp only [band, value, rankProductBandCoefficients, pow_zero, div_one, div_self hx0.ne',
    Real.log_one, prim_zero, eval_add, eval_mul, eval_C, one_mul] at h1 ⊢
  rw [show (rankProductBandCoefficients n d k 0).1 =
    1 - (rankProductBandCoefficients n d k 0).2.eval 0 from eq_sub_of_add_eq h1]
  ring

private lemma interior {n k p : ℕ} {d x : ℝ} (hn : (1 : ℝ) ≤ n) (ih : Matches n d k)
    (hp : p < k) (hx : (n : ℝ) ^ (p + 1) ≤ x) (hxn : x ≤ (n : ℝ) ^ (p + 2)) :
    rankProductRecursion n d (k + 1) x = band n d (k + 1) (p + 1) x ∧
    band n d (k + 1) (p + 1) x = d * band n d k (p + 1) x + (1 - d) * band n d k p (x / n) +
      ((∫ r in (1 : ℝ)..x / (n : ℝ) ^ (p + 1), band n d k (p + 1) (x / r)) +
        ∫ r in x / (n : ℝ) ^ (p + 1)..n, band n d k p (x / r)) := by
  let a := (n : ℝ) ^ (p + 1)
  let s := x / a
  have hn0 := zero_lt_one.trans_le hn
  have ha : 0 < a := pow_pos hn0 _
  have hx0 := ha.trans_le hx
  have hdiv : (n : ℝ) ^ p ≤ x / n := (le_div_iff₀ hn0).mpr ((pow_succ _ _).symm.trans_le hx)
  have hdiv' : x / n ≤ a := (div_le_iff₀ hn0).mpr (hxn.trans_eq (pow_succ _ _))
  have h1 : 1 ≤ x / n := (one_le_pow₀ hn).trans hdiv
  have hnx := (one_le_div hn0).mp h1
  have hls : 1 ≤ s := (one_le_div ha).mpr hx
  have hsn : s ≤ n := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact (div_le_iff₀ hn0).mp hdiv')
  have hs := zero_lt_one.trans_le hls
  have hsa : x / s = a := by unfold s; field_simp
  have hu (r : ℝ) (hr : r ∈ Set.Icc 1 s) :
      rankProductRecursion n d k (x / r) = band n d k (p + 1) (x / r) := by
    apply ih _ _ _ ((div_le_self hx0.le hr.1).trans hxn)
    exact hsa.symm.trans_le (div_le_div_of_nonneg_left hx0.le (zero_lt_one.trans_le hr.1) hr.2)
  have hv (r : ℝ) (hr : r ∈ Set.Icc s n) :
      rankProductRecursion n d k (x / r) = band n d k p (x / r) := by
    apply ih _ _ (hdiv.trans (div_le_div_of_nonneg_left hx0.le (hs.trans_le hr.1) hr.2))
    exact (div_le_div_of_nonneg_left hx0.le hs hr.1).trans_eq hsa
  have iu := integrate hx0 ha zero_lt_one hls (rankProductBandCoefficients n d k (p + 1))
    (fun r => rankProductRecursion n d k (x / r)) hu
  have iv := integrate hx0 (pow_pos hn0 p) hs hsn (rankProductBandCoefficients n d k p)
    (fun r => rankProductRecursion n d k (x / r)) hv
  have hru := intervalIntegral.integral_congr (a := (1 : ℝ)) (b := s)
    (f := fun r => rankProductRecursion n d k (x / r)) (g := fun r => band n d k (p + 1) (x / r))
    (by rw [Set.uIcc_of_le hls]; exact hu) (μ := volume)
  have hrv := intervalIntegral.integral_congr (a := s) (b := (n : ℝ))
    (f := fun r => rankProductRecursion n d k (x / r)) (g := fun r => band n d k p (x / r))
    (by rw [Set.uIcc_of_le hsn]; exact hv) (μ := volume)
  rw [rankProductRecursion, ite_eq_left (hn.trans hnx), min_eq_right hnx, max_eq_right h1,
    ih _ _ hx hxn, ih _ _ hdiv hdiv', ← intervalIntegral.integral_add_adjacent_intervals iu.1 iv.1,
    ← hru, ← hrv]
  apply (fun {a b : ℝ} (h : b = a) => And.intro h.symm h)
  have hal : a / (n : ℝ) ^ p = n := by unfold a; rw [pow_succ]; field_simp
  have hxl : x / n / (n : ℝ) ^ p = x / a := by unfold a; rw [pow_succ]; field_simp
  rw [iu.2, iv.2]
  simp only [band, value, rankProductBandCoefficients, ite_eq_right (not_le.mpr hp),
    eval_add, eval_sub, eval_mul, eval_C, hsa, div_self ha.ne', Real.log_one, prim_zero,
    div_one, hal, hxl]
  change _ = _
  unfold s a
  ring

private lemma top (n : ℕ) (d : ℝ) (k p : ℕ) (hp : k ≤ p) :
    rankProductBandCoefficients n d k p = ((n : ℝ) ^ k, 0) := by
  cases k with
  | zero => simp [rankProductBandCoefficients]
  | succ k =>
    cases p with
    | zero => omega
    | succ p => rw [rankProductBandCoefficients, ite_eq_left (Nat.le_of_succ_le_succ hp)]

private lemma matches_all (n : ℕ) (hn : (1 : ℝ) ≤ n) (d : ℝ) (k : ℕ) : Matches n d k := by
  induction k with
  | zero =>
    intro p x hx _
    simp [rankProductRecursion, (one_le_pow₀ hn).trans hx, band, value, rankProductBandCoefficients]
  | succ k ih =>
    intro p x hx hxn
    by_cases hp : k + 1 ≤ p
    · rw [saturated n hn d _ ((pow_le_pow_right₀ hn hp).trans hx), band, top n d _ _ hp]
      simp [value]
    cases p with
    | zero => exact (bottom hn ih (by simpa using hx) (by simpa using hxn)).1
    | succ p => exact (interior hn ih (by omega) hx hxn).1

private lemma band_index {n k p : ℕ} {x : ℝ} (hn : (1 : ℝ) ≤ n)
    (hx : (n : ℝ) ^ p ≤ x) (hx' : x < (n : ℝ) ^ (p + 1)) :
    ⌈(k : ℝ) - Real.log x / Real.log n⌉ = (k : ℤ) - p := by
  have hn' : (1 : ℝ) < n := hn.lt_of_ne fun h => by
    rw [← h, one_pow] at hx hx'
    exact hx'.not_ge hx
  have hp := pow_pos (zero_lt_one.trans hn') p
  have h₁ := Real.log_le_log hp hx
  have h₂ := Real.log_lt_log (hp.trans_le hx) hx'
  rw [Real.log_pow] at h₁ h₂
  rw [Int.ceil_eq_iff]
  push_cast at h₂ ⊢
  constructor
  · linarith [(div_lt_iff₀ (Real.log_pos hn')).mpr h₂]
  · linarith [(le_div_iff₀ (Real.log_pos hn')).mpr h₁]

/-- **Piecewise closed form of the rank product bounds.** Let $n\ge 1$ be a natural number,
$d\in\{0,1\}$ and $G$ the unified rank product recursion with weight $d$. At $d=1$ it equals
the integral upper bound. At $d=0$ the boundary term uses $\max(1,x/n)$, with no inequality
asserted. At every natural level $k$, $G_k$ is zero below one and $n^k$ from $n^k$ onwards.

For $0\le p<k$, the band $n^p\le x<n^{p+1}$ has index
$j=k-p=\lceil k-\log x/\log n\rceil$. With $(e,P)$ from the linear coefficient rules of
`rankProductBandCoefficients`, its value is $F_{k,p}(x)=e+xP(\log(x/n^p))$. Thus the linear
term has coefficient $P(0)$ and each positive log power $m$ has exponent $m$, shift zero
and coefficient $[X^m]P$. At $p=k$ the initial pair is $(n^k,0)$.

For level $k+1$ on band zero the piece equals $dF_{k,0}(x)+1-d$ plus the integral of
$F_{k,0}(x/r)$ from $1$ to $x$. On band $1\le q\le k$ it equals
$dF_{k,q}(x)+(1-d)F_{k,q-1}(x/n)$ plus the integrals of $F_{k,q}(x/r)$ from $1$ to $x/n^q$
and $F_{k,q-1}(x/r)$ from $x/n^q$ to $n$. The piece identities include both endpoints,
even when $n=1$ and all the closed bands are singletons. These endpoints and the
single-centre coefficient representation are derived here.

Source: [T. Heskes, R. Eisinga and R. Breitling, *A fast algorithm for determining bounds and
accurate approximate p-values of the rank product statistic for replicate experiments*,
BMC Bioinformatics 15 (2014) 367 (Theorems 2–4, Eqs (4)–(11))
(not read; unverified)][heskes2014rankproduct]. -/
public theorem rankProduct_piecewise_closedForm (n : ℕ) (hn : 1 ≤ n) (d : Fin 2) :
    let w : ℝ := d.val
    let G := rankProductRecursion n w
    let B := rankProductBandCoefficients n w
    let F := fun k p (x : ℝ) => (B k p).1 + x * (B k p).2.eval (Real.log (x / (n : ℝ) ^ p))
    let I := fun P : ℝ[X] => ∑ i ∈ P.support, C (P.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)
    (d = 1 → G = rankProductUpperBound n) ∧
    (∀ x : ℝ, G 0 x = if 1 ≤ x then 1 else 0) ∧
    (∀ (k : ℕ) (x : ℝ), 1 ≤ x → G (k + 1) x = w * G k x + (1 - w) * G k (max 1 (x / n)) +
      ∫ r in (1 : ℝ)..min x n, G k (x / r)) ∧
    (∀ (k : ℕ) (x : ℝ), x < 1 → G k x = 0) ∧
    (∀ (k : ℕ) (x : ℝ), (n : ℝ) ^ k ≤ x → G k x = (n : ℝ) ^ k) ∧
    (∀ k : ℕ, B k k = ((n : ℝ) ^ k, 0)) ∧
    (∀ k : ℕ, let u := B k 0
      B (k + 1) 0 = ((1 - w) * u.2.eval 0, C w * u.2 + I u.2 + C u.1)) ∧
    (∀ k p : ℕ, p < k →
      let u := B k (p + 1)
      let v := B k p
      B (k + 1) (p + 1) = ((w - 1) * u.1 + (1 - w + n) * v.1,
        C w * u.2 + C ((1 - w) / n) * v.2 + I u.2 - I v.2 +
          C ((u.1 - v.1) / (n : ℝ) ^ (p + 1) + (I v.2).eval (Real.log n)))) ∧
    (∀ (k p : ℕ) (x : ℝ), p < k → (n : ℝ) ^ p ≤ x → x < (n : ℝ) ^ (p + 1) →
      ⌈(k : ℝ) - Real.log x / Real.log n⌉ = (k : ℤ) - p) ∧
    (∀ (k p : ℕ) (x : ℝ), (n : ℝ) ^ p ≤ x → x ≤ (n : ℝ) ^ (p + 1) → G k x = F k p x) ∧
    (∀ (k p : ℕ) (x : ℝ), let P := (B k p).2
      F k p x = (B k p).1 + P.coeff 0 * x + ∑ i ∈ Finset.range P.natDegree,
        P.coeff (i + 1) * x * Real.log (x / (n : ℝ) ^ p) ^ (i + 1)) ∧
    (∀ (k : ℕ) (x : ℝ), 1 ≤ x → x ≤ n → F (k + 1) 0 x = w * F k 0 x + (1 - w) +
      ∫ r in (1 : ℝ)..x, F k 0 (x / r)) ∧
    (∀ (k p : ℕ) (x : ℝ), p < k → (n : ℝ) ^ (p + 1) ≤ x → x ≤ (n : ℝ) ^ (p + 2) →
      F (k + 1) (p + 1) x = w * F k (p + 1) x + (1 - w) * F k p (x / n) +
        ((∫ r in (1 : ℝ)..x / (n : ℝ) ^ (p + 1), F k (p + 1) (x / r)) +
          ∫ r in x / (n : ℝ) ^ (p + 1)..n, F k p (x / r))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro w G B F I
  refine ⟨?_, fun _ => rfl, ?_, ?_, fun k _ h => saturated n hn' w k h,
    fun k => top n w k k le_rfl, fun _ => rfl, ?_, fun _ _ _ _ h h' => band_index hn' h h',
    matches_all n hn' w, ?_, fun k _ h h' => (bottom hn' (matches_all n hn' w k) h h').2,
    fun k _ _ hp h h' => (interior hn' (matches_all n hn' w k) hp h h').2⟩
  · intro hd
    subst d
    change rankProductRecursion n (↑(1 : Fin 2).val) = _
    simp only [Fin.val_one, Nat.cast_one]
    funext k
    induction k with
    | zero => rfl
    | succ k ih =>
      funext x
      simp [rankProductRecursion, rankProductUpperBound, ih]
  · intro k x hx
    exact ite_eq_left hx
  · intro k x hx
    cases k <;> simp [G, rankProductRecursion, hx.not_ge]
  · intro k p hp u v
    unfold B
    rw [rankProductBandCoefficients, ite_eq_right (not_le.mpr hp)]
    rfl
  · intro k p x P
    unfold F
    rw [eval_eq_sum_range, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [P, pow_zero, one_mul, mul_left_comm, mul_comm, add_assoc, add_comm]

end Domains.Biology.Omics.RankProduct
