/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Borwein's eta–Lambert correspondence

Multiplying the L-series of a polynomially bounded sequence by the Dirichlet eta
function corresponds, coefficient by coefficient, to the Lambert-series transform
`a_n x^n / (1 + x^n)`: both sides are equivalent to the same Dirichlet convolution
identity, by uniqueness of Dirichlet series and of power series coefficients.

## Main results

* `MetaMathlibExt.eta_mul_LSeries_iff_lambert`: the correspondence above.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 18
(`jis-2024-24.5.5-prop-18`).
-/

namespace MetaMathlibExt

/-- The constant in a polynomial growth bound is nonnegative (evaluate at `n = 1`). -/
private lemma growth_const_nonneg (f : ℕ → ℂ) (C K : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) : 0 ≤ C := by
  have h1 := hf 1 le_rfl
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
  exact (norm_nonneg _).trans h1

/-- The alternating-sign coefficients of the Dirichlet eta function are bounded by one. -/
private lemma norm_eta_coeff (n : ℕ) : ‖(-1 : ℂ) ^ (n + 1)‖ ≤ 1 := by
  simp

/-- Summability of an L-series from a polynomial growth bound. -/
private lemma lseriesSummable_of_growth (f : ℕ → ℂ) (C K : ℝ) {s : ℂ}
    (hs : K + 1 < s.re) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) :
    LSeriesSummable f s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := K + 1) hs ⟨C, fun n hn => ?_⟩
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have h := hf n h1n
  rwa [show K + 1 - 1 = K by ring]

/-- Summability of the Dirichlet eta L-series for `1 < s.re`. -/
private lemma lseriesSummable_eta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_eta_coeff n) hs

/-- Abscissa bound from a polynomial growth bound. -/
private lemma abscissa_le_of_growth (f : ℕ → ℂ) (C K : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) :
    LSeries.abscissaOfAbsConv f ≤ K + 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := K)
  exact ⟨C, fun n hn => hf n (Nat.one_le_iff_ne_zero.mpr hn)⟩

/-- The abscissa of a polynomially bounded sequence is finite. -/
private lemma abscissa_lt_top_of_growth (f : ℕ → ℂ) (C K : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) :
    LSeries.abscissaOfAbsConv f < ⊤ := by
  refine lt_of_le_of_lt (abscissa_le_of_growth f C K hf) ?_
  have h : ((K + 1 : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
  rwa [EReal.coe_add, EReal.coe_one] at h

/-- The abscissa of the Dirichlet eta L-series is finite. -/
private lemma abscissa_eta_lt_top :
    LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < ⊤ := by
  refine lt_of_le_of_lt
    (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_eta_coeff n⟩) ?_
  have h : ((1 : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
  rwa [EReal.coe_one] at h

/-- The Dirichlet-eta side of the correspondence holds exactly when the Dirichlet
convolution coefficients match. -/
private theorem dirichlet_side_iff (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ s : ℝ, max (K + 2) 1 < s →
      LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s * LSeries a s = LSeries b s) ↔
    ∀ n : ℕ, n ≠ 0 →
      LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a n = b n := by
  have habs_a : LSeries.abscissaOfAbsConv a < ⊤ := abscissa_lt_top_of_growth a C K ha
  have habs_b : LSeries.abscissaOfAbsConv b < ⊤ := abscissa_lt_top_of_growth b C K hb
  have habs_c : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < ⊤ :=
    abscissa_eta_lt_top
  have habs_conv : LSeries.abscissaOfAbsConv
      (LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a) < ⊤ :=
    lt_of_le_of_lt (LSeries.abscissaOfAbsConv_convolution_le _ _) (max_lt_iff.mpr ⟨habs_c, habs_a⟩)
  have hconv_eq : ∀ s : ℝ, max (K + 2) 1 < s →
      LSeries (LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a) (s : ℂ) =
        LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s * LSeries a s := by
    intro s hs
    have hs1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hsK : K + 1 < s := by
      have hle : K + 2 ≤ max (K + 2) 1 := le_max_left _ _
      linarith
    have hsum_c : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) (s : ℂ) :=
      lseriesSummable_eta (by rw [Complex.ofReal_re]; exact hs1)
    have hsum_a : LSeriesSummable a (s : ℂ) :=
      lseriesSummable_of_growth a C K (by rw [Complex.ofReal_re]; exact hsK) ha
    exact LSeries_convolution' hsum_c hsum_a
  constructor
  · intro h n hn
    refine LSeries.eq_of_LSeries_eventually_eq habs_conv habs_b ?_ hn
    refine Filter.Eventually.mono (Filter.eventually_gt_atTop (max (K + 2) 1)) (fun s hs => ?_)
    change LSeries (LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a) (s : ℂ) =
      LSeries b (s : ℂ)
    rw [hconv_eq s hs]
    exact h s hs
  · intro hdiv s hs
    rw [← hconv_eq s hs]
    exact LSeries_congr (fun {n} hn => hdiv n hn) _

open FormalMultilinearSeries in
/-- A power series summable and zero on `(0, 1)` has zero coefficients: its zeros
accumulate at the origin, where the series has positive radius of convergence. -/
private theorem coeff_eq_zero_of_tsum_pow_eq_zero (g : ℕ → ℂ)
    (hsum : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun m : ℕ => g m * (x : ℂ) ^ m))
    (hval : ∀ x : ℝ, 0 < x → x < 1 → ∑' m : ℕ, g m * (x : ℂ) ^ m = 0) :
    ∀ m : ℕ, g m = 0 := by
  let p := ofScalars ℂ g
  have hr : 0 < p.radius := by
    let r : NNReal := 1 / 2
    have hr₀ : 0 < r := by norm_num [r]
    have hr₁ : (r : ℝ) < 1 := by norm_num [r]
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr₀) (p.le_radius_of_summable ?_)
    simpa only [p, ofScalars_norm, norm_mul, norm_pow, Complex.norm_of_nonneg r.coe_nonneg]
      using (hsum r hr₀ hr₁).norm
  have hp : p = 0 := by
    by_contra hne
    have hz := (p.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.locally_ne_zero hne
    obtain ⟨ε, hε, h⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hz
    obtain ⟨x, hx, hxmin⟩ := exists_between (lt_min hε zero_lt_one)
    obtain ⟨hxε, hx1⟩ := lt_min_iff.mp hxmin
    have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hx.le]
    exact h ⟨hball, Complex.ofReal_ne_zero.mpr hx.ne'⟩
      ((ofScalars_sum_eq g (x : ℂ)).trans (hval x hx hx1))
  exact fun m => congrFun ((ofScalars_series_eq_zero ℂ).mp hp) m

/-- A polynomially bounded real sequence times a geometric one is summable. -/
private lemma summable_rpow_mul_geometric (C K : ℝ) (x : ℝ) (hC : 0 ≤ C)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun e : ℕ => C * (((e + 1 : ℕ) : ℝ) ^ K) * x ^ (e + 1)) := by
  obtain ⟨p, hpK⟩ := exists_nat_ge K
  have hxnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have hgeom : Summable (fun m : ℕ => ((m : ℝ) ^ p) * x ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one p hxnorm
  have hbase : Summable (fun m : ℕ => C * (((m : ℝ) ^ p) * x ^ m)) :=
    hgeom.mul_left C
  have hshift : Summable
      (fun e : ℕ => C * ((((e + 1 : ℕ) : ℝ) ^ p) * x ^ (e + 1))) :=
    (summable_nat_add_iff 1).mpr hbase
  refine hshift.of_nonneg_of_le (fun e => ?_) (fun e => ?_)
  · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg hx0 _)
  · have h1 : (1:ℝ) ≤ ((e + 1 : ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h := Nat.cast_nonneg (α := ℝ) e
      linarith
    have hKrpow : (((e + 1 : ℕ):ℝ) ^ K) ≤ (((e + 1 : ℕ):ℝ) ^ ((p : ℕ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1 hpK
    have hKp : (((e + 1 : ℕ):ℝ) ^ ((p : ℕ):ℝ)) = (((e + 1 : ℕ):ℝ) ^ p) :=
      Real.rpow_natCast _ _
    have hle : (((e + 1 : ℕ):ℝ) ^ K) ≤ (((e + 1 : ℕ):ℝ) ^ p) := by
      rw [← hKp]
      exact hKrpow
    calc C * (((e + 1 : ℕ):ℝ) ^ K) * x ^ (e + 1)
        ≤ C * (((e + 1 : ℕ):ℝ) ^ p) * x ^ (e + 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0 _)
          exact mul_le_mul_of_nonneg_left hle hC
      _ = C * ((((e + 1 : ℕ):ℝ) ^ p) * x ^ (e + 1)) := by ring

/-- The `(e, j)`-th term of the double sum expanding the Lambert side:
`a(e+1) * x^(e+1) * (-x^(e+1))^j`. Summing over `j` gives the `e`-th Lambert
summand; regrouping by `(e+1) * (j+1)` gives the Dirichlet convolution. -/
private noncomputable def lambertDouble (a : ℕ → ℂ) (x : ℝ) : ℕ × ℕ → ℂ :=
  fun p => a (p.1 + 1) * (x:ℂ)^(p.1+1) * (-((x:ℂ)^(p.1+1)))^(p.2)

/-- The index map `(e, j) ↦ (e+1) * (j+1)` for the Lambert regrouping. -/
private def lambertFiberMap : ℕ × ℕ → ℕ :=
  fun p => (p.1 + 1) * (p.2 + 1)

/-- The Lambert double sum is absolutely summable. -/
private lemma lambertDouble_summable (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (lambertDouble a x) := by
  have hC : 0 ≤ C := growth_const_nonneg a C K ha
  have hB1 : Summable (fun e : ℕ => C * (((e + 1 : ℕ):ℝ) ^ K) * x ^ (e + 1)) :=
    summable_rpow_mul_geometric C K x hC hx0.le hx1
  have hB2 : Summable (fun j : ℕ => x ^ j) :=
    summable_geometric_of_lt_one hx0.le hx1
  have hB : Summable (fun p : ℕ × ℕ =>
      (C * (((p.1 + 1 : ℕ):ℝ) ^ K) * x ^ (p.1 + 1)) * x ^ (p.2)) :=
    summable_mul_of_summable_norm hB1.norm hB2.norm
  have hae : ∀ e : ℕ, ‖a (e + 1)‖ ≤ C * (((e + 1 : ℕ):ℝ) ^ K) :=
    fun e => ha _ (Nat.le_add_left 1 e)
  have hpow : ∀ e j : ℕ, (x ^ (e+1)) ^ j ≤ x ^ j := fun e j => by
    rw [← pow_mul]
    apply pow_le_pow_of_le_one hx0.le hx1.le
    calc j = 1 * j := (one_mul j).symm
      _ ≤ (e + 1) * j := mul_le_mul_of_nonneg_right (Nat.le_add_left 1 e)
        (Nat.zero_le j)
  have hpoint : ∀ e j : ℕ, ‖lambertDouble a x (e, j)‖
      ≤ (C * (((e + 1 : ℕ):ℝ) ^ K) * x ^ (e + 1)) * x ^ j := by
    intro e j
    have hnorm : ‖lambertDouble a x (e, j)‖
        = ‖a (e+1)‖ * x^(e+1) * (x^(e+1))^j := by
      simp only [lambertDouble, norm_mul, norm_pow, norm_neg,
        Complex.norm_of_nonneg hx0.le]
    rw [hnorm]
    have h1 : ‖a (e+1)‖ * x^(e+1) ≤ (C * (((e+1:ℕ):ℝ)^K)) * x^(e+1) :=
      mul_le_mul_of_nonneg_right (hae e) (pow_nonneg hx0.le _)
    have hnonnegBX : (0:ℝ) ≤ (C * (((e+1:ℕ):ℝ)^K)) * x^(e+1) :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hx0.le _)
    calc ‖a (e+1)‖ * x^(e+1) * (x^(e+1))^j
        ≤ ((C * (((e+1:ℕ):ℝ)^K)) * x^(e+1)) * (x^(e+1))^j :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (pow_nonneg hx0.le _) _)
      _ ≤ ((C * (((e+1:ℕ):ℝ)^K)) * x^(e+1)) * x^j :=
          mul_le_mul_of_nonneg_left (hpow e j) hnonnegBX
  refine Summable.of_norm_bounded hB (fun p => ?_)
  obtain ⟨e, j⟩ := p
  exact hpoint e j

/-- Each row of the double sum is a geometric series with the Lambert value. -/
private lemma lambertDouble_row (a : ℕ → ℂ) (x : ℝ) (e : ℕ)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => lambertDouble a x (e, j))
      (a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1))) := by
  have hr : ‖-((x:ℂ)^(e+1))‖ < 1 := by
    rw [norm_neg, norm_pow, Complex.norm_of_nonneg hx0.le]
    exact pow_lt_one₀ hx0.le hx1 (by omega)
  have hgeom : HasSum (fun j : ℕ => (-((x:ℂ)^(e+1)))^j)
      (1 - (-((x:ℂ)^(e+1))))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr
  have hmul := HasSum.mul_left (a (e+1) * (x:ℂ)^(e+1)) hgeom
  have halg : (a (e+1) * (x:ℂ)^(e+1)) * (1 - (-((x:ℂ)^(e+1))))⁻¹
      = a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1)) := by
    rw [sub_neg_eq_add, div_eq_mul_inv]
  rw [halg] at hmul
  exact hmul

/-- The double sum regroups by rows into the Lambert side. -/
private lemma lambertDouble_tsum_prod (a : ℕ → ℂ) (x : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hF : Summable (lambertDouble a x)) :
    (∑' p : ℕ × ℕ, lambertDouble a x p)
      = ∑' e : ℕ, a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1)) := by
  have hrows : ∀ e : ℕ, Summable (fun j : ℕ => lambertDouble a x (e, j)) :=
    fun e => (lambertDouble_row a x e hx0 hx1).summable
  have hprod := Summable.tsum_prod' hF hrows
  rw [hprod]
  refine tsum_congr (fun e => ?_)
  exact (lambertDouble_row a x e hx0 hx1).tsum_eq

/-- Fibers of the index map over positive `m` are finite. -/
private lemma lambertFiber_finite (m : ℕ) (hm : m ≠ 0) :
    (lambertFiberMap ⁻¹' {m}).Finite := by
  refine Set.Finite.subset
    (Finset.finite_toSet (Finset.range m ×ˢ Finset.range m)) (fun p hp => ?_)
  simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff,
    Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp ⊢
  have hd1 : p.1 + 1 ∣ m := ⟨p.2 + 1, hp.symm⟩
  have hd2 : p.2 + 1 ∣ m := ⟨p.1 + 1, by rw [mul_comm]; exact hp.symm⟩
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have h1 : p.1 + 1 ≤ m := Nat.le_of_dvd hpos hd1
  have h2 : p.2 + 1 ≤ m := Nat.le_of_dvd hpos hd2
  omega

/-- The fiber over `0` is empty. -/
private lemma lambertFiber_empty : lambertFiberMap ⁻¹' {(0:ℕ)} = ∅ := by
  ext p
  constructor
  · intro hp
    simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff] at hp
    exfalso
    rcases mul_eq_zero.mp hp with h1 | h1 <;> omega
  · intro hp
    exact absurd hp (Set.notMem_empty p)

/-- Fibers over positive `m` correspond to divisor antidiagonals (swapped). -/
private def lambertFiberEquiv (m : ℕ) (hm : m ≠ 0) :
    ↥(lambertFiberMap ⁻¹' {m}) ≃ ↥(m.divisorsAntidiagonal) where
  toFun p := ⟨(p.val.2 + 1, p.val.1 + 1), by
    have hp := p.property
    simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff] at hp
    simp only [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, hm⟩
    rw [mul_comm]
    exact hp⟩
  invFun q := ⟨(q.val.2 - 1, q.val.1 - 1), by
    have hq := q.property
    simp only [Nat.mem_divisorsAntidiagonal] at hq
    obtain ⟨hqe, -⟩ := hq
    have h1 : q.val.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).1
    have h2 : q.val.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).2
    simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff]
    change (q.val.2 - 1 + 1) * (q.val.1 - 1 + 1) = m
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h2),
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h1), mul_comm]
    exact hqe⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val.1 + 1 - 1, p.val.2 + 1 - 1) = p.val
    ext
    · change p.val.1 + 1 - 1 = p.val.1
      omega
    · change p.val.2 + 1 - 1 = p.val.2
      omega
  right_inv q := by
    have h1 : q.val.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).1
    have h2 : q.val.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).2
    apply Subtype.ext
    change (q.val.1 - 1 + 1, q.val.2 - 1 + 1) = q.val
    ext
    · have g1 : 1 ≤ q.val.1 := Nat.one_le_iff_ne_zero.mpr h1
      change q.val.1 - 1 + 1 = q.val.1
      omega
    · have g2 : 1 ≤ q.val.2 := Nat.one_le_iff_ne_zero.mpr h2
      change q.val.2 - 1 + 1 = q.val.2
      omega

/-- The fiber summand as a Dirichlet convolution term times `x^m`. -/
private noncomputable def lambertFiberTerm (a : ℕ → ℂ) (x : ℝ) (m : ℕ) :
    ℕ × ℕ → ℂ :=
  fun r => (((-1:ℂ)^(r.1+1)) * a (r.2)) * (x:ℂ)^m

/-- Each fiber sum is a Dirichlet convolution coefficient times `x^m`. -/
private lemma lambertFiber_tsum (a : ℕ → ℂ) (x : ℝ) (m : ℕ) :
    (∑' p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p)
      = (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m) * (x:ℂ)^m := by
  by_cases hm : m = 0
  · subst hm
    have := Set.isEmpty_coe_sort.mpr lambertFiber_empty
    rw [tsum_empty, LSeries.convolution_map_zero, zero_mul]
  · have hm' : m ≠ 0 := hm
    have hfin := lambertFiber_finite m hm'
    have := hfin.fintype
    rw [tsum_fintype]
    have hterm : ∀ p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p
        = lambertFiberTerm a x m ↑(lambertFiberEquiv m hm' p) := by
      intro p
      have hp : (p.val.1 + 1) * (p.val.2 + 1) = m := by
        have h := p.property
        simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff] at h
        exact h
      have hneg : (-((x:ℂ)^(p.val.1+1)))^(p.val.2)
          = (-1)^(p.val.2) * ((x:ℂ)^(p.val.1+1))^(p.val.2) :=
        neg_pow _ _
      have hsign : (-1:ℂ)^(p.val.2+1+1) = (-1:ℂ)^(p.val.2) := by
        have h2 : (-1:ℂ)^(2:ℕ) = 1 := by norm_num
        have hexp : p.val.2+1+1 = p.val.2+2 := by omega
        rw [hexp, pow_add, h2, mul_one]
      have hq : (x:ℂ)^(p.val.1+1) * ((x:ℂ)^(p.val.1+1))^(p.val.2)
          = (x:ℂ)^m := by
        have hexp : (p.val.1+1) + (p.val.1+1) * p.val.2 = m := by
          linear_combination hp
        rw [← pow_mul, ← pow_add, hexp]
      have hcalc : lambertDouble a x ↑p
          = (((-1:ℂ)^(p.val.2+1+1) * a (p.val.1+1))) * (x:ℂ)^m := by
        simp only [lambertDouble]
        rw [hneg, ← hsign]
        calc a (p.val.1+1) * (x:ℂ)^(p.val.1+1)
              * ((-1:ℂ)^(p.val.2+1+1) * ((x:ℂ)^(p.val.1+1))^(p.val.2))
            = ((-1:ℂ)^(p.val.2+1+1) * a (p.val.1+1))
              * ((x:ℂ)^(p.val.1+1) * ((x:ℂ)^(p.val.1+1))^(p.val.2)) := by ring
          _ = ((-1:ℂ)^(p.val.2+1+1) * a (p.val.1+1)) * (x:ℂ)^m := by rw [hq]
      exact hcalc
    have hsum : (∑ p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p)
        = ∑ q ∈ m.divisorsAntidiagonal, lambertFiberTerm a x m q := by
      calc (∑ p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p)
          = ∑ p : ↥(lambertFiberMap ⁻¹' {m}),
              lambertFiberTerm a x m ↑(lambertFiberEquiv m hm' p) :=
            Finset.sum_congr rfl (fun p _ => hterm p)
        _ = ∑ q : ↥(m.divisorsAntidiagonal), lambertFiberTerm a x m ↑q :=
            Equiv.sum_comp (lambertFiberEquiv m hm')
              (fun q => lambertFiberTerm a x m ↑q)
        _ = ∑ q ∈ m.divisorsAntidiagonal, lambertFiberTerm a x m q :=
            Finset.sum_coe_sort m.divisorsAntidiagonal (lambertFiberTerm a x m)
    have hfactor : (∑ q ∈ m.divisorsAntidiagonal, lambertFiberTerm a x m q)
        = (∑ q ∈ m.divisorsAntidiagonal, (((-1:ℂ)^(q.1+1)) * a (q.2)))
          * (x:ℂ)^m := by
      simp only [lambertFiberTerm]
      rw [Finset.sum_mul]
    have hconv : (∑ q ∈ m.divisorsAntidiagonal, (((-1:ℂ)^(q.1+1)) * a (q.2)))
        = LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m := by
      simp only [LSeries.convolution_def]
    rw [hsum, hfactor, hconv]

/-- For `0 < x < 1` and `a` with `‖a n‖ ≤ C * n ^ K` for all `n ≥ 1`, the
convolution power series `∑ (η ⋆ a)(m) x^m` (over all `m : ℕ`, with
`η n = (-1)^(n+1)`) has sum equal to the Lambert double sum
`∑' p, lambertDouble a x p`, obtained by regrouping the double sum along the fibres
of `lambertFiberMap`. -/
private lemma lambertConv_hasSum (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun m : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
        * (x:ℂ)^m)
      (∑' p : ℕ × ℕ, lambertDouble a x p) :=
  ((lambertDouble_summable a C K x ha hx0 hx1).hasSum.tsum_fiberwise lambertFiberMap).congr_fun
    (fun m => (lambertFiber_tsum a x m).symm)

/-- The Lambert side regroups into Dirichlet convolution coefficients. -/
private lemma lambert_eq_conv_tsum (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' e : ℕ, a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1)))
      = ∑' n : ℕ,
        (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          * (x:ℂ)^(n+1) := by
  have hF : Summable (lambertDouble a x) :=
    lambertDouble_summable a C K x ha hx0 hx1
  have hprod := lambertDouble_tsum_prod a x hx0 hx1 hF
  have hG := lambertConv_hasSum a C K x ha hx0 hx1
  have htsum : (∑' m : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
      * (x:ℂ)^m)
      = (∑' p : ℕ × ℕ, lambertDouble a x p) :=
    hG.tsum_eq
  have hshift : (∑' m : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
      * (x:ℂ)^m)
      = ∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
        * (x:ℂ)^(n+1) := by
    have h : (∑' m : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
        * (x:ℂ)^m)
        = ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a 0) * (x:ℂ)^(0:ℕ))
          + (∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            * (x:ℂ)^(n+1)) :=
      hG.summable.tsum_eq_zero_add
    have h0 : (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a 0) * (x:ℂ)^(0:ℕ)
        = 0 := by
      rw [LSeries.convolution_map_zero, zero_mul]
    rw [h, h0, zero_add]
  rw [← hprod, ← htsum]
  exact hshift

/-- The convolution power series is summable on `(0, 1)`. -/
private lemma lambertConvShift_summable (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
      a (n+1)) * (x:ℂ)^(n+1)) :=
  (summable_nat_add_iff 1).mpr (lambertConv_hasSum a C K x ha hx0 hx1).summable

/-- The `b` power series is summable on `(0, 1)`. -/
private lemma lambertBShift_summable (b : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℕ => b (n+1) * (x:ℂ)^(n+1)) := by
  have hC : 0 ≤ C := growth_const_nonneg b C K hb
  have hbound := summable_rpow_mul_geometric C K x hC hx0.le hx1
  refine Summable.of_norm_bounded hbound (fun n => ?_)
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx0.le]
  exact mul_le_mul_of_nonneg_right (hb _ (Nat.le_add_left 1 n))
    (pow_nonneg hx0.le _)

/-- The Lambert side holds exactly when the Dirichlet convolution coefficients match. -/
private theorem lambert_side_iff (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ x : ℝ, 0 < x → x < 1 →
      (∑' n : ℕ, a (n+1) * (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
        = ∑' n : ℕ, b (n+1) * (x:ℂ)^(n+1)) ↔
    ∀ n : ℕ, n ≠ 0 →
      LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a n = b n := by
  constructor
  · intro h n hn
    have hE : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun n : ℕ =>
        (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          * (x:ℂ)^(n+1)) :=
      fun x hx0 hx1 => lambertConvShift_summable a C K x ha hx0 hx1
    have hB : ∀ x : ℝ, 0 < x → x < 1 → Summable
        (fun n : ℕ => b (n+1) * (x:ℂ)^(n+1)) :=
      fun x hx0 hx1 => lambertBShift_summable b C K x hb hx0 hx1
    have hsumG : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun n : ℕ =>
        ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          - b (n+1)) * (x:ℂ)^n) := by
      intro x hx0 hx1
      have hxne : (x:ℂ) ≠ 0 := by
        intro hcon
        have hnx : ‖(x:ℂ)‖ = x := Complex.norm_of_nonneg hx0.le
        rw [hcon, norm_zero] at hnx
        linarith
      have hxpow' : ∀ n : ℕ, (x:ℂ)⁻¹ * (x:ℂ)^(n+1) = (x:ℂ)^n := fun n => by
        calc (x:ℂ)⁻¹ * (x:ℂ)^(n+1) = ((x:ℂ)⁻¹ * (x:ℂ)) * (x:ℂ)^n := by ring
          _ = (x:ℂ)^n := by rw [inv_mul_cancel₀ hxne, one_mul]
      have hEB : Summable (fun n : ℕ => (x:ℂ)⁻¹
          * (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            * (x:ℂ)^(n+1))
            - ((b (n+1)) * (x:ℂ)^(n+1)))) :=
        ((hE x hx0 hx1).sub (hB x hx0 hx1)).mul_left _
      have hcongr : ∀ n : ℕ, (x:ℂ)⁻¹
          * (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            * (x:ℂ)^(n+1))
            - ((b (n+1)) * (x:ℂ)^(n+1)))
          = (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            - b (n+1))) * (x:ℂ)^n := fun n => by
        calc (x:ℂ)⁻¹ * ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
              a (n+1)) * (x:ℂ)^(n+1) - (b (n+1)) * (x:ℂ)^(n+1))
            = ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
              - b (n+1)) * ((x:ℂ)⁻¹ * (x:ℂ)^(n+1)) := by ring
          _ = ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
              - b (n+1)) * (x:ℂ)^n := by rw [hxpow' n]
      simpa only [hcongr] using hEB
    have hvalG : ∀ x : ℝ, 0 < x → x < 1 →
        (∑' n : ℕ, ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          - b (n+1)) * (x:ℂ)^n) = 0 := by
      intro x hx0 hx1
      have hxne : (x:ℂ) ≠ 0 := by
        intro hcon
        have hnx : ‖(x:ℂ)‖ = x := Complex.norm_of_nonneg hx0.le
        rw [hcon, norm_zero] at hnx
        linarith
      have hEq : (∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
          a (n+1)) * (x:ℂ)^(n+1))
          = ∑' n : ℕ, b (n+1) * (x:ℂ)^(n+1) := by
        rw [← lambert_eq_conv_tsum a C K x ha hx0 hx1]
        exact h x hx0 hx1
      have hsub : (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
          a (n+1)) * (x:ℂ)^(n+1)) - ((b (n+1)) * (x:ℂ)^(n+1)))) = 0 := by
        calc (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
              a (n+1)) * (x:ℂ)^(n+1)) - ((b (n+1)) * (x:ℂ)^(n+1))))
            = (∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
              a (n+1)) * (x:ℂ)^(n+1))
              - (∑' n : ℕ, b (n+1) * (x:ℂ)^(n+1)) :=
              Summable.tsum_sub (hE x hx0 hx1) (hB x hx0 hx1)
          _ = 0 := by rw [hEq, sub_self]
      have hfactor : (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
          a (n+1)) * (x:ℂ)^(n+1)) - ((b (n+1)) * (x:ℂ)^(n+1))))
          = (x:ℂ) * (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
            a (n+1)) - b (n+1)) * (x:ℂ)^n)) := by
        rw [← Summable.tsum_mul_left (x:ℂ) (hsumG x hx0 hx1)]
        apply tsum_congr
        intro n
        ring
      rw [hfactor] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left hxne
    have huniq := coeff_eq_zero_of_tsum_pow_eq_zero
      (fun n : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
        - b (n+1))
      hsumG hvalG
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h0 : (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (k+1))
        - b (k+1) = 0 :=
      huniq k
    exact sub_eq_zero.mp h0
  · intro hdiv x hx0 hx1
    have hLam := lambert_eq_conv_tsum a C K x ha hx0 hx1
    rw [hLam]
    apply tsum_congr
    intro n
    rw [hdiv (n+1) (by omega)]

/-- **Borwein's eta–Lambert correspondence.** Let $(a_n)$ and $(b_n)$ be sequences of complex
numbers and let $C$ and $K$ be real numbers with $|a_n| \le C n^K$ and $|b_n| \le C n^K$ for every
$n \ge 1$. Let $\eta(s) = \sum_{n \ge 1} (-1)^{n-1} n^{-s}$ be the Dirichlet eta function. Then
$\eta(s) \sum_{n \ge 1} a_n n^{-s} = \sum_{n \ge 1} b_n n^{-s}$ for every real number
$s > \max(K + 2, 1)$ if and only if $\sum_{n \ge 1} a_n x^n / (1 + x^n) = \sum_{n \ge 1} b_n x^n$
for every real number $x$ with $0 < x < 1$.

The source quotes the correspondence from Borwein and Borwein without growth hypotheses or
ranges for $s$ and $x$; the growth bound and the ranges above make all the series involved converge
absolutely.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 18
(`jis-2024-24.5.5-prop-18`). -/
public theorem eta_mul_LSeries_iff_lambert (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ s : ℝ, max (K + 2) 1 < s →
      LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s * LSeries a s = LSeries b s) ↔
    ∀ x : ℝ, 0 < x → x < 1 →
      ∑' n : ℕ, a (n + 1) * (x : ℂ) ^ (n + 1) / (1 + (x : ℂ) ^ (n + 1)) =
        ∑' n : ℕ, b (n + 1) * (x : ℂ) ^ (n + 1)
    := by
  exact (dirichlet_side_iff a b C K ha hb).trans
    (lambert_side_iff a b C K ha hb).symm

end MetaMathlibExt
