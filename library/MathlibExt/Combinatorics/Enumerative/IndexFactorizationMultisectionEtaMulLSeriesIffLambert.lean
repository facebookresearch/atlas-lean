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
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Tactic.Linarith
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

/-- For `0 < x < 1` and `‖a n‖ ≤ C * n ^ K` for every `n ≥ 1`, the power series of
`η ⋆ a`, where `η n = (-1)^(n+1)`, sums to the Lambert series of `a`. -/
private lemma lambertConv_hasSum (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => LSeries.convolution (fun k : ℕ => (-1 : ℂ) ^ (k + 1)) a (n + 1)
        * (x : ℂ) ^ (n + 1))
      (∑' e : ℕ, a (e + 1) * (x : ℂ) ^ (e + 1) / (1 + (x : ℂ) ^ (e + 1))) := by
  have h := (lambertDouble_summable a C K x ha hx0 hx1).hasSum
  rw [(h.prod_fiberwise fun e => lambertDouble_row a x e hx0 hx1).tsum_eq]
  -- Send `(i, j)` to the factor pair `(j + 1, i + 1)` so that the sign comes first.
  let reindex := (Equiv.prodComm ℕ ℕ).trans <|
    (Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm).trans
      sigmaAntidiagonalEquivProd.symm
  let f (p : Σ m : ℕ+, Nat.divisorsAntidiagonal m) :=
    (-1 : ℂ) ^ (p.2.val.1 + 1) * a p.2.val.2 * (x : ℂ) ^ (p.1 : ℕ)
  have hf : HasSum f (∑' p, lambertDouble a x p) := by
    refine reindex.hasSum_iff.mp (h.congr_fun ?_)
    rintro ⟨i, j⟩
    change (-1 : ℂ) ^ (j + 1 + 1) * a (i + 1) * (x : ℂ) ^ ((j + 1) * (i + 1)) =
      a (i + 1) * (x : ℂ) ^ (i + 1) * (-((x : ℂ) ^ (i + 1))) ^ j
    rw [Nat.mul_comm (j + 1), pow_mul, neg_pow]
    ring
  refine (hasSum_pnat_iff_hasSum_succ (f := fun m =>
    LSeries.convolution (fun k : ℕ => (-1 : ℂ) ^ (k + 1)) a m * (x : ℂ) ^ m)).mp (hf.sigma ?_)
  intro m
  rw [LSeries.convolution_def]
  exact ((m : ℕ).divisorsAntidiagonal.hasSum (fun p => (-1 : ℂ) ^ (p.1 + 1) * a p.2)).mul_right _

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

/-- If `‖a n‖ ≤ C * n ^ K` and `‖b n‖ ≤ C * n ^ K` for every `n ≥ 1`, the Lambert identity
on `(0, 1)` holds exactly when `η ⋆ a` agrees with `b` at every positive index, where
`η n = (-1)^(n+1)`. -/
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
    let d (k : ℕ) := LSeries.convolution (fun j : ℕ => (-1 : ℂ) ^ (j + 1)) a (k + 1) - b (k + 1)
    have hd (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
        HasSum (fun k : ℕ => d k * (x : ℂ) ^ k) 0 := by
      have hconv := lambertConv_hasSum a C K x ha hx0 hx1
      rw [h x hx0 hx1] at hconv
      apply (hasSum_mul_right_iff (Complex.ofReal_ne_zero.mpr hx0.ne')).mp
      simpa only [d, ← sub_mul, pow_succ, mul_assoc, zero_mul, sub_self] using
        hconv.sub (lambertBShift_summable b C K x hb hx0 hx1).hasSum
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact sub_eq_zero.mp (coeff_eq_zero_of_tsum_pow_eq_zero d
      (fun x h0 h1 => (hd x h0 h1).summable) (fun x h0 h1 => (hd x h0 h1).tsum_eq) k)
  · intro hdiv x hx0 hx1
    rw [← (lambertConv_hasSum a C K x ha hx0 hx1).tsum_eq]
    exact tsum_congr fun n => congrArg (· * (x : ℂ) ^ (n + 1)) (hdiv _ (Nat.succ_ne_zero n))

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
