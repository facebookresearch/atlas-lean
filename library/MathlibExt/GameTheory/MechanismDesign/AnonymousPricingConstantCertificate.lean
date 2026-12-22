/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiRhoCertificate

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A rational enclosure of the constant `C*`

The constant `cStar = 2 + ∫_{(1,∞)} (1 - exp(-Q(x))) dx` of `AnonymousPricingConstant` satisfies
`2.620155 ≤ C* < 2.620165` (`cStar_mem`), so rounding `C*` to five decimal places gives `2.62016`
(`round_cStar_mul`). Consequently `C* < 2.6202 < e < ρ` and `ρ - C* > 0.08`, where `ρ` is
`ExAnteRelaxation.alaeiRho` (`cStar_lt_exp_one_lt_alaeiRho`). These are statements about the
real numbers `cStar` and `alaeiRho`; they say nothing about auctions by themselves.

**Method.** For `x > 1` put `z = x⁻² ∈ (0, 1)`. By the definition of `Q`,
`exp(-Q(x)) = (1 - z) · exp(Li₂(z) / 2)`. Both `Li₂` and `exp` have nonnegative Taylor terms on
`[0, 1)`, so:

* below, `Li₂(z)` is at least its first `50` terms, and `exp` at least its first `10` Taylor
  terms; expanding the resulting polynomial in `z` and dropping every power above `z⁵⁰` leaves a
  polynomial `L` with `L(z) ≤ exp(Li₂(z) / 2)`;
* above, `Li₂(z)` is at most its first `50` terms plus `z⁵¹ (π² / 6 - ∑_{k ≤ 50} k⁻²)`, with
  `π < 3.141593`; `exp(t) ≤ ∑_{j < 10} t^j / j! + t¹⁰ · 11 / (10! · 10)` for `0 ≤ t ≤ 1`; every
  power above `z⁵¹` produced by the expansion is bounded by `z⁵¹` times its coefficient, as
  `z ≤ 1`. This gives a polynomial `U` with `exp(Li₂(z) / 2) ≤ U(z)`.

Then `1 - (1 - z) U(z) ≤ 1 - exp(-Q(x)) ≤ 1 - (1 - z) L(z)`, both bounds are `z` times a
polynomial in `z`, and `∫_{(1,∞)} x^(-2j) dx = 1 / (2j - 1)` for `j ≥ 1` integrates them exactly.
The polynomials and the two resulting rational numbers are computed by the kernel in exact
rational arithmetic (`decide +kernel`); no floating-point value enters a proof.

The integral, the function `Q` and the constant `C*` are those of Theorem 1 of Jin, Lu, Qi, Tang
and Xiao (arXiv:1811.00763), as defined in `AnonymousPricingConstant`. The enclosure and its
comparison with `e` and `ρ` answer Problem 12.1 of the course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-12-tight-optimal-auction-gap.md)); the
rational bounds are derived here, not quoted from a paper.
-/

@[expose] public section

open Real MeasureTheory Set Finset

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-! ## Coefficient lists -/

/-- The value `∑ᵢ p[i] zⁱ` of a list of rational coefficients. -/
private def peval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, z => a + z * peval p z

private def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

private def psmul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

private def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- Keep the coefficients of `z⁰, …, z^(D-1)` and put the sum of the others on `z^D`. -/
private def bundle (D : ℕ) (p : List ℚ) : List ℚ := p.take D ++ [(p.drop D).sum]

/-- All coefficients are nonnegative. -/
private def NN (p : List ℚ) : Prop := ∀ c ∈ p, 0 ≤ c

private instance (p : List ℚ) : Decidable (NN p) := inferInstanceAs (Decidable (∀ c ∈ p, _))

private theorem peval_nil (z : ℝ) : peval [] z = 0 := rfl

private theorem peval_cons (a : ℚ) (p : List ℚ) (z : ℝ) :
    peval (a :: p) z = a + z * peval p z := rfl

private theorem peval_padd (p q : List ℚ) (z : ℝ) :
    peval (padd p q) z = peval p z + peval q z := by
  induction p generalizing q with
  | nil => simp [padd, peval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, peval_nil]
    | cons b q => simp only [padd, peval_cons, ih]; push_cast; ring

private theorem peval_psmul (c : ℚ) (p : List ℚ) (z : ℝ) :
    peval (psmul c p) z = c * peval p z := by
  induction p with
  | nil => simp [psmul, peval_nil]
  | cons a p ih =>
    simp only [psmul, List.map_cons, peval_cons] at ih ⊢
    rw [ih]; push_cast; ring

private theorem peval_pmul (p q : List ℚ) (z : ℝ) :
    peval (pmul p q) z = peval p z * peval q z := by
  induction p with
  | nil => simp [pmul, peval_nil]
  | cons a p ih =>
    simp only [pmul, peval_padd, peval_psmul, peval_cons, ih]; push_cast; ring

private theorem peval_append (p q : List ℚ) (z : ℝ) :
    peval (p ++ q) z = peval p z + z ^ p.length * peval q z := by
  induction p with
  | nil => simp [peval_nil]
  | cons a p ih => simp only [List.cons_append, peval_cons, ih, List.length_cons]; ring

private theorem peval_singleton (c : ℚ) (z : ℝ) : peval [c] z = c := by
  simp [peval_cons, peval_nil]

private theorem peval_replicate_append (m : ℕ) (c : ℚ) (z : ℝ) :
    peval (List.replicate m 0 ++ [c]) z = z ^ m * c := by
  induction m with
  | zero => simp [peval_singleton]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, peval_cons, ih]; push_cast; ring

private theorem peval_map_range (f : ℕ → ℚ) (N : ℕ) (z : ℝ) :
    peval ((List.range N).map f) z = ∑ k ∈ range N, (f k : ℝ) * z ^ k := by
  induction N with
  | zero => simp [peval_nil]
  | succ N ih =>
    rw [List.range_succ, List.map_append, peval_append, ih, List.length_map, List.length_range,
      List.map_singleton, peval_singleton, Finset.sum_range_succ]
    ring

private theorem cast_sum_map_range (f : ℕ → ℚ) (N : ℕ) :
    (((List.range N).map f).sum : ℝ) = ∑ k ∈ range N, (f k : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Rat.cast_add, ih,
      Finset.sum_range_succ]
    simp

private theorem NN_cons {a : ℚ} {p : List ℚ} : NN (a :: p) ↔ 0 ≤ a ∧ NN p := by
  simp [NN]

private theorem NN_padd {p q : List ℚ} (hp : NN p) (hq : NN q) : NN (padd p q) := by
  induction p generalizing q with
  | nil => simpa [padd] using hq
  | cons a p ih =>
    cases q with
    | nil => simpa [padd] using hp
    | cons b q =>
      rw [NN_cons] at hp hq
      simp only [padd, NN_cons]
      exact ⟨add_nonneg hp.1 hq.1, ih hp.2 hq.2⟩

private theorem NN_psmul {c : ℚ} {p : List ℚ} (hc : 0 ≤ c) (hp : NN p) : NN (psmul c p) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg hc (hp y hy)

private theorem NN_pmul {p q : List ℚ} (hp : NN p) (hq : NN q) : NN (pmul p q) := by
  induction p with
  | nil => simp [pmul, NN]
  | cons a p ih =>
    rw [NN_cons] at hp
    exact NN_padd (NN_psmul hp.1 hq) (NN_cons.mpr ⟨le_rfl, ih hp.2⟩)

private theorem NN_take {p : List ℚ} (hp : NN p) (n : ℕ) : NN (p.take n) :=
  fun c hc => hp c (List.mem_of_mem_take hc)

private theorem NN_bundle {p : List ℚ} (hp : NN p) (D : ℕ) : NN (bundle D p) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact NN_take hp D c h
  · rw [List.mem_singleton.mp h]
    exact List.sum_nonneg fun x hx => hp x (List.mem_of_mem_drop hx)

private theorem peval_nonneg {p : List ℚ} (hp : NN p) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ peval p z := by
  induction p with
  | nil => simp [peval_nil]
  | cons a p ih =>
    rw [NN_cons] at hp
    rw [peval_cons]
    have : (0 : ℝ) ≤ a := by exact_mod_cast hp.1
    exact add_nonneg this (mul_nonneg hz (ih hp.2))

private theorem peval_le_sum {p : List ℚ} (hp : NN p) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    peval p z ≤ (p.sum : ℝ) := by
  induction p with
  | nil => simp [peval_nil]
  | cons a p ih =>
    rw [NN_cons] at hp
    rw [peval_cons, List.sum_cons, Rat.cast_add]
    have h0 := peval_nonneg hp.2 hz0
    have h1 := ih hp.2
    nlinarith

private theorem peval_take_le {p : List ℚ} (hp : NN p) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    peval (p.take n) z ≤ peval p z := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    rw [NN_cons] at hp
    cases n with
    | zero => simpa [peval_nil] using peval_nonneg (NN_cons.mpr hp) hz
    | succ n =>
      rw [List.take_succ_cons, peval_cons, peval_cons]
      have := mul_le_mul_of_nonneg_left (ih hp.2 n) hz
      linarith

private theorem peval_le_bundle {p : List ℚ} (hp : NN p) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (D : ℕ) : peval p z ≤ peval (bundle D p) z := by
  conv_lhs => rw [← List.take_append_drop D p]
  rw [bundle, peval_append, peval_append, peval_singleton]
  have hd : NN (p.drop D) := fun c hc => hp c (List.mem_of_mem_drop hc)
  have := mul_le_mul_of_nonneg_left (peval_le_sum hd hz0 hz1)
    (pow_nonneg hz0 (p.take D).length)
  linarith

/-! ## Truncated Taylor polynomials of `exp ∘ s` -/

/-- `(∑_{j<m} sʲ / j!, sᵐ)`, the powers truncated to degree `D`: a lower bound. -/
private def lowStep (D : ℕ) (s : List ℚ) : ℕ → List ℚ × List ℚ
  | 0 => ([], [1])
  | m + 1 =>
    match lowStep D s m with
    | (t, p) => (padd t (psmul (1 / (m.factorial : ℚ)) p), (pmul p s).take (D + 1))

/-- `(∑_{j<m} sʲ / j!, sᵐ)`, the powers above degree `D` bundled onto `z^(D+1)`: an upper
bound on `[0, 1]`. -/
private def upStep (D : ℕ) (s : List ℚ) : ℕ → List ℚ × List ℚ
  | 0 => ([], [1])
  | m + 1 =>
    match upStep D s m with
    | (t, p) => (padd t (psmul (1 / (m.factorial : ℚ)) p), bundle (D + 1) (pmul p s))

private theorem lowStep_spec {D : ℕ} {s : List ℚ} (hs : NN s) {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    NN (lowStep D s m).2 ∧ 0 ≤ peval (lowStep D s m).2 z ∧
      peval (lowStep D s m).2 z ≤ peval s z ^ m ∧
      peval (lowStep D s m).1 z ≤ ∑ j ∈ range m, peval s z ^ j / (j.factorial : ℝ) := by
  have ht := peval_nonneg hs hz
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lowStep, NN, peval_singleton, peval_nil]
  | succ m ih =>
    rcases hlm : lowStep D s m with ⟨t, p⟩
    rw [hlm] at ih
    obtain ⟨hpN, hp0, hpt, htt⟩ := ih
    simp only [lowStep, hlm]
    have hmul : peval (pmul p s) z ≤ peval s z ^ (m + 1) := by
      rw [peval_pmul, pow_succ]; exact mul_le_mul_of_nonneg_right hpt ht
    refine ⟨NN_take (NN_pmul hpN hs) _, peval_nonneg (NN_take (NN_pmul hpN hs) _) hz,
      (peval_take_le (NN_pmul hpN hs) hz _).trans hmul, ?_⟩
    rw [peval_padd, peval_psmul, Finset.sum_range_succ]
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have : ((1 / (m.factorial : ℚ) : ℚ) : ℝ) * peval p z ≤ peval s z ^ m / m.factorial := by
      push_cast
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hpt hf.le
    linarith

private theorem upStep_spec {D : ℕ} {s : List ℚ} (hs : NN s) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (m : ℕ) :
    NN (upStep D s m).2 ∧ peval s z ^ m ≤ peval (upStep D s m).2 z ∧
      ∑ j ∈ range m, peval s z ^ j / (j.factorial : ℝ) ≤ peval (upStep D s m).1 z := by
  have ht := peval_nonneg hs hz0
  induction m with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> simp [upStep, NN, peval_singleton, peval_nil]
  | succ m ih =>
    rcases hum : upStep D s m with ⟨t, p⟩
    rw [hum] at ih
    obtain ⟨hpN, hpt, htt⟩ := ih
    simp only [upStep, hum]
    refine ⟨NN_bundle (NN_pmul hpN hs) _, ?_, ?_⟩
    · refine le_trans ?_ (peval_le_bundle (NN_pmul hpN hs) hz0 hz1 _)
      rw [peval_pmul, pow_succ]; exact mul_le_mul_of_nonneg_right hpt ht
    · rw [peval_padd, peval_psmul, Finset.sum_range_succ]
      have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      have : peval s z ^ m / m.factorial ≤ ((1 / (m.factorial : ℚ) : ℚ) : ℝ) * peval p z := by
        push_cast
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hpt hf.le
      linarith

/-! ## The certificate data -/

/-- Coefficients `1 / (2 (k+1)²)` of `z^k`, `k < N`. -/
private def li2Coeffs (N : ℕ) : List ℚ :=
  (List.range N).map fun k : ℕ => (1 : ℚ) / (2 * ((k : ℚ) + 1) ^ 2)

/-- An upper bound for `∑_{k > N} k⁻²`, from `π < 3.141593`. -/
private def li2Tail (N : ℕ) : ℚ :=
  (3141593 / 10 ^ 6) ^ 2 / 6 - ((List.range N).map fun k : ℕ => (1 : ℚ) / ((k : ℚ) + 1) ^ 2).sum

/-- Half the first `50` terms of `Li₂`: a lower bound for `Li₂(z) / 2`. -/
private def sLow : List ℚ := 0 :: li2Coeffs 50

/-- The tail of `sUp` after the constant term. -/
private def sUpTail : List ℚ := li2Coeffs 50 ++ [li2Tail 50 / 2]

/-- Half of the first `50` terms of `Li₂` plus `z⁵¹ (π₊² / 6 - ∑_{k ≤ 50} k⁻²)`: an upper bound
for `Li₂(z) / 2`. -/
private def sUp : List ℚ := 0 :: sUpTail

/-- The coefficient of the Taylor remainder `z¹⁰ (sUp(1))¹⁰ · 11 / (10! · 10)`. -/
private def remCoeff : ℚ := sUpTail.sum ^ 10 * (10 + 1) / ((10).factorial * 10)

/-- The lower polynomial `L`. -/
private def lowPoly : List ℚ := (lowStep 50 sLow 10).1

/-- The upper polynomial `U`. -/
private def upPoly : List ℚ :=
  padd (upStep 50 sUp 10).1 (List.replicate 10 0 ++ [remCoeff])

/-- `(1 - (1 - z) (1 + z P(z))) / z = 1 + (z - 1) P(z)`, for `P` the tail of a polynomial with
constant term `1`. -/
private def quotPoly (P : List ℚ) : List ℚ := padd [1] (pmul [-1, 1] P)

/-- `∫_{(1,∞)} x^(-2j) · ∑ᵢ G[i] x^(-2i) dx` for `j ≥ 1`. -/
private def integF : ℕ → List ℚ → ℚ
  | _, [] => 0
  | j, a :: G => a / (2 * (j : ℚ) - 1) + integF (j + 1) G

/-! ## Kernel checks -/

private theorem sLow_NN : NN sLow := by decide +kernel

private theorem sUp_NN : NN sUp := by decide +kernel

private theorem sUpTail_NN : NN sUpTail := by decide +kernel

private theorem sUpTail_sum_le_one : sUpTail.sum ≤ 1 := by decide +kernel

private theorem lowPoly_head : lowPoly.head? = some 1 := by decide +kernel

private theorem upPoly_head : upPoly.head? = some 1 := by decide +kernel

private theorem upper_check : 2 + integF 1 (quotPoly lowPoly.tail) < 2620165 / 10 ^ 6 := by
  decide +kernel

private theorem lower_check : 2620155 / 10 ^ 6 ≤ 2 + integF 1 (quotPoly upPoly.tail) := by
  decide +kernel

/-! ## Analytic bounds -/

private theorem hasSum_li2' {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2) (Real.li2PowerSeries z) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    Real.hasSum_li2PowerSeries (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)

private theorem hasSum_inv_sq : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    (by simpa using hasSum_zeta_two)
  simpa only [Nat.cast_add, Nat.cast_one] using this

private theorem peval_li2Coeffs (N : ℕ) (z : ℝ) :
    z * peval (li2Coeffs N) z = (∑ k ∈ range N, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2) / 2 := by
  rw [li2Coeffs, peval_map_range, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `peval sLow z ≤ Li₂(z) / 2` on `[0, 1)`. -/
private theorem peval_sLow_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    peval sLow z ≤ Real.li2PowerSeries z / 2 := by
  rw [sLow, peval_cons, peval_li2Coeffs]
  have := ExAnteRelaxation.sum_range_le_dilog hz0 hz1 50
  push_cast
  linarith

/-- `Li₂(z) / 2 ≤ peval sUp z` on `[0, 1)`. -/
private theorem li2_le_peval_sUp {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.li2PowerSeries z / 2 ≤ peval sUp z := by
  set N := 50
  have hf := (hasSum_nat_add_iff' N).2 (hasSum_li2' hz0 hz1)
  have hg := ((hasSum_nat_add_iff' N).2 hasSum_inv_sq).mul_left (z ^ (N + 1))
  have hle := hasSum_le (fun k => by
    show z ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2 ≤
      z ^ (N + 1) * (1 / (((k + N : ℕ) : ℝ) + 1) ^ 2)
    have hzk : z ^ (k + N + 1) ≤ z ^ (N + 1) := by
      rw [show k + N + 1 = (N + 1) + k by ring, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hz0 _) (pow_le_one₀ hz0 hz1.le)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hzk (by positivity)) hf hg
  have hpi : π ^ 2 / 6 ≤ ((3141593 / 10 ^ 6 : ℚ) : ℝ) ^ 2 / 6 := by
    have := Real.pi_lt_d6
    have := Real.pi_pos
    push_cast
    nlinarith
  have hT : π ^ 2 / 6 - ∑ k ∈ range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ (li2Tail N : ℝ) := by
    rw [li2Tail, Rat.cast_sub, cast_sum_map_range]
    push_cast at hpi ⊢
    linarith
  have hzN : 0 ≤ z ^ (N + 1) := pow_nonneg hz0 _
  have hmain : Real.li2PowerSeries z ≤ ∑ k ∈ range N, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 +
      z ^ (N + 1) * li2Tail N := by
    have := mul_le_mul_of_nonneg_left hT hzN
    linarith
  rw [sUp, sUpTail, peval_cons, peval_append, mul_add, peval_li2Coeffs, peval_singleton,
    li2Coeffs, List.length_map, List.length_range]
  push_cast
  have : z * (z ^ N * ((li2Tail N : ℝ) / 2)) = z ^ (N + 1) * li2Tail N / 2 := by ring
  rw [this]
  linarith

/-- For `0 ≤ z < 1`, `L(z) ≤ exp(Li₂(z) / 2)`. -/
private theorem peval_lowPoly_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    peval lowPoly z ≤ Real.exp (Real.li2PowerSeries z / 2) := by
  obtain ⟨-, -, -, h⟩ := lowStep_spec (D := 50) sLow_NN hz0 10
  refine h.trans ((Real.sum_le_exp_of_nonneg (peval_nonneg sLow_NN hz0) 10).trans ?_)
  exact Real.exp_le_exp.mpr (peval_sLow_le hz0 hz1)

/-- For `0 ≤ z < 1`, `exp(Li₂(z) / 2) ≤ U(z)`. -/
private theorem exp_le_peval_upPoly {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.exp (Real.li2PowerSeries z / 2) ≤ peval upPoly z := by
  set t := peval sUp z with ht_def
  have ht0 : 0 ≤ t := peval_nonneg sUp_NN hz0
  have hS1 : ((sUpTail.sum : ℚ) : ℝ) ≤ 1 := by exact_mod_cast sUpTail_sum_le_one
  have htz : t ≤ z * ((sUpTail.sum : ℚ) : ℝ) := by
    rw [ht_def, sUp, peval_cons, Rat.cast_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (peval_le_sum sUpTail_NN hz0 hz1.le) hz0
  have ht1 : t ≤ 1 := by nlinarith
  have hexp := Real.exp_bound' ht0 ht1 (n := 10) (by norm_num)
  obtain ⟨-, -, hsum⟩ := upStep_spec (D := 50) sUp_NN hz0 hz1.le 10
  rw [← ht_def] at hsum
  have hrc : (remCoeff : ℝ) = ((sUpTail.sum : ℚ) : ℝ) ^ 10 * 11 / 36288000 := by
    rw [remCoeff]
    generalize sUpTail.sum = S
    push_cast
    norm_num [Nat.factorial]
  have hrem : t ^ 10 * (((10 : ℕ) : ℝ) + 1) / (((10 : ℕ).factorial : ℝ) * ((10 : ℕ) : ℝ)) ≤
      z ^ 10 * (remCoeff : ℝ) := by
    have hpow : t ^ 10 ≤ (z * ((sUpTail.sum : ℚ) : ℝ)) ^ 10 := pow_le_pow_left₀ ht0 htz 10
    rw [hrc, mul_pow] at *
    have hf : (((10 : ℕ).factorial : ℝ) * ((10 : ℕ) : ℝ)) = 36288000 := by
      norm_num [Nat.factorial]
    rw [hf]
    generalize ((sUpTail.sum : ℚ) : ℝ) = S at hpow ⊢
    norm_num
    nlinarith
  rw [upPoly, peval_padd, peval_replicate_append]
  calc Real.exp (Real.li2PowerSeries z / 2) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (li2_le_peval_sUp hz0 hz1)
    _ ≤ _ := hexp
    _ ≤ _ := by linarith

/-! ## Pointwise bounds on the integrand -/

/-- `exp(-Q(x)) = (1 - z) exp(Li₂(z) / 2)` with `z = x⁻²`, for `x > 1`. -/
private theorem exp_neg_Q_eq {x : ℝ} (hx : 1 < x) :
    Real.exp (-Q x) = (1 - (x ^ 2)⁻¹) * Real.exp (Real.li2PowerSeries ((x ^ 2)⁻¹) / 2) := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  have hpos : 0 < 1 - (x ^ 2)⁻¹ := by linarith
  rw [Q, show -(-Real.log (1 - (x ^ 2)⁻¹) - Real.li2PowerSeries ((x ^ 2)⁻¹) / 2) =
    Real.log (1 - (x ^ 2)⁻¹) + Real.li2PowerSeries ((x ^ 2)⁻¹) / 2 by ring, Real.exp_add,
    Real.exp_log hpos]

/-- If `P` has constant term `1`, then `1 - (1 - z) P(z) = z · quotPoly(tail P)(z)`. -/
private theorem one_sub_mul_eq {P : List ℚ} (hP : P.head? = some 1) (z : ℝ) :
    1 - (1 - z) * peval P z = z * peval (quotPoly P.tail) z := by
  obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.mp hP
  simp only [List.tail_cons, quotPoly, peval_padd, peval_pmul, peval_cons, peval_nil]
  push_cast
  ring

private theorem integrand_le_poly {x : ℝ} (hx : 1 < x) :
    integrand x ≤ (x ^ 2)⁻¹ * peval (quotPoly lowPoly.tail) ((x ^ 2)⁻¹) := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  rw [← one_sub_mul_eq lowPoly_head, integrand, exp_neg_Q_eq hx]
  have := peval_lowPoly_le h0.le h1
  have hpos : 0 < 1 - (x ^ 2)⁻¹ := by linarith
  nlinarith

private theorem poly_le_integrand {x : ℝ} (hx : 1 < x) :
    (x ^ 2)⁻¹ * peval (quotPoly upPoly.tail) ((x ^ 2)⁻¹) ≤ integrand x := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  rw [← one_sub_mul_eq upPoly_head, integrand, exp_neg_Q_eq hx]
  have := exp_le_peval_upPoly h0.le h1
  have hpos : 0 < 1 - (x ^ 2)⁻¹ := by linarith
  nlinarith

/-! ## Integrating polynomials in `x⁻²` -/

private theorem inv_sq_pow_eq_rpow {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ((x ^ 2)⁻¹) ^ j = x ^ (-(2 * (j : ℝ))) := by
  rw [Real.rpow_neg hx.le, show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, inv_pow, ← pow_mul]

private theorem integral_inv_sq_pow {j : ℕ} (hj : 1 ≤ j) :
    IntegrableOn (fun x : ℝ => ((x ^ 2)⁻¹) ^ j) (Ioi 1) ∧
      ∫ x in Ioi (1 : ℝ), ((x ^ 2)⁻¹) ^ j = 1 / (2 * (j : ℝ) - 1) := by
  have ha : -(2 * (j : ℝ)) < -1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have heq : EqOn (fun x : ℝ => x ^ (-(2 * (j : ℝ)))) (fun x : ℝ => ((x ^ 2)⁻¹) ^ j) (Ioi 1) :=
    fun x hx => (inv_sq_pow_eq_rpow (lt_trans one_pos hx) j).symm
  refine ⟨(integrableOn_Ioi_rpow_of_lt ha one_pos).congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt ha one_pos,
    Real.one_rpow]
  have h2 : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
  rw [show -(2 * (j : ℝ)) + 1 = -(2 * (j : ℝ) - 1) by ring, div_neg, neg_div, neg_neg]

private theorem integral_poly (G : List ℚ) {j : ℕ} (hj : 1 ≤ j) :
    IntegrableOn (fun x : ℝ => ((x ^ 2)⁻¹) ^ j * peval G ((x ^ 2)⁻¹)) (Ioi 1) ∧
      ∫ x in Ioi (1 : ℝ), ((x ^ 2)⁻¹) ^ j * peval G ((x ^ 2)⁻¹) = integF j G := by
  induction G generalizing j with
  | nil => simp [peval_nil, integF]
  | cons a G ih =>
    obtain ⟨hI, hV⟩ := integral_inv_sq_pow hj
    obtain ⟨hI', hV'⟩ := ih (j := j + 1) (by omega)
    have hfun : (fun x : ℝ => ((x ^ 2)⁻¹) ^ j * peval (a :: G) ((x ^ 2)⁻¹)) =
        fun x => (a : ℝ) * ((x ^ 2)⁻¹) ^ j + ((x ^ 2)⁻¹) ^ (j + 1) * peval G ((x ^ 2)⁻¹) := by
      funext x; rw [peval_cons]; ring
    rw [hfun]
    refine ⟨(hI.const_mul _).add hI', ?_⟩
    rw [integral_add (hI.const_mul _) hI', integral_const_mul, hV, hV', integF]
    push_cast
    ring

/-! ## The enclosure -/

/-- **Rational enclosure of the anonymous-pricing constant.** Define
`C* = 2 + ∫₁^∞ (1 - exp(-Q(x))) dx` using `AnonymousPricingConstant.Q`. Then
`2.620155 ≤ C* < 2.620165`. These are bounds for `C*`, not for the integral alone, and do not
assert an auction revenue or approximation theorem.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Theorem 1, for the definition of `C*`.
The proof integrates polynomial bounds on `x > 1` for Unit 12, Problem 12.1 of
*Simple versus optimal mechanisms*. -/
theorem cStar_mem : (2.620155 : ℝ) ≤ cStar ∧ cStar < 2.620165 := by
  obtain ⟨hIu, hVu⟩ := integral_poly (quotPoly lowPoly.tail) le_rfl
  obtain ⟨hIl, hVl⟩ := integral_poly (quotPoly upPoly.tail) le_rfl
  simp only [pow_one] at hIu hVu hIl hVl
  have hup : ∫ x in Ioi (1 : ℝ), integrand x ≤ integF 1 (quotPoly lowPoly.tail) := by
    rw [← hVu]
    exact setIntegral_mono_on integrableOn_integrand hIu measurableSet_Ioi
      fun x hx => integrand_le_poly hx
  have hlo : (integF 1 (quotPoly upPoly.tail) : ℝ) ≤ ∫ x in Ioi (1 : ℝ), integrand x := by
    rw [← hVl]
    exact setIntegral_mono_on hIl integrableOn_integrand measurableSet_Ioi
      fun x hx => poly_le_integrand hx
  have hu : ((2 + integF 1 (quotPoly lowPoly.tail) : ℚ) : ℝ) < ((2620165 / 10 ^ 6 : ℚ) : ℝ) :=
    by exact_mod_cast upper_check
  have hl : ((2620155 / 10 ^ 6 : ℚ) : ℝ) ≤ ((2 + integF 1 (quotPoly upPoly.tail) : ℚ) : ℝ) :=
    by exact_mod_cast lower_check
  push_cast at hu hl
  unfold cStar
  constructor <;> norm_num <;> linarith

/-- **The integral constant rounds to `2.62016` at five decimal places.** Here `C*` is the
constant `cStar`, equal to two plus the improper integral in `AnonymousPricingConstant`.
Mathlib's `round (10⁵ C*)` is the integer `262016`; `round` rounds a half-integer toward the
larger integer. This is a rounding result, not the equality `C* = 2.62016`.

Source: Unit 12, Problem 12.1 of *Simple versus optimal mechanisms*. The integral is from
Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Theorem 1; this rounding follows from
`cStar_mem`. -/
theorem round_cStar_mul : round (cStar * 10 ^ 5) = 262016 := by
  obtain ⟨h1, h2⟩ := cStar_mem
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

/-- **`C* < 2.6202 < e < ρ`, and `ρ` exceeds `C*` by more than `0.08`.** Here
`C* = cStar`, `e = Real.exp 1`, and `ρ = ExAnteRelaxation.alaeiRho`. These are statements
about three real numbers, not about revenue ratios in a particular auction.

Source: Unit 12, Problem 12.1 of *Simple versus optimal mechanisms*. The integral definition
is from Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Theorem 1; `ρ` is the author-version
constant of Alaei et al., arXiv:1507.02615v1. The proof combines `cStar_mem`, Mathlib's lower
bound on `e`, and the independent bounds `ExAnteRelaxation.exp_one_lt_alaeiRho` and
`ExAnteRelaxation.alaeiRho_mem`. -/
theorem cStar_lt_exp_one_lt_alaeiRho :
    cStar < 2.6202 ∧ (2.6202 : ℝ) < Real.exp 1 ∧ Real.exp 1 < ExAnteRelaxation.alaeiRho ∧
      (0.08 : ℝ) < ExAnteRelaxation.alaeiRho - cStar := by
  obtain ⟨-, h2⟩ := cStar_mem
  have he := Real.exp_one_gt_d9
  have hρ := (ExAnteRelaxation.alaeiRho_mem).1
  refine ⟨by linarith, by linarith, ExAnteRelaxation.exp_one_lt_alaeiRho, by linarith⟩

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
