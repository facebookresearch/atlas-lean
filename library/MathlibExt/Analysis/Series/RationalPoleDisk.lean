/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp

/-! # Convergence of a reduced rational power series -/

public section

open Filter Finset Polynomial
open scoped Topology

namespace PowerSeries

private noncomputable abbrev term (S : PowerSeries ℂ) (z : ℂ) : ℕ → ℂ := fun n => coeff n S * z ^ n

private lemma poly_hasSum (p : ℂ[X]) (z : ℂ) : HasSum (term p z) (p.eval z) := by
  unfold term
  simp only [Polynomial.coeff_coe]
  rw [eval_eq_sum, Polynomial.sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by simp [notMem_support_iff.mp hk]

private lemma term_add (S T : PowerSeries ℂ) (z : ℂ) :
    term (S + T) z = fun n => term S z n + term T z n := by
  funext n; simp only [term, map_add, add_mul]

private lemma term_mul (S T : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    term (S*T) z n = ∑ ij ∈ antidiagonal n, term S z ij.1 * term T z ij.2 := by
  simp only [term, coeff_mul, sum_mul]; apply sum_congr rfl; intro ij hij
  rw [← mem_antidiagonal.mp hij, pow_add]; ring

private lemma abs_mul {S T : PowerSeries ℂ} {z : ℂ} (hs : Summable (fun n => ‖term S z n‖))
    (ht : Summable (fun n => ‖term T z n‖)) : Summable (fun n => ‖term (S*T) z n‖) := by
  simpa only [term_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hs ht

-- Multiplying by a polynomial gives a finite linear combination of shifted coefficient sequences.
private lemma decay_poly_mul {S : PowerSeries ℂ} {z : ℂ} (hs : Tendsto (term S z) atTop (𝓝 0))
    (p : ℂ[X]) : Tendsto (term ((p : PowerSeries ℂ)*S) z) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, add_mul, term_add]; simpa only [add_zero] using hp.add hq
  | monomial m c =>
    apply (tendsto_add_atTop_iff_nat m).mp
    have he (n : ℕ) : term (((Polynomial.monomial m c : ℂ[X]) : PowerSeries ℂ)*S) z (n+m) =
        (c*z^m) * term S z n := by
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coe_C, mul_assoc]; simp only [term, coeff_C_mul, coeff_X_pow_mul, pow_add]; ring
    simpa only [he, mul_zero] using hs.const_mul (c*z^m)

private lemma neg_invUnitsSub_mul {w : ℂ} (hw : w ≠ 0) :
    -invUnitsSub (Units.mk0 w hw) * (X - C w) = 1 := by
  rw [neg_mul, ← mul_neg, neg_sub]; simpa using invUnitsSub_mul_sub (Units.mk0 w hw)

private lemma term_neg_invUnitsSub {w : ℂ} (hw : w ≠ 0) (z : ℂ) (n : ℕ) :
    term (-invUnitsSub (Units.mk0 w hw)) z n = -w⁻¹ * (z/w)^n := by
  simp only [term, map_neg, coeff_invUnitsSub, one_divp,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [div_pow, pow_succ]; field_simp

private lemma abs_of_no_root {S : PowerSeries ℂ} (p q : ℂ[X]) {z : ℂ}
    (h : (q : PowerSeries ℂ) * S = p) (hr : ∀ w, q.IsRoot w → ‖z‖ < ‖w‖) :
    Summable (fun n => ‖term S z n‖) := by
  by_cases hc : q.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hc
    have hcz : c ≠ 0 := fun e => (lt_irrefl ‖z‖) (hr z (by simp [Polynomial.IsRoot, e]))
    have he : S = ((Polynomial.C c⁻¹ * p : ℂ[X]) : PowerSeries ℂ) := by
      rw [Polynomial.coe_mul, ← h, Polynomial.coe_C, Polynomial.coe_C, ← mul_assoc, ← map_mul]
      simp [hcz]
    rw [he]; exact (poly_hasSum _ _).summable.norm
  · obtain ⟨w, hw⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hc))
    obtain ⟨d, hd⟩ := dvd_iff_isRoot.mpr hw
    have hsmall := hr w hw
    have hw' : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hsmall)
    let T := (X - C w) * S
    have hT : (d : PowerSeries ℂ) * T = p := by
      rw [hd, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] at h
      dsimp [T]; rwa [← mul_assoc, mul_comm (d : PowerSeries ℂ)]
    have hs := abs_of_no_root p d hT fun v hv => hr v (by
      simp [hd, Polynomial.IsRoot] at hv ⊢; tauto)
    have hi : Summable (fun n => ‖term (-invUnitsSub (Units.mk0 w hw')) z n‖) := by
      simp only [term_neg_invUnitsSub hw', norm_mul, norm_pow]
      apply Summable.mul_left; apply summable_geometric_of_lt_one (norm_nonneg _)
      rwa [norm_div, div_lt_one (norm_pos_iff.mpr hw')]
    have he : S = -invUnitsSub (Units.mk0 w hw') * T := by
      rw [show -invUnitsSub (Units.mk0 w hw') * T = _ from
        (mul_assoc (-invUnitsSub (Units.mk0 w hw')) (X-C w) S).symm, neg_invUnitsSub_mul hw',
        one_mul]
    rw [he]; exact abs_mul hi hs
termination_by q.natDegree
decreasing_by
  have hd0 : d ≠ 0 := fun h => hc (by simp [hd, h])
  rw [hd, natDegree_mul (X_sub_C_ne_zero _) hd0, natDegree_X_sub_C]; omega

/-- **Term decay for a reduced rational power series.** Let $P,Q$ be coprime complex polynomials
and let $S=\sum_{n\ge0}a_n X^n$ satisfy $QS=P$ as formal series. For any complex $z$, the terms
$a_n z^n$ tend to zero if and only if $|z|<|w|$ for every complex root $w$ of $Q$.

Source: proved here. -/
theorem rational_terms_tendsto_zero_iff {S : PowerSeries ℂ} {p q : ℂ[X]} (hc : IsCoprime p q)
    (h : (q : PowerSeries ℂ) * S = p) (z : ℂ) :
    Tendsto (fun n => coeff n S * z ^ n) atTop (𝓝 0) ↔ ∀ w, q.IsRoot w → ‖z‖ < ‖w‖ := by
  constructor
  · intro hs w hw
    obtain ⟨a,b,hab⟩ := hc
    let U := (a : PowerSeries ℂ)*S + b
    have hu : (q : PowerSeries ℂ) * U = 1 := by
      have e := congrArg (fun f : ℂ[X] => (f : PowerSeries ℂ)) hab
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one] at e
      dsimp [U]; rw [← e, ← h]; ring
    have hu' : Tendsto (term U z) atTop (𝓝 0) := by
      dsimp only [U]; rw [term_add]
      simpa only [add_zero] using
        (decay_poly_mul hs a).add (poly_hasSum b z).summable.tendsto_atTop_zero
    obtain ⟨d, hd⟩ := dvd_iff_isRoot.mpr hw
    let T := (d : PowerSeries ℂ)*U
    have ht : (X - C w) * T = 1 := by
      simpa only [hd, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
        mul_assoc, T] using hu
    have hw' : w ≠ 0 := by
      intro e; have eq := congrArg (constantCoeff (R := ℂ)) ht; simp [e] at eq
    have he : -invUnitsSub (Units.mk0 w hw') = T := by
      calc -invUnitsSub (Units.mk0 w hw')
          = -invUnitsSub (Units.mk0 w hw') * ((X-C w)*T) := by rw [ht, mul_one]
        _ = T := by rw [← mul_assoc, neg_invUnitsSub_mul hw', one_mul]
    have H : Tendsto (term (-invUnitsSub (Units.mk0 w hw')) z) atTop (𝓝 0) :=
      he ▸ decay_poly_mul hu' d
    have hp : Tendsto (fun n : ℕ => (z/w)^n) atTop (𝓝 0) := by
      simpa [term_neg_invUnitsSub hw', ← mul_assoc, hw'] using H.const_mul (-w)
    simpa [norm_div, div_lt_one (norm_pos_iff.mpr hw')] using
      tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
  · intro hr; exact (abs_of_no_root p q h hr).of_norm.tendsto_atTop_zero

/-- **Ordinary convergence and value of a reduced rational power series.** Suppose $P,Q$ are
coprime complex polynomials and $QS=P$ formally, with $S=\sum_{n\ge0}a_n X^n$. The ordinary
partial sums of $\sum a_n z^n$ tend to $L$ if and only if $|z|<|w|$ for every root $w$ of $Q$
and $L=P(z)/Q(z)$. In particular no point on the circle through a nearest pole is included.

Source: proved here. -/
theorem rational_partial_sums_iff {S : PowerSeries ℂ} {p q : ℂ[X]} (hc : IsCoprime p q)
    (h : (q : PowerSeries ℂ) * S = p) (z L : ℂ) :
    Tendsto (fun N => ∑ n ∈ range N, coeff n S * z ^ n) atTop (𝓝 L) ↔
      (∀ w, q.IsRoot w → ‖z‖ < ‖w‖) ∧ L = p.eval z / q.eval z := by
  have series (hr : ∀ w, q.IsRoot w → ‖z‖ < ‖w‖) : HasSum (term S z) (p.eval z / q.eval z) := by
    have hs := abs_of_no_root p q h hr
    have hq := poly_hasSum q z
    have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hq.summable.norm hs
    simp only [← term_mul, h, hq.tsum_eq, (poly_hasSum p z).tsum_eq] at e
    have hn : q.eval z ≠ 0 := fun ez => lt_irrefl _ (hr z ez)
    rw [← (eq_div_iff hn).mpr ((mul_comm ..).trans e)]; exact hs.of_norm.hasSum
  constructor
  · intro H
    have dec : Tendsto (term S z) atTop (𝓝 0) := by
      simpa [term, Function.comp_def, sum_range_succ] using (H.comp (tendsto_add_atTop_nat 1)).sub H
    have hr := (rational_terms_tendsto_zero_iff hc h z).mp dec
    exact ⟨hr, tendsto_nhds_unique H (series hr).tendsto_sum_nat⟩
  · rintro ⟨hr, rfl⟩; exact (series hr).tendsto_sum_nat

end PowerSeries
