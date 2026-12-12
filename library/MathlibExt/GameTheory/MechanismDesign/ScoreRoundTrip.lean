/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Round-trip exposure in a logarithmic scoring market -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ScoreRoundTrip
open Finset Real

/-- **Realized payment for a sequence of probability revisions.** The report $p_i$ is
its strictly positive quoted probability of the event that eventually occurs. Revision
$i$ pays the change in the logarithmic score multiplied by its announced liquidity $b_i$.
A round trip returns to its opening quote. The account is for the report sequence as a whole; a
positive payment for one outcome is not a guarantee of a gain on every outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives the logarithmic
score. The liquidity-weighted update payments are defined here. -/
def payment (m : ℕ) (b p : ℕ → ℝ) := ∑ i ∈ range m, b i * (log (p (i + 1)) - log (p i))

/-- **Liquidity changes determine the entire round-trip payment interval.** Let there be
$n+1$ updates, an opening and closing quote $q$, and intermediate reports in $[l,h]$ with
$0<l<q<h≤1$. At junction $i$ set $c_i=b_i-b_{i+1}$. The greatest realized round-trip
payment sums the larger of $c_i\log(l/q)$ and $c_i\log(h/q)$ over the $n$ junctions;
the least sums the smaller. Every payment between the two is attainable, and the width
of this interval is $\log(h/l)\sum_i|c_i|$. Thus every round trip pays zero exactly
when all consecutive multipliers agree. The report path may be chosen deterministically.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, specifies log scores.
The endpoint-constrained payment range is derived here. -/
theorem rangeOfPayments (n : ℕ) (b : ℕ → ℝ) (l q h : ℝ) (lp : 0 < l)
    (lq : l < q) (qh : q < h) (cap : h ≤ 1) :
    let a := log l - log q; let z := log h - log q; let c := fun i => b i - b (i + 1)
    let L := ∑ i ∈ range n, min (c i * a) (c i * z); let H := ∑ i ∈ range n, max (c i * a) (c i * z)
    let valid := fun p : ℕ → ℝ => p 0=q ∧ p (n + 1)=q ∧ ∀ i<n, p (i + 1) ∈ Set.Icc l h
    {v | ∃ p, valid p ∧ payment (n + 1) b p=v}=Set.Icc L H ∧
      H - L=(log h - log l)*∑ i ∈ range n,|c i| ∧
      ((∀ p, valid p → payment (n + 1) b p=0) ↔ ∀ i<n, b i=b (i + 1)) ∧
      ∀ p, valid p → ∀ i ≤ n + 1, p i ∈ Set.Ioc 0 1 := by
  intro a z c L H valid
  have qp := lp.trans lq; have hp := qp.trans qh
  have az : a < z := sub_lt_sub_right (strictMonoOn_log lp (lp.trans (lq.trans qh)) (lq.trans qh)) _
  have ordered : L ≤ H := sum_le_sum (fun _ _ => min_le_max ..)
  have parts p (m : ℕ) : payment (m + 1) b p=b m * (log (p (m + 1)) - log (p 0))+
      ∑ i ∈ range m, c i * (log (p (i + 1)) - log (p 0)) := by
    induction m with
    | zero => simp [payment]
    | succ m ih => dsimp [payment] at ih ⊢; rw [sum_range_succ, ih, sum_range_succ]; dsimp [c]; ring
  have trip p (v : valid p) :
      payment (n + 1) b p=∑ i ∈ range n, c i * (log (p (i + 1)) - log q) := by
    rw [parts, v.1, v.2.1]; ring
  let lo := fun i => if 0 ≤ c i then a else z
  let hi := fun i => if 0 ≤ c i then z else a
  have localLo i : c i * lo i=min (c i * a) (c i * z) := by
    dsimp [lo]; split_ifs with s
    · exact (min_eq_left (mul_le_mul_of_nonneg_left az.le s)).symm
    · exact (min_eq_right (mul_le_mul_of_nonpos_left az.le (le_of_not_ge s))).symm
  have localHi i : c i * hi i=max (c i * a) (c i * z) := by
    dsimp [hi]; split_ifs with s
    · exact (max_eq_right (mul_le_mul_of_nonneg_left az.le s)).symm
    · exact (max_eq_left (mul_le_mul_of_nonpos_left az.le (le_of_not_ge s))).symm
  have attain t (t0 : 0 ≤ t) (t1 : t ≤ 1) :
      ∃ p, valid p ∧ payment (n + 1) b p=(1 - t) * L + t * H := by
    let y := fun i => (1 - t) * lo i + t * hi i
    let p := fun j => if j=0 ∨ n<j then q else exp (log q + y (j - 1))
    have mid i (ii : i < n) : p (i + 1)=exp (log q + y i) := by simp [p, show ¬ n < i + 1 by omega]
    have path : valid p := by
      refine ⟨by simp [p], by simp [p], ?_⟩; intro i ii; rw [mid _ ii]
      have ybox : y i ∈ Set.Icc a z := by
        dsimp [y, lo, hi]; split_ifs <;> constructor <;>
          nlinarith only [mul_nonneg t0 (sub_nonneg.mpr az.le),
          mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr az.le)]
      rw [← exp_log lp,← exp_log hp]; constructor <;> apply exp_le_exp.mpr <;>
        dsimp [a, z] at ybox <;> linarith [ybox.1, ybox.2]
    refine ⟨p, path, ?_⟩; rw [trip _ path]; dsimp [L, H]; rw [mul_sum, mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i ii; rw [mid _ (mem_range.mp ii), log_exp,← localLo,← localHi]
    dsimp [y]; ring
  have image : {v | ∃ p, valid p ∧ payment (n + 1) b p=v}=Set.Icc L H := by
    ext w; constructor
    · rintro ⟨p, path, rfl⟩; rw [trip _ path]; constructor <;> apply sum_le_sum <;> intro i ii
      all_goals have box := path.2.2 i (mem_range.mp ii)
      all_goals have low := log_le_log lp box.1
      all_goals have high := log_le_log (lp.trans_le box.1) box.2
      all_goals have ab : a ≤ log (p (i + 1)) - log q := sub_le_sub_right low _
      all_goals have bz : log (p (i + 1)) - log q ≤ z := sub_le_sub_right high _
      all_goals by_cases s : 0 ≤ c i
      · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left ab s)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left bz (le_of_not_ge s))
      · exact (mul_le_mul_of_nonneg_left bz s).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonpos_left ab (le_of_not_ge s)).trans (le_max_left ..)
    · rintro ⟨wl, wh⟩; rcases eq_or_lt_of_le ordered with eq|strict
      · obtain ⟨p, v, e⟩ := attain 0 le_rfl zero_le_one; exact ⟨p, v, by linarith⟩
      · let t := (w - L) / (H - L); have gap := sub_pos.mpr strict
        obtain ⟨p, v, e⟩ := attain t (div_nonneg (sub_nonneg.mpr wl) gap.le)
          ((div_le_one gap).2 (by linarith))
        exact ⟨p, v, by linarith only [e, div_mul_cancel₀ (w - L) gap.ne']⟩
  have width : H - L=(log h - log l)*∑ i ∈ range n,|c i| := by
    dsimp [H, L]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
    rw [← localLo,← localHi]; dsimp [lo, hi]; split_ifs with s
    · rw [abs_of_nonneg s]; dsimp [z, a]; ring
    · rw [abs_of_neg (lt_of_not_ge s)]; dsimp [z, a]; ring
  refine ⟨image, width,⟨?_, ?_⟩, ?_⟩
  · intro flat i ii; obtain ⟨p, v, e⟩ := attain 0 le_rfl zero_le_one
    obtain ⟨r, u, f⟩ := attain 1 zero_le_one le_rfl; rw [flat p v] at e; rw [flat r u] at f
    have pos : 0 < log h - log l := by dsimp [a, z] at az; linarith only [az]
    have zero : (log h - log l) * (∑ i ∈ range n,|c i|)=0 := by linarith only [e, f, width]
    have nil := (mul_eq_zero.mp zero).resolve_left pos.ne'
    have each := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ range n) => abs_nonneg (c i))).1 nil
    exact sub_eq_zero.mp (abs_eq_zero.mp (each i (mem_range.mpr ii)))
  · intro flat p v; rw [trip _ v]; apply sum_eq_zero; intro i ii; simp [c, flat i (mem_range.mp ii)]
  · intro p v i ii; have qc : q ∈ Set.Ioc 0 1 := ⟨qp, qh.le.trans cap⟩
    by_cases a : i=0
    · simpa [a, v.1] using qc
    · by_cases e : i=n + 1
      · simpa [e, v.2.1] using qc
      · have box := v.2.2 (i - 1) (by omega); rw [show i - 1 + 1=i by omega] at box
        exact ⟨lp.trans_le box.1, box.2.trans cap⟩

end MathlibExt.GameTheory.ScoreRoundTrip
