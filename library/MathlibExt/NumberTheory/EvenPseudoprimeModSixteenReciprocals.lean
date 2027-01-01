/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal sums in two residue classes modulo sixteen

For an odd prime `p` with odd order of `2` modulo `p`, the two congruence conditions
split the denominators in the window `(exp k, exp (k + 1)]` into two classes. Within
one class consecutive terms are separated by at least sixteen times `p` times that order.
After bounding the first term, logarithmic increments pay for the remaining reciprocals.

## References

* Xuyan Cheng, Paul Kinlaw and Duc Nguyen, *The Reciprocal Sum of Even Pseudoprimes*,
  Journal of Integer Sequences 29 (2026), Article 26.1.3, pp. 1–13, Proposition 12 (p. 9).
-/

namespace MathlibExt.NumberTheory.EvenPseudoprimeModSixteenReciprocals

open Finset

/-- For a finite set of natural numbers in a real interval `[a, b]`
with `0 < a ≤ b` and successive gaps at least `d > 0`, the sum of their
reciprocals is at most `1 / a + (log b - log a) / d`. -/
public theorem sum_reciprocal_le_of_spacing (s : Finset ℕ) {a b d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d)
    (hwin : ∀ n ∈ s, a ≤ n ∧ (n : ℝ) ≤ b)
    (hgap : ∀ m ∈ s, ∀ n ∈ s, m < n → (m : ℝ) + d ≤ n) :
    ∑ n ∈ s, (1 : ℝ) / n ≤ 1 / a + (Real.log b - Real.log a) / d := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)) hd.le)
  | insert n s hlt ih =>
    have hn := hwin n (mem_insert_self n s)
    have hn0 : (0 : ℝ) < n := ha.trans_le hn.1
    rw [sum_insert (fun hn' => (lt_irrefl n) (hlt n hn'))]
    have hlog : Real.log (n : ℝ) ≤ Real.log b := Real.log_le_log hn0 hn.2
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty, add_zero]
      exact (one_div_le_one_div_of_le ha hn.1).trans
        (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)) hd.le))
    · let m := s.max' hs
      have hm : m ∈ s := max'_mem s hs
      have ham := (hwin m (mem_insert_of_mem hm)).1
      have hm0 : (0 : ℝ) < m := ha.trans_le ham
      have hsum := ih ham
        (fun x hx => ⟨(hwin x (mem_insert_of_mem hx)).1, by exact_mod_cast le_max' s x hx⟩)
        (fun x hx y hy => hgap x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      have hstep := hgap m (mem_insert_of_mem hm) n (mem_insert_self n s) (hlt m hm)
      have hlogStep : 1 - (m : ℝ) / n ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        simpa only [inv_div, Real.log_div hn0.ne' hm0.ne'] using
          Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0)
      have hterm : (1 : ℝ) / n ≤ (Real.log (n : ℝ) - Real.log (m : ℝ)) / d := by
        apply (le_div_iff₀ hd).2
        calc
          1 / (n : ℝ) * d = d / n := by ring
          _ ≤ ((n : ℝ) - m) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
          _ = 1 - (m : ℝ) / n := by rw [sub_div, div_self hn0.ne']
          _ ≤ _ := hlogStep
      calc
        _ ≤ (Real.log (n : ℝ) - Real.log (m : ℝ)) / d +
            (1 / a + (Real.log (m : ℝ) - Real.log a) / d) := add_le_add hterm hsum
        _ = 1 / a + (Real.log (n : ℝ) - Real.log a) / d := by rw [sub_div, sub_div, sub_div]; ring
        _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hlog _) hd.le) _

open scoped Classical in
/-- **Reciprocal sum over a residue class restricted modulo 16.** Write $\ell_2(p)$ for the
multiplicative order of $2$ modulo a prime $p$. Let $p$ be an odd prime with $\ell_2(p)$ odd,
let $k$ be a natural number, and let $S$ be the sum of $1/N$ over the integers $N$ with
$e^k < N \le e^{k+1}$, $N \equiv p \pmod{p\,\ell_2(p)}$ and $N \equiv \pm 2 \pmod{16}$. Then
$S \le 1 / (4p\,\ell_2(p))$ whenever $16p\,\ell_2(p) \le e^k$, and in all cases
$S \le (1/8 + 4e^{-k} p\,\ell_2(p)) / (p\,\ell_2(p))$.

The paper's further clauses, involving $z_k$, $c_k$ and $d_k$, are not stated here.

Source: Cheng, Kinlaw and Nguyen, *The Reciprocal Sum of Even Pseudoprimes*, Journal of
Integer Sequences 29 (2026), Article 26.1.3, Proposition 12 (`jis-2026-26.1.3-prop-12`). -/
public theorem sum_inv_modEq_orderOf_mod_sixteen_le {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hl : Odd (orderOf (2 : ZMod p))) (k : ℕ) :
    let S := ∑ N ∈ (Finset.Icc 1 ⌊Real.exp (k + 1)⌋₊).filter (fun N : ℕ =>
        Real.exp k < N ∧ N ≡ p [MOD p * orderOf (2 : ZMod p)] ∧ (N % 16 = 2 ∨ N % 16 = 14)),
      (1 : ℝ) / N
    (16 * p * orderOf (2 : ZMod p) ≤ Real.exp k → S ≤ 1 / (4 * p * orderOf (2 : ZMod p))) ∧
      S ≤ (1 / 8 + 4 * Real.exp (-k) * p * orderOf (2 : ZMod p)) / (p * orderOf (2 : ZMod p)) := by
  classical
  let l := orderOf (2 : ZMod p)
  let M := p * l
  have hlpos : 0 < l := by
    obtain ⟨j, hj⟩ := hl
    change l = 2 * j + 1 at hj
    omega
  have hM : 0 < M := Nat.mul_pos hp.pos hlpos
  have hcop : Nat.Coprime 16 M := by
    simpa only [show 16 = 2 ^ 4 by decide] using
      (Nat.coprime_two_left.mpr (hpodd.mul hl)).pow_left 4
  let a := Real.exp k
  let b := Real.exp (k + 1)
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  let t := (Icc 1 ⌊b⌋₊).filter (fun N : ℕ => a < N ∧ N ≡ p [MOD M])
  let u (r : ℕ) := t.filter (fun N => N % 16 = r)
  have hd : (0 : ℝ) < 16 * M := by positivity
  have hclass (r : ℕ) : ∑ n ∈ u r, (1 : ℝ) / n ≤ 1 / a + 1 / (16 * M) := by
    have hwin : ∀ n ∈ u r, a ≤ n ∧ (n : ℝ) ≤ b := by
      intro n hn
      have ht := mem_filter.mp (mem_filter.mp hn).1
      exact ⟨ht.2.1.le, (Nat.le_floor_iff (ha.le.trans hab)).mp (mem_Icc.mp ht.1).2⟩
    have hgap : ∀ m ∈ u r, ∀ n ∈ u r, m < n → (m : ℝ) + 16 * M ≤ n := by
      intro m hm n hn hmn
      obtain ⟨hm, hm16⟩ := mem_filter.mp hm
      obtain ⟨hn, hn16⟩ := mem_filter.mp hn
      have h16 : m ≡ n [MOD 16] := hm16.trans hn16.symm
      have hmod := (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
      have hdvd := hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hmn.le).mp h16)
        ((Nat.modEq_iff_dvd' hmn.le).mp hmod)
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmn) hdvd
      exact_mod_cast (show m + 16 * M ≤ n by omega)
    have hlog : Real.log b - Real.log a = 1 := by simp [a, b, Real.log_exp]
    simpa only [hlog] using sum_reciprocal_le_of_spacing (u r) ha hab hd hwin hgap
  dsimp only
  have hsplit : (Icc 1 ⌊b⌋₊).filter (fun N : ℕ =>
      a < N ∧ N ≡ p [MOD M] ∧ (N % 16 = 2 ∨ N % 16 = 14)) = u 2 ∪ u 14 := by
    ext N
    simp only [u, t, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint (u 2) (u 14) := by
    refine disjoint_left.mpr fun n h₂ h₁₄ => ?_
    have h := (mem_filter.mp h₂).2.symm.trans (mem_filter.mp h₁₄).2
    omega
  rw [show p * orderOf (2 : ZMod p) = M from rfl, hsplit, sum_union hdisj]
  have hsum := add_le_add (hclass 2) (hclass 14)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · intro hlarge
    have hfirst : 1 / a ≤ 1 / (16 * (M : ℝ)) :=
      one_div_le_one_div_of_le hd (by simpa only [a, M, l, Nat.cast_mul, mul_assoc] using hlarge)
    calc
      _ ≤ (1 / a + 1 / (16 * ↑M)) + (1 / a + 1 / (16 * ↑M)) := hsum
      _ ≤ 1 / (4 * (M : ℝ)) := by
        have hscale : 1 / (4 * (M : ℝ)) = 4 * (1 / (16 * (M : ℝ))) := by
          field_simp
          ring
        rw [hscale]
        linarith
      _ = _ := by push_cast [M, l]; ring
  · have hneg : Real.exp (-(k : ℝ)) = 1 / a := by rw [Real.exp_neg, one_div]
    calc
      _ ≤ (1 / a + 1 / (16 * ↑M)) + (1 / a + 1 / (16 * ↑M)) := hsum
      _ ≤ (1 / 8 + 4 * (1 / a) * (M : ℝ)) / M := by
        have hscale : (1 / 8 + 4 * (1 / a) * (M : ℝ)) / M =
            2 * (1 / (16 * (M : ℝ))) + 4 * (1 / a) := by
          field_simp
          ring
        rw [hscale]
        linarith [one_div_pos.mpr ha]
      _ = _ := by rw [hneg]; push_cast [M, l]; ring

end MathlibExt.NumberTheory.EvenPseudoprimeModSixteenReciprocals
