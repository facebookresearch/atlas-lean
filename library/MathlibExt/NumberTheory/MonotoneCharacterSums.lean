/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith

/-!
# Cancellation of character sums with monotone weights
-/

namespace DirichletCharacter
open Finset
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private lemma block (hc : χ ≠ 1) (a : ℕ) : (∑ i ∈ range q, χ ((a+i : ℕ) : ZMod q)) = 0 := by
  have hv (x : Fin q) : ZMod.finEquiv q x = (x.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact (ZMod.natCast_zmod_val (n := m+1) x).symm
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [Nat.cast_add, ← hv]
  calc _ = ∑ x : ZMod q, χ (a+x) := Equiv.sum_comp (ZMod.finEquiv q).toEquiv _
       _ = ∑ x : ZMod q, χ x := Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) _
       _ = _ := MulChar.sum_eq_zero_of_ne_one hc

private lemma partialBound (hc : χ ≠ 1) (a k : ℕ) :
    ‖∑ i ∈ range k, χ ((a+i : ℕ) : ZMod q)‖ ≤ q := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases hk : k < q
    · calc _ ≤ ∑ _i ∈ range k, (1 : ℝ) := norm_sum_le_of_le _ fun i _ => χ.norm_le_one _
           _ ≤ _ := by simpa using (show (k : ℝ) ≤ q by exact_mod_cast hk.le)
    · have he : k = q + (k-q) := by omega
      conv_lhs => rw [he, sum_range_add, block hc, zero_add]
      simpa only [← Nat.add_assoc] using ih (k-q) (by have := NeZero.pos q; omega) (a+q)

/-- **Monotone weights in a nonprincipal character sum.** For a nonprincipal complex Dirichlet
character modulo $q>0$, suppose the real weights $f$ are monotone in either direction on the
integer interval $[a,a+b]$. The sum of $f(n)\chi(n)$ over that interval has magnitude at most
$q(|f(a+b)|+|f(a+b)-f(a)|)$.

Source: T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §6, Lemma 71. The explicit endpoint bound for inclusive integer intervals is derived here. -/
public theorem norm_sum_monotone_weights (hc : χ ≠ 1) (f : ℕ → ℝ) (a b : ℕ)
    (hm : MonotoneOn f (Set.Icc a (a + b)) ∨ AntitoneOn f (Set.Icc a (a + b))) :
    ‖∑ i ∈ range (b + 1), f (a + i) • χ ((a + i : ℕ) : ZMod q)‖ ≤
      q * (|f (a + b)| + |f (a + b) - f a|) := by
  let w (i : ℕ) := f (a+i)
  let S (k : ℕ) := ∑ i ∈ range k, χ ((a+i : ℕ) : ZMod q)
  have hsum : ∑ i ∈ range b, |w (i+1)-w i| = |w b-w 0| := by
    have htel : (∑ i ∈ range b, (w (i+1)-w i)) = w b-w 0 := sum_range_sub w b
    have hmemb (i : ℕ) (hi : i ≤ b) : a+i ∈ Set.Icc a (a+b) := ⟨by omega, by omega⟩
    rcases hm with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (h (hmemb 0 (by omega)) (hmemb b le_rfl) (by omega)))]
      refine (sum_congr rfl fun i hi => abs_of_nonneg ?_).trans htel
      exact sub_nonneg.mpr (h (hmemb i (mem_range.mp hi).le) (hmemb _ (mem_range.mp hi)) (by omega))
    · rw [abs_of_nonpos (sub_nonpos.mpr (h (hmemb 0 (by omega)) (hmemb b le_rfl) (by omega))),
        ← htel]
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i hi
      exact abs_of_nonpos (sub_nonpos.mpr (h (hmemb i (mem_range.mp hi).le)
        (hmemb _ (mem_range.mp hi)) (by omega)))
  rw [sum_range_by_parts]; change ‖w b • S (b+1) - ∑ i ∈ range b, (w (i+1)-w i) • S (i+1)‖ ≤ _
  calc
    _ ≤ ‖w b • S (b+1)‖ + ‖∑ i ∈ range b, (w (i+1)-w i) • S (i+1)‖ := norm_sub_le ..
    _ ≤ |w b| * q + ∑ i ∈ range b, |w (i+1)-w i| * q := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact partialBound hc _ _
      · apply norm_sum_le_of_le; intro i _
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact partialBound hc _ _
    _ = _ := by rw [← sum_mul, hsum]; dsimp [w]; ring

end DirichletCharacter
