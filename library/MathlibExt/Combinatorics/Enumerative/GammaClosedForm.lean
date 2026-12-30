/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem catalan_succ_mul_ratio (j : ℕ) :
    ((j : ℝ) + 1 + 1) * (catalan (j + 1) : ℝ)
      = 2 * (2 * (j : ℝ) + 1) * (catalan j : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  replace h := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h
  exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero j) (by linear_combination h)

private theorem Fterm_rec (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n / 2) :
    (-1 / 4 : ℝ) ^ k * (Nat.choose n (2 * k) : ℝ) * (catalan k : ℝ)
    = (1 + 2 * (k : ℝ) / ((n : ℝ) + 2)) *
        ((-1 / 4 : ℝ) ^ k * (Nat.choose (n - 1) (2 * k) : ℝ) * (catalan k : ℝ))
      + ((2 * (k : ℝ) - (n : ℝ) - 1) / ((n : ℝ) + 2)) *
        ((-1 / 4 : ℝ) ^ (k - 1) * (Nat.choose (n - 1) (2 * (k - 1)) : ℝ) *
          (catalan (k - 1) : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 * j + 2 ≤ n by omega)
  have hodd := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (r + 2 * j + 1) (2 * j))
  have heven := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_succ_right_eq (r + 2 * j + 1) (2 * j + 1))
  rw [show r + 2 * j + 1 - 2 * j = r + 1 by omega] at hodd
  rw [show r + 2 * j + 1 - (2 * j + 1) = r by omega] at heven
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, show r + (2 * j + 2) = r + 2 * j + 1 + 1 by ring,
    Nat.choose_succ_succ', Nat.add_sub_cancel, Nat.add_sub_cancel]
  push_cast at hodd heven ⊢
  field_simp
  linear_combination (-1 / 4 : ℝ) ^ j *
    (catalan (j + 1) / 4 * heven - catalan j * hodd
      - (r + 2 * j + 1).choose (2 * j + 1) / 2 * catalan_succ_mul_ratio j)

private theorem Fterm_zero (n : ℕ) :
    (-1 / 4 : ℝ) ^ (0 : ℕ) * (Nat.choose n (2 * 0) : ℝ) * (catalan 0 : ℝ) = 1 := by
  simp [catalan_zero]

private theorem Fterm_vanish (t : ℕ) (ht : 1 ≤ t) :
    (-1 / 4 : ℝ) ^ t * (Nat.choose (2 * t - 1) (2 * t) : ℝ) * (catalan t : ℝ) = 0 := by
  have h0 : Nat.choose (2 * t - 1) (2 * t) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp [h0]

/--
**Closed form of the Eloe–Kublik gamma array.** Let $\gamma_{n,k}$, for natural numbers $n$ and
$k$, be real numbers such that $\gamma_{n,0} = 1$ for every $n$, $\gamma_{2n-1,n} = 0$ for every
$n \ge 1$, and

$$\gamma_{n,k} = (1 + \frac{2k}{n+2})\,\gamma_{n-1,k} + \frac{2k-n-1}{n+2}\,\gamma_{n-1,k-1}$$

whenever $n \ge 2$ and $1 \le k \le \lfloor n/2 \rfloor$. Then
$\gamma_{n,k} = (-\frac{1}{4})^k \binom{n}{2k} C_k$ for all natural numbers $n$ and $k$ with
$k \le \lfloor n/2 \rfloor$, where $C_k$ is the $k$-th Catalan number.

Proves `Wanted` entry `gamma_closed_form`.

Source: Paul Eloe and Catherine Kublik, "When Numerical Analysis Crosses
Paths with Catalan and Generalized Motzkin Numbers," Journal of Integer
Sequences 21 (2018), Article 18.8.4, Theorem `closedform_thm`, lines 390-396,
<https://cs.uwaterloo.ca/journals/JIS/VOL21/Kublik/kublik2.tex>; the recursion
and initial conditions are equation `gamma_linear_recursion`, lines 87-91.
-/
theorem gamma_closed_form : ∀ (γ : ℕ → ℕ → ℝ),
    (∀ n : ℕ, γ n 0 = 1) →
    (∀ n : ℕ, 1 ≤ n → γ (2 * n - 1) n = 0) →
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n / 2 →
      γ n k = (1 + 2 * (k : ℝ) / ((n : ℝ) + 2)) * γ (n - 1) k +
        (2 * (k : ℝ) - (n : ℝ) - 1) / ((n : ℝ) + 2) * γ (n - 1) (k - 1)) →
    ∀ n k : ℕ, k ≤ n / 2 →
      γ n k = (-1 / 4 : ℝ) ^ k * (Nat.choose n (2 * k) : ℝ) * (catalan k : ℝ) := by
  intro γ h0 hvan hrec n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [h0 0]
    exact (Fterm_zero 0).symm
  | succ m ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [h0 (m + 1)]
      exact (Fterm_zero (m + 1)).symm
    · have hk1 : 1 ≤ k := by omega
      have hm2 : 2 ≤ m + 1 := by omega
      have hrec_eq := hrec (m + 1) k hm2 hk1 hk
      have hF := Fterm_rec (m + 1) k hm2 hk1 hk
      simp only [Nat.add_sub_cancel] at hrec_eq hF
      have hkm : k ≤ m / 2 ∨ m + 1 = 2 * k := by omega
      have e1 : γ m k = (-1 / 4 : ℝ) ^ k * (Nat.choose m (2 * k) : ℝ) * (catalan k : ℝ) := by
        rcases hkm with h | h
        · exact ih k h
        · have hmk : m = 2 * k - 1 := by omega
          have hz1 : γ m k = 0 := by
            rw [hmk]
            exact hvan k hk1
          have hz2 : (-1 / 4 : ℝ) ^ k * (Nat.choose m (2 * k) : ℝ) * (catalan k : ℝ) = 0 := by
            rw [hmk]
            exact Fterm_vanish k hk1
          rw [hz1, hz2]
      have hkm1 : k - 1 ≤ m / 2 := by omega
      have e2 : γ m (k - 1)
          = (-1 / 4 : ℝ) ^ (k - 1) * (Nat.choose m (2 * (k - 1)) : ℝ)
            * (catalan (k - 1) : ℝ) :=
        ih (k - 1) hkm1
      rw [hrec_eq, e1, e2]
      exact hF.symm

end MetaMathlibExt
