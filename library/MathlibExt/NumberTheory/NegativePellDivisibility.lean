/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectors

/-!
# Divisibility in the negative Pell sequence

The second coordinate of a power of the fundamental negative Pell solution divides that of
another power exactly when its index divides the other index.
-/

namespace MetaMathlibExt

private theorem negPellG_dvd_mul_index (d n q : ℕ) : negPellG d n ∣ negPellG d (n * q) := by
  induction q with
  | zero => simp [negPellF_zero_negPellG_zero]
  | succ q ih =>
    rw [Nat.mul_succ, (negPell_add d (n * q) n).2]
    exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)

/-- **Divisibility of the second coordinates of negative Pell powers.** Let $d > 1$ be a natural
number such that $x^2 - d y^2 = -1$ has an integer solution, let $(X, Y)$ be its fundamental
solution (the one with $X, Y > 0$ and $Y$ least), and write
$(X + Y \sqrt{d})^n = f_n + g_n \sqrt{d}$. For natural numbers $m$ and $n > 0$ (Hirotsu assumes
$0 < n \le m$; the cases $m < n$ are derived here), $g_n$ divides $g_m$ if and only if $n$ divides
$m$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 11(d) (`integers-2024-A111-thm-11`). -/
public theorem negPellG_dvd_iff (d : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (m n : ℕ) (hn : 0 < n) :
    negPellG d n ∣ negPellG d m ↔ n ∣ m := by
  refine ⟨?_, ?_⟩
  · intro hdiv
    obtain ⟨hX, hY, -⟩ := negPellFund_pos_spec hd hneg
    have hmono := negPellG_strictMono hX hY
    let k := n * (m / n)
    let r := m % n
    have hsplit : k + r = m := Nat.div_add_mod m n
    have hk : negPellG d n ∣ negPellG d k := negPellG_dvd_mul_index d n (m / n)
    rw [← hsplit, (negPell_add d k r).2] at hdiv
    have hprod : negPellG d n ∣ negPellF d k * negPellG d r := by
      simpa only [add_sub_cancel_right] using dvd_sub hdiv (hk.mul_right (negPellF d r))
    -- The signed norm gives an inverse for the first coordinate modulo `negPellG d n`.
    have hnorm := negPell_norm_of_solvable d hneg k
    have hsigned : negPellG d n ∣ (-1 : ℤ) ^ k * negPellG d r := by
      rw [← hnorm, sub_mul]
      have hsq := (hk.mul_right (negPellG d k)).mul_left (d : ℤ)
      rw [← sq] at hsq
      exact dvd_sub (by simpa only [pow_two, mul_assoc] using hprod.mul_left (negPellF d k))
        (hsq.mul_right _)
    have hr : negPellG d n ∣ negPellG d r :=
      ((isUnit_one.neg.pow k).dvd_mul_left).mp hsigned
    have hzero := (negPellF_zero_negPellG_zero d).2
    have hr0 : r = 0 := by
      by_contra hne
      have hrpos : 0 < negPellG d r := hzero ▸ hmono (Nat.pos_of_ne_zero hne)
      exact (not_lt_of_ge (Int.le_of_dvd hrpos hr)) (hmono (Nat.mod_lt m hn))
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨q, rfl⟩
    exact negPellG_dvd_mul_index d n q

end MetaMathlibExt
