/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciToeplitz
public import MathlibExt.LinearAlgebra.Matrix.PositiveMinors
import MathlibExt.LinearAlgebra.Matrix.TotallyPositiveInitialMinors
import MathlibExt.NumberTheory.Recurrences.HyperFibonacciLogConcave
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total positivity of hyper-Fibonacci Toeplitz matrices

Column reversal converts the full determinant into a shifted Hankel determinant. Smaller solid
minors are Toeplitz determinants with shifted centers. To pass from solid to arbitrary minors
of bounded order, complete a short rectangular strip to a totally positive square: fill new
entries in row order, using the positive northwest cofactor at each step. Apply this first to
consecutive rows, then to the transpose on the selected columns.
-/

open Matrix Filter

namespace MetaMathlibExt

private abbrev solid (A : ℕ → ℕ → ℝ) (k i j : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun u v => A (i + u) (j + v)

private def rectPos (A : ℕ → ℕ → ℝ) (m n : ℕ) : Prop :=
  ∀ k i j, i + k ≤ m → j + k ≤ n → 0 < (solid A k i j).det

-- Cofactor of the southeast entry, with no sign change.
private lemma bump_det {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (z : ℝ) :
    (of fun i j => if i = Fin.last k ∧ j = Fin.last k then A i j + z else A i j).det =
      A.det + z * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  let B := of fun i j => if i = Fin.last k ∧ j = Fin.last k then A i j + z else A i j
  have he (j : Fin (k + 1)) : B.submatrix Fin.castSucc j.succAbove =
      A.submatrix Fin.castSucc j.succAbove := by
    ext x y
    simp [B, Fin.castSucc_ne_last]
  change B.det = _
  rw [det_succ_row B (Fin.last k), det_succ_row A (Fin.last k)]
  simp only [Fin.succAbove_last, he, Fin.sum_univ_castSucc, B, of_apply,
    Fin.castSucc_ne_last, and_false, ↓reduceIte, and_self, Fin.val_last,
    pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  ring

-- Complete one row, from left to right. Only the new southeast corners impose constraints.
private lemma extend_row {A : ℕ → ℕ → ℝ} {m n : ℕ} (hA : rectPos A m n) :
    ∃ B, (∀ i < m, B i = A i) ∧ rectPos B (m + 1) n := by
  suffices aux : ∀ l ≤ n, ∃ B, (∀ i < m, B i = A i) ∧ rectPos B (m + 1) l from aux n le_rfl
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨A, fun _ _ => rfl, fun k i j _ hj => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [det_fin_zero]
  | succ l ih =>
    intro hl
    obtain ⟨B, hB, hleft⟩ := ih (by omega)
    let C (z : ℝ) (u v : ℕ) := if u = m ∧ v = l then B u v + z else B u v
    have above (k i j : ℕ) (hi : i + k ≤ m) (hj : j + k ≤ n) : 0 < (solid B k i j).det := by
      have e : solid B k i j = solid A k i j := by
        ext u v
        exact congrFun (hB (i + u) (by have := u.isLt; omega)) _
      rw [e]
      exact hA k i j hi hj
    have corner (t : Fin (m + 1)) : ∀ᶠ z : ℝ in atTop, ∀ i j, i + t.val = m → j + t.val = l →
        0 < (solid (C z) (t.val + 1) i j).det := by
      let i := m - t.val
      let j := l - t.val
      by_cases ht : t.val ≤ l
      · have hc := above t.val i j (by dsimp [i]; omega) (by dsimp [j]; omega)
        let D := (solid B (t.val + 1) i j).det
        let a := (solid B t.val i j).det
        filter_upwards [eventually_gt_atTop (-D / a)] with z hz
        rintro i' j' hi hj
        obtain rfl : i' = i := by dsimp [i]; omega
        obtain rfl : j' = j := by dsimp [j]; omega
        have eqn : solid (C z) (t.val + 1) i j = of fun u v : Fin (t.val + 1) =>
            if u = Fin.last t.val ∧ v = Fin.last t.val then solid B (t.val + 1) i j u v + z
            else solid B (t.val + 1) i j u v := by
          ext u v
          have he : i + u.val = m ∧ j + v.val = l ↔ u = Fin.last t.val ∧ v = Fin.last t.val := by
            simp only [Fin.ext_iff, Fin.val_last]
            omega
          simp only [solid, of_apply, C, he]
        rw [eqn, bump_det (solid B (t.val + 1) i j) z]
        change 0 < D + z * a
        linarith [(div_lt_iff₀ hc).mp hz]
      · exact Eventually.of_forall fun _ _ _ _ hj => by omega
    obtain ⟨z, hz⟩ := (eventually_all.2 corner).exists
    refine ⟨C z, fun i hi => by simpa [C, hi.ne] using hB i hi, ?_⟩
    intro k i j hi hj
    cases k with
    | zero => simp [det_fin_zero]
    | succ t =>
      by_cases hc : i + t = m ∧ j + t = l
      · exact hz (⟨t, by omega⟩ : Fin (m + 1)) i j hc.1 hc.2
      · have e : solid (C z) (t + 1) i j = solid B (t + 1) i j := by
          ext u v
          have hu := u.isLt
          have hv := v.isLt
          simp [C, solid, show ¬(i + u.val = m ∧ j + v.val = l) by omega]
        rw [e]
        by_cases h : i + (t + 1) ≤ m
        · exact above _ _ _ h (by omega)
        · exact hleft _ _ _ hi (by omega)

-- The square initial-minor criterion also tests a rectangular strip of consecutive entries.
private lemma strip_minor {A : ℕ → ℕ → ℝ} {m n : ℕ} (hm : m ≤ n) (hA : rectPos A m n)
    {k : ℕ} (I J : Fin k → ℕ) (hI : StrictMono I) (hJ : StrictMono J)
    (hi : ∀ u, I u < m) (hj : ∀ v, J v < n) : 0 < (of fun u v => A (I u) (J v)).det := by
  have extend (d : ℕ) : ∃ B, (∀ i < m, B i = A i) ∧ rectPos B (m + d) n := by
    induction d with
    | zero => exact ⟨A, fun _ _ => rfl, hA⟩
    | succ d ih =>
      obtain ⟨B, hB, hb⟩ := ih
      obtain ⟨C, hC, hc⟩ := extend_row hb
      exact ⟨C, fun i h => (hC i (by omega)).trans (hB i h), hc⟩
  obtain ⟨B, hB, hb⟩ := extend (n - m)
  rw [Nat.add_sub_of_le hm] at hb
  let M := of fun i j : Fin n => B i j
  have hM : Matrix.HasPositiveMinors M := (hasPositiveMinors_iff_initial_minors_pos M).2
    fun l i j hi hj _ => hb l i j hi hj
  let R (u : Fin k) : Fin n := ⟨I u, (hi u).trans_le hm⟩
  let S (v : Fin k) : Fin n := ⟨J v, hj v⟩
  have e : M.submatrix R S = of fun u v => A (I u) (J v) := by
    ext u v
    exact congrFun (hB _ (hi u)) _
  rw [← e]
  exact hM k R S (fun _ _ h => hI h) (fun _ _ h => hJ h)

-- Fekete's criterion truncated at order k. First fix consecutive rows, then any columns.
private lemma bounded_minor {A : ℕ → ℕ → ℝ} {k n : ℕ} (hk : k ≤ n)
    (h : ∀ l ≤ k, ∀ i j, i + l ≤ n → j + l ≤ n → 0 < (solid A l i j).det)
    (I J : Fin k → Fin n) (hI : StrictMono I) (hJ : StrictMono J) :
    0 < (of fun u v => A (I u) (J v)).det := by
  let B (u v : ℕ) := if hu : u < k then A v (J ⟨u, hu⟩) else 0
  have hB : rectPos B k n := by
    intro l i j hi hj
    let A' (x y : ℕ) := A (j + x) y
    have ha : rectPos A' l n := by
      intro s x y hx hy
      simpa only [solid, A', ← Nat.add_assoc] using h s (by omega) (j + x) y (by omega) hy
    let S (v : Fin l) : Fin k := ⟨i + v, by have := v.isLt; omega⟩
    have hs : StrictMono S := fun _ _ h => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h i)
    have hdet := strip_minor (by omega : l ≤ n) ha (fun v : Fin l => v.val)
      (fun v => (J (S v)).val) Fin.val_strictMono (Fin.val_strictMono.comp (hJ.comp hs))
      (fun v => v.isLt) (fun v => (J (S v)).isLt)
    have e : (solid B l i j)ᵀ = of fun u v : Fin l => A' u (J (S v)) := by
      ext u v
      simp [solid, B, A', S, show i + v.val < k by have := v.isLt; omega]
    rwa [← det_transpose, e]
  have hh := strip_minor hk hB (fun u : Fin k => u.val) (fun v => (I v).val)
    Fin.val_strictMono (Fin.val_strictMono.comp hI) (fun u => u.isLt) (fun v => (I v).isLt)
  have e : (of fun u v : Fin k => A (I u) (J v))ᵀ = of fun u v : Fin k => B u (I v) := by
    ext u v
    simp [B]
  rwa [← det_transpose, e]

private abbrev entry (p a b : ℤ) (r s i j : ℕ) : ℝ := generalizedHyperFibonacci p a b r (s + i - j)

private lemma solid_positive (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    (r : ℕ) (hr : 1 ≤ r) : ∃ N : ℕ, ∀ s ≥ N, ∀ k ≤ r + 1, ∀ i j,
      j + k ≤ r + 2 → 0 < (solid (entry p a b r s) k i j).det := by
  have H (k : Fin (r + 2)) : ∃ N : ℕ, ∀ s ≥ N, 0 < (of fun u v : Fin k.val =>
      generalizedHyperFibonacci p a b r (s + u - v)).det := by
    by_cases hk : k.val = 0
    · rw [hk]
      exact ⟨0, fun _ _ => by simp [det_fin_zero]⟩
    · exact generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le p a b hp ha hb r k hr
        (by omega) (by have := k.isLt; omega)
  choose K hK using H
  refine ⟨Finset.univ.sup K + (r + 2), fun s hs k hk i j hj => ?_⟩
  let l : Fin (r + 2) := ⟨k, by omega⟩
  have hbound : K l ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ l)
  have hh := hK l (s + i - j) (by omega)
  let M := of fun u v : Fin k => generalizedHyperFibonacci p a b r (s + i - j + u - v)
  have e : solid (entry p a b r s) k i j = of fun u v => (M u v : ℝ) := by
    ext u v
    simp only [solid, entry, M, of_apply]
    congr 2
    omega
  rw [e]
  change 0 < (M.map (fun z : ℤ => (z : ℝ))).det
  rw [← Int.cast_det]
  exact_mod_cast hh

-- Every pair is inverted. Group the signs by their larger index, then pair successive indices.
private lemma reversal_sign (d : ℕ) :
    (↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d))) : ℤ) = (-1) ^ (d / 2) := by
  trans ∏ j : Fin d, (-1 : ℤ) ^ j.val
  · rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Fin.card_Iio j, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    simpa using (Finset.mem_Iio.mp hi).le
  · induction d using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more d ih _ =>
      simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih,
        show (d + 2) / 2 = d / 2 + 1 by omega]
      rw [pow_succ (-1 : ℤ) d, pow_succ (-1 : ℤ) (d / 2)]
      rcases neg_one_pow_eq_or ℤ d with h | h <;> rw [h] <;> ring

private lemma full_det (p a b : ℤ) (r s : ℕ) (hs : r + 1 ≤ s) :
    (solid (entry p a b r s) (r + 2) 0 0).det =
      (((-1 : ℤ) ^ s * (a ^ 2 + p * a * b - b ^ 2) *
        (p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r) : ℤ) : ℝ) := by
  let n := s - (r + 1)
  let H := of fun i j : Fin (r + 2) => generalizedHyperFibonacci p a b r (n + i + j)
  let T := H.submatrix id Fin.revPerm
  have e : solid (entry p a b r s) (r + 2) 0 0 = of fun i j => (T i j : ℝ) := by
    ext i j
    change (generalizedHyperFibonacci p a b r (s + (0 + i.val) - (0 + j.val)) : ℝ) =
      generalizedHyperFibonacci p a b r (n + i.val + j.rev.val)
    rw [Fin.val_rev]
    dsimp only [n]
    congr 2
    have := j.isLt
    omega
  rw [e]
  change (T.map (fun z : ℤ => (z : ℝ))).det = _
  rw [← Int.cast_det]
  apply congrArg (fun x : ℤ => (x : ℝ))
  have h := det_permute' (Fin.revPerm : Equiv.Perm (Fin (r + 2))) H
  change T.det = (↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 2)))) : ℤ) * H.det at h
  rw [h, reversal_sign, generalizedHyperFibonacci_hankel_det]
  have sign : (-1 : ℤ) ^ ((r + 2) / 2) * (-1) ^ (n + 1 + (r + 3) / 2) = (-1) ^ s := by
    rw [← pow_add, show (r + 2) / 2 + (n + 1 + (r + 3) / 2) = s + 2 by
      dsimp [n]; omega, pow_add, neg_one_sq, mul_one]
  dsimp only [n] at *
  linear_combination (p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r * (a ^ 2 + p * a * b - b ^ 2)) * sign

private lemma parity_tp (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    (r : ℕ) (hr : 1 ≤ r) : ∃ N : ℕ, ∀ s ≥ N, 0 < (-1 : ℤ) ^ s * (a ^ 2 + p * a * b - b ^ 2) →
      Matrix.HasPositiveMinors (of fun i j : Fin (r + 2) => entry p a b r s i j) := by
  obtain ⟨N, hN⟩ := solid_positive p a b hp ha hb r hr
  refine ⟨N + r + 1, fun s hs hsign => ?_⟩
  apply (hasPositiveMinors_iff_initial_minors_pos _).2
  intro k i j hi hj _
  change 0 < (solid (entry p a b r s) k i j).det
  by_cases hk : k ≤ r + 1
  · exact hN s (by omega) k hk i j hj
  · obtain rfl : k = r + 2 := by omega
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [full_det _ _ _ _ _ (by omega)]
    have hp' : 0 < p := by omega
    exact_mod_cast mul_pos hsign (mul_pos (pow_pos hp' _) (pow_pos hb _))

/-- **Eventual total positivity of hyper-Fibonacci Toeplitz matrices.** Let $p, a, b$ be integers
with $p \ge 1$, $a \ge 0$ and $b > 0$, put $\Delta = a^2 + pab - b^2$, let $W^{(r)}_{p,n}$
denote the generalized hyper-Fibonacci numbers, and let $r \ge 1$ be a natural number. For a
natural number $s$ write $T_s$ for the real $(r+2) \times (r+2)$ Toeplitz matrix with entry
$W^{(r)}_{p,s+i-j}$ in row $i$ and column $j$ ($0 \le i, j \le r+1$). If $\Delta > 0$, there is a
natural number $N$ such that $T_{2n}$ has positive minors (is totally positive) for every
$n \ge N$; if $\Delta < 0$, there is a natural number $N$ such that $T_{2n+1}$ has positive
minors for every $n \ge N$.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Theorem 12 (`jis-2026-26.2.5-thm-12`).
(not read; unverified) -/
public theorem generalizedHyperFibonacci_toeplitz_hasPositiveMinors (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) (hr : 1 ≤ r) :
    (0 < a ^ 2 + p * a * b - b ^ 2 → ∃ N : ℕ, ∀ n ≥ N,
      Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (2 * n + i - j) : ℝ))) ∧
    (a ^ 2 + p * a * b - b ^ 2 < 0 → ∃ N : ℕ, ∀ n ≥ N,
      Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (2 * n + 1 + i - j) : ℝ))) := by
  obtain ⟨N, hN⟩ := parity_tp p a b hp ha hb r hr
  constructor
  · intro h
    refine ⟨N, fun n hn => hN _ (by omega) ?_⟩
    simpa only [pow_mul, neg_one_sq, one_pow, one_mul] using h
  · intro h
    refine ⟨N, fun n hn => hN _ (by omega) ?_⟩
    simpa only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, neg_pos]
      using h

/-- **Eventually positive bounded-order minors of hyper-Fibonacci Toeplitz matrices.** Let
$p, a, b$ be integers with $p \ge 1$, $a \ge 0$ and $b > 0$, let $W^{(r)}_{p,n}$ denote the
generalized hyper-Fibonacci numbers, and let $r \ge 1$ be a natural number. For a natural number
$n$ let $T_n$ be the real $(r+2) \times (r+2)$ Toeplitz matrix with entry $W^{(r)}_{p,n+i-j}$ in
row $i$ and column $j$ ($0 \le i, j \le r+1$). Then there is a natural number $N$ such that for
every $n \ge N$, every natural number $k \le r + 1$ and all strictly increasing maps
$\rho, \gamma : \{0, \dots, k-1\} \to \{0, \dots, r+1\}$, the $k \times k$ submatrix
$((T_n)_{\rho(u), \gamma(v)})_{0 \le u, v < k}$ has positive determinant; that is, every minor
of $T_n$ of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 13 (`jis-2026-26.2.5-cor-13`).
(not read; unverified) -/
public theorem generalizedHyperFibonacci_toeplitz_positiveMinors_le (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p a b r (n + i - j) : ℝ)).submatrix rows cols).det := by
  obtain ⟨N, hN⟩ := solid_positive p a b hp ha hb r hr
  refine ⟨N, fun n hn k hk rows cols hrows hcols => ?_⟩
  exact bounded_minor (A := entry p a b r n) (by omega)
    (fun l hl i j _ hj => hN n hn l (hl.trans hk) i j hj) rows cols hrows hcols

/-- **Total positivity of hyper $p$-Fibonacci Toeplitz matrices.** Let $p \ge 1$ be an integer
and $r \ge 1$ a natural number, and let $F_{p,n}^{(r)}$ be the hyper $p$-Fibonacci numbers, the
generalized hyper-Fibonacci numbers $W_{p,n}^{(r)}$ with initial values $a = 0$ and $b = 1$.
Consider real $(r + 2) \times (r + 2)$ matrices with rows and columns indexed by
$0, \dots, r + 1$. For all sufficiently large $n$, the Toeplitz matrix with entry
$F_{p,2n+1+i-j}^{(r)}$ in row $i$ and column $j$ is totally positive. Moreover, for all
sufficiently large $n$, the Toeplitz matrix with entry $F_{p,n+i-j}^{(r)}$ in row $i$ and
column $j$ is $\mathrm{TP}_{r+1}$: each of its minors of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 14 (`jis-2026-26.2.5-cor-14`).
(not read; unverified) -/
public theorem hyperPFibonacci_toeplitz_hasPositiveMinors (p : ℤ) (hp : 1 ≤ p) (r : ℕ)
    (hr : 1 ≤ r) :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
      (generalizedHyperFibonacci p 0 1 r (2 * n + 1 + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p 0 1 r (n + i - j) : ℝ)).submatrix rows cols).det) := by
  exact ⟨(generalizedHyperFibonacci_toeplitz_hasPositiveMinors p 0 1 hp le_rfl one_pos r hr).2
    (by simp), generalizedHyperFibonacci_toeplitz_positiveMinors_le p 0 1 hp le_rfl one_pos r hr⟩

/-- **Total positivity of hyper $p$-Lucas Toeplitz matrices.** Let $p \ge 1$ be an integer and
$r \ge 1$ a natural number, and let $L_{p,n}^{(r)}$ be the hyper $p$-Lucas numbers, the
generalized hyper-Fibonacci numbers $W_{p,n}^{(r)}$ with initial values $a = 2$ and $b = p$.
Consider real $(r + 2) \times (r + 2)$ matrices with rows and columns indexed by
$0, \dots, r + 1$. For all sufficiently large $n$, the Toeplitz matrix with entry
$L_{p,2n+i-j}^{(r)}$ in row $i$ and column $j$ is totally positive. Moreover, for all
sufficiently large $n$, the Toeplitz matrix with entry $L_{p,n+i-j}^{(r)}$ in row $i$ and
column $j$ is $\mathrm{TP}_{r+1}$: each of its minors of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 15 (`jis-2026-26.2.5-cor-15`).
(not read; unverified) -/
public theorem hyperPLucas_toeplitz_hasPositiveMinors (p : ℤ) (hp : 1 ≤ p) (r : ℕ)
    (hr : 1 ≤ r) :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
      (generalizedHyperFibonacci p 2 p r (2 * n + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p 2 p r (n + i - j) : ℝ)).submatrix rows cols).det) := by
  have hp' : 0 < p := by omega
  exact ⟨(generalizedHyperFibonacci_toeplitz_hasPositiveMinors p 2 p hp zero_le_two hp' r hr).1
    (by nlinarith [sq_nonneg p]),
    generalizedHyperFibonacci_toeplitz_positiveMinors_le p 2 p hp zero_le_two hp' r hr⟩

end MetaMathlibExt
