/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/367.lean` (statements on products of full parts) and
`FormalConjectures/ErdosProblems/935.lean` (statements on powerful parts of products).
Formal Conjectures, revision 052e41081fc7cd924311c33dbde51b56b2d6dd40.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.NumberTheory.AbcGap
public import MathlibExt.NumberTheory.KFull
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Powerful parts of consecutive integers

Erdős #367 multiplies the powerful parts of $k$ integers in $[n,n+k)$.
Erdős #935 takes the powerful part after multiplying the $\ell+1$ integers in $[n,n+\ell]$.
For the same block of positive integers, the first product divides the second.
The divisibility can be strict because exponents from different factors can add up
to the threshold.

Under abc, a finite difference of the logarithm produces two nearby integers whose
prime factors all occur in the block. Applying `MetaMathlibExt.abc_gap_bound` gives a
lower bound on the radical of the block and hence upper bounds for both problems.
The threshold for $n$ may depend on the length and the exponent slack.

Each conditional theorem assumes `MetaMathlibExt.AbcConjecture`, the signed form with a
constant whose statement is that of the target `MetaMathlibExt.abc_conjecture` in `WantedExt`.
Formal Conjectures assumes instead the form with finitely many exceptions (`ABC.abc`); the two
are equivalent by `MetaMathlibExt.abcConjecture_iff_finite`.

The statements are adapted from Formal Conjectures, which writes `Erdos367.B r` for
`Nat.kFullPart r` and a product over `Finset.Icc n (n + ℓ)` for `n.ascFactorial (ℓ + 1)`.
The Lean proofs of the conditional upper bounds and of the unconditional lower bounds are
written here. Formal Conjectures credits the Pell equation construction behind the lower
bounds to van Doorn. It cites de Weger and van de Woestijne (1999, Prop. 3.3) (not read;
unverified) for the case $r = 2$, $Q_2(N)\operatorname{rad}(N)^2 \le N^2$, and for the bound
on $r$-full parts of two consecutive integers. The general inequality
$B_r(N)^{r-1}\operatorname{rad}(N)^r \le N^r$ for every $r \ge 2$ is derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/367.lean` and `FormalConjectures/ErdosProblems/935.lean`
(revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc

open Filter Asymptotics UniqueFactorizationMonoid Finset

noncomputable section

private def logDifference : ℕ → ℝ → ℝ
  | 0, x => - Real.log x
  | k + 1, x => logDifference k x - logDifference k (x + 1)

private def risingProduct (k : ℕ) (x : ℝ) := ∏ i ∈ range k, (x + i)

private lemma risingProduct_pos (k : ℕ) {x : ℝ} (h : 0 < x) : 0 < risingProduct k x :=
  prod_pos fun _ _ => by positivity

private lemma hasDerivAt_logDifference (k : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (logDifference k) (-(k.factorial : ℝ) / risingProduct (k + 1) x) x := by
  induction k generalizing x with
  | zero =>
    simpa [logDifference, risingProduct, one_div, neg_div, Pi.neg_def] using
      (Real.hasDerivAt_log h.ne').neg
  | succ k ih =>
    have h1 := ih h
    have h2 := (ih (show 0 < x + 1 by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at h2
    refine (h1.sub h2).congr_deriv ?_
    have eq : risingProduct (k + 1) x = risingProduct k (x + 1) * x := by
      unfold risingProduct
      rw [prod_range_succ']
      simp [add_comm, add_left_comm]
    have eq' : risingProduct (k + 1) (x + 1) = risingProduct k (x + 1) * (x + 1 + k) := by
      unfold risingProduct; rw [prod_range_succ]
    have eq'' : risingProduct (k + 1 + 1) x = risingProduct (k + 1) x * (x + 1 + k) := by
      unfold risingProduct; rw [prod_range_succ]; push_cast; ring
    rw [eq'', eq', eq, Nat.factorial_succ]
    push_cast
    have := risingProduct_pos k (show 0 < x + 1 by positivity)
    field_simp
    ring

private lemma logDifference_bound (k : ℕ) {x : ℝ} (h : 0 < x) :
    0 < logDifference (k + 1) x ∧ logDifference (k + 1) x * x ^ (k + 1) ≤ k.factorial := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope (logDifference k)
    (fun y => -(k.factorial : ℝ) / risingProduct (k + 1) y) (show x < x + 1 by linarith)
    (fun z hz => (hasDerivAt_logDifference k (h.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_logDifference k (h.trans hz.1))
  have p := risingProduct_pos (k + 1) (h.trans hy.1)
  have s : logDifference (k + 1) x = (k.factorial : ℝ) / risingProduct (k + 1) y := by
    simp only [add_sub_cancel_left, div_one, neg_div] at e
    rw [logDifference]; linarith
  rw [s]
  refine ⟨by positivity, ?_⟩
  have l : x ^ (k + 1) ≤ risingProduct (k + 1) y := by
    unfold risingProduct
    rw [← card_range (k + 1), ← prod_const]
    simp only [card_range]
    exact Finset.prod_le_prod₀ (fun _ _ => h.le) fun i _ => hy.1.le.trans (by simp)
  exact (mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ (k.factorial : ℝ) / risingProduct (k + 1) y)).trans_eq
    (div_mul_cancel₀ _ p.ne')

end

private lemma logDifference_witness (k n : ℕ) (hn : 0 < n) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ a * c ∣ n.ascFactorial (k + 1) ^ (2 ^ k) ∧
      Real.log c - Real.log a = logDifference k n := by
  induction k generalizing n with
  | zero => exact ⟨n, 1, hn, one_pos, by simp [Nat.ascFactorial_succ], by simp [logDifference]⟩
  | succ k ih =>
    obtain ⟨a, c, pa, pc, dv, e⟩ := ih n hn
    obtain ⟨b, f, pb, pf, dw, g⟩ := ih (n + 1) (by omega)
    refine ⟨a * f, c * b, by positivity, by positivity, ?_, ?_⟩
    · have u : n.ascFactorial (k + 1) ∣ n.ascFactorial (k + 2) := by
        rw [Nat.ascFactorial_succ (k := k + 1)]
        exact dvd_mul_left _ _
      have v : (n + 1).ascFactorial (k + 1) ∣ n.ascFactorial (k + 2) := by
        rw [Nat.ascFactorial_succ (k := k + 1), ← Nat.succ_ascFactorial]
        exact dvd_mul_left _ _
      rw [show a * f * (c * b) = (a * c) * (b * f) by ring, pow_succ, pow_mul, sq]
      exact mul_dvd_mul (dv.trans (pow_dvd_pow_of_dvd u _)) (dw.trans (pow_dvd_pow_of_dvd v _))
    · push_cast at g ⊢
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), logDifference]
      linarith

private lemma ascFactorial_le_two_mul_pow {n k : ℕ} (hn : k ≤ n) (pn : 0 < n) :
    n.ascFactorial (k + 1) ≤ (2 * n) ^ (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pn.ne'
  exact (Nat.ascFactorial_le_pow_add m (k + 1)).trans (Nat.pow_le_pow_left (by omega) _)

/-- **Radical bound for a consecutive product under abc.** Assume abc. For every fixed
$k \ge 1$ and every real $\varepsilon > 0$ there is an $N(k,\varepsilon)$ such that for
all $n \ge N(k,\varepsilon)$ the product $P = n(n+1)\cdots(n+k)$ satisfies
$P < \operatorname{rad}(P) n^{1+\varepsilon}$ (derived here). -/
theorem ascFactorial_radical_bound (habc : MetaMathlibExt.AbcConjecture) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.ascFactorial (k + 1) : ℝ) <
        (radical (n.ascFactorial (k + 1)) : ℕ) * (n : ℝ) ^ (1 + ε) := by
  let D : ℕ := 2 * (k + 1) * 2 ^ k
  let δ := (ε / 2) / D
  have hD : (0 : ℝ) < D := by unfold D; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hK, h⟩ := MetaMathlibExt.abc_gap_bound habc hd
  have pk : 0 < K := by linarith
  have L := (tendsto_rpow_atTop (half_pos he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [L.eventually (eventually_gt_atTop ((2 : ℝ) ^ (k + 1) * K * k.factorial)),
    eventually_ge_atTop k, eventually_ge_atTop 2] with n large hn n2
  change (2 : ℝ) ^ (k + 1) * K * k.factorial < (n : ℝ) ^ (ε / 2) at large
  have pn : 0 < n := by omega
  have pn' : (0 : ℝ) < n := by positivity
  obtain ⟨a, c, pa, pc, dv, e⟩ := logDifference_witness k n pn
  have s : 0 < logDifference k n ∧ logDifference k n * (n : ℝ) ^ k ≤ k.factorial := by
    cases k with
    | zero => omega
    | succ j =>
      exact ⟨(logDifference_bound j pn').1, (logDifference_bound j pn').2.trans
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))⟩
  have ac : a < c := by
    by_contra! hc
    have := Real.log_le_log (by positivity : (0 : ℝ) < c) (Nat.cast_le.mpr hc : (c : ℝ) ≤ a)
    linarith [s.1]
  have hp := (pow_pos pn (k + 1)).trans_le (Nat.pow_succ_le_ascFactorial n (k + 1))
  have pr : 0 < radical (n.ascFactorial (k + 1)) := Nat.radical_pos _
  have rb : radical (a * c) ≤ radical (n.ascFactorial (k + 1)) :=
    Nat.le_of_dvd pr
      ((radical_dvd_radical dv (pow_ne_zero _ hp.ne')).trans radical_pow_dvd)
  have cb : (c : ℝ) ^ δ ≤ (n : ℝ) ^ (ε / 2) := by
    have u : c ≤ n ^ D := calc
      _ ≤ a * c := Nat.le_mul_of_pos_left _ pa
      _ ≤ n.ascFactorial (k + 1) ^ (2 ^ k) := Nat.le_of_dvd (pow_pos hp _) dv
      _ ≤ _ := by
        unfold D
        rw [pow_mul, pow_mul, sq]
        gcongr
        exact (ascFactorial_le_two_mul_pow hn pn).trans (Nat.pow_le_pow_left (by gcongr) _)
    have v := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ c)
      (Nat.cast_le.mpr u : (c : ℝ) ≤ ↑(n ^ D)) hd.le
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul pn'.le, show (D : ℝ) * δ = ε / 2 by
      unfold δ; field_simp] at v
    exact v
  have diffle : (↑(c - a : ℕ) : ℝ) * (n : ℝ) ^ k ≤ (c : ℝ) * k.factorial := by
    have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (a : ℝ) / c)
    rw [Real.log_div (by positivity) (by positivity)] at t
    have u : (↑(c - a : ℕ) : ℝ) ≤ c * logDifference k n := by
      rw [Nat.cast_sub ac.le]
      have v := (le_div_iff₀ (by positivity : (0 : ℝ) < c)).mp (show Real.log a - Real.log c + 1 ≤
        (a : ℝ) / c by linarith)
      rw [← e]; nlinarith
    exact (mul_le_mul_of_nonneg_right u (by positivity)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s.2 (by positivity))
  let R : ℝ := (radical (n.ascFactorial (k + 1)) : ℕ)
  have pR : 0 < R := by unfold R; positivity
  have main : (n : ℝ) ^ k ≤ K * R * k.factorial * (n : ℝ) ^ (ε / 2) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < c by positivity)
    calc
      _ ≤ K * (radical (a * c) : ℕ) * ↑(c - a : ℕ) * (c : ℝ) ^ δ * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (h a (c - a) c pa (by omega) (by omega)) (by positivity)
      _ = K * (radical (a * c) : ℕ) * (↑(c - a : ℕ) * (n : ℝ) ^ k) * (c : ℝ) ^ δ := by ring
      _ ≤ K * R * (c * (k.factorial : ℝ)) * (n : ℝ) ^ (ε / 2) := by unfold R; gcongr
      _ = _ := by ring
  calc
    _ ≤ ((2 : ℝ) * n) ^ (k + 1) := by exact_mod_cast ascFactorial_le_two_mul_pow hn pn
    _ = (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * n := by rw [mul_pow, pow_succ (n : ℝ), mul_assoc]
    _ ≤ (2 : ℝ) ^ (k + 1) * (K * R * k.factorial * (n : ℝ) ^ (ε / 2)) * n := by gcongr
    _ = (2 : ℝ) ^ (k + 1) * K * k.factorial * (R * (n : ℝ) ^ (ε / 2) * n) := by ring
    _ < (n : ℝ) ^ (ε / 2) * (R * (n : ℝ) ^ (ε / 2) * n) := by gcongr
    _ = _ := by
      rw [show 1 + ε = 1 + ε / 2 + ε / 2 by ring,
        Real.rpow_add pn', Real.rpow_add pn', Real.rpow_one]
      unfold R; ring

/-- **Products of full parts.** For any natural $r$ and any finite set of positive
integers, the product of their $r$-full parts divides the $r$-full part of their product.
Prime exponents add before applying the threshold on the right (derived here). -/
lemma prod_kFullPart_dvd (r : ℕ) {s : Finset ℕ} (h : ∀ i ∈ s, 0 < i) :
    (∏ i ∈ s, Nat.kFullPart r i) ∣ Nat.kFullPart r (∏ i ∈ s, i) := by
  apply (Nat.factorization_le_iff_dvd (prod_pos (fun i _ => Nat.kFullPart_pos r i)).ne'
    (Nat.kFullPart_pos _ _).ne').mp
  intro p
  rw [Nat.kFullPart_factorization,
      Nat.factorization_prod_apply (fun i _ => (Nat.kFullPart_pos r i).ne'),
      Nat.factorization_prod_apply (fun i hi => (h i hi).ne')]
  split
  · exact sum_le_sum fun i _ => by rw [Nat.kFullPart_factorization]; split <;> omega
  · refine le_of_eq (sum_eq_zero fun i hi => ?_)
    have := single_le_sum (f := fun i : ℕ => i.factorization p) (fun _ _ => Nat.zero_le _) hi
    rw [Nat.kFullPart_factorization, ite_eq_right (by omega)]

/-- **Full parts and the radical.** For $r \ge 2$ and $n > 0$, the $r$-full part $B_r(n)$
satisfies $B_r(n)^{r-1}\operatorname{rad}(n)^r \le n^r$. Formal Conjectures cites only the
case $r = 2$, $Q_2(n)\operatorname{rad}(n)^2 \le n^2$, to de Weger and van de Woestijne
(1999, Prop. 3.3) (not read; unverified). The inequality for general $r$ and its Lean proof
are derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/935.lean` (docstring of
`Erdos935.erdos_935.variants.parts_i_of_abc`, revision
`052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
lemma kFullPart_radical_bound {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    Nat.kFullPart r n ^ (r - 1) * radical n ^ r ≤ n ^ r := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  rw [Nat.kFullPart, Nat.radical_eq_prod_primeFactors, prod_filter,
    ← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have pp := Nat.pos_of_mem_primeFactors hp
  have pe := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
    hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  split
  · rw [← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right pp
    rw [Nat.mul_sub, mul_one]
    have := Nat.le_mul_of_pos_right (n.factorization p) (show 0 < r by omega)
    omega
  · rw [one_pow, one_mul]
    gcongr; exact Nat.le_self_pow (by omega) _

/-- **Full parts of consecutive products under abc.** Assume abc. Fix integers $k \ge 1$,
$r \ge 2$ and a real $t > r/(r-1)$. For all $n$ beyond a threshold depending on $k,r,t$,
the $r$-full part of $n(n+1)\cdots(n+k)$ is less than $n^t$ (derived here). -/
theorem kFullPart_ascFactorial_bound (habc : MetaMathlibExt.AbcConjecture)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) {t : ℝ} (ht : (r : ℝ) < t * ((r : ℝ) - 1)) :
    ∀ᶠ n : ℕ in atTop, (Nat.kFullPart r (n.ascFactorial (k + 1)) : ℝ) < (n : ℝ) ^ t := by
  have pr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let ε := (t * ((r : ℝ) - 1) - r) / r
  have he : 0 < ε := div_pos (sub_pos.mpr ht) pr
  filter_upwards [ascFactorial_radical_bound habc hk he, eventually_gt_atTop 0] with n h hn
  have hp := (pow_pos hn (k + 1)).trans_le (Nat.pow_succ_le_ascFactorial n (k + 1))
  have rp := Nat.radical_pos (n.ascFactorial (k + 1))
  by_contra! bad
  apply (pow_lt_pow_left₀ h (by positivity) (show r ≠ 0 by omega)).not_ge
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (1 + ε) * (r : ℝ) = t * ↑(r - 1 : ℕ) by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; unfold ε; field_simp; ring,
    Real.rpow_mul_natCast (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) bad _) (by positivity)).trans ?_
  exact_mod_cast kFullPart_radical_bound hr hp

private lemma tendsto_div_rpow_of_eventually_le {u v : ℝ} (huv : u < v) {f : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ u) :
    Tendsto (fun n => (f n : ℝ) / (n : ℝ) ^ v) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn pn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : (0 : ℝ) < n)]
  gcongr

private lemma prod_kFullPart_interval_le {n k r : ℕ} (hn : 0 < n) :
    (∏ m ∈ Ico n (n + k), Nat.kFullPart r m) ≤ Nat.kFullPart r (n.ascFactorial k) := by
  have eq : ∏ i ∈ Ico n (n + k), i = n.ascFactorial k := by
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, Nat.ascFactorial_eq_prod_range]
  rw [← eq]
  exact Nat.le_of_dvd (Nat.kFullPart_pos _ _)
    (prod_kFullPart_dvd r fun _ hi => hn.trans_le (mem_Ico.mp hi).1)

/-- **Erdős #367, two factors under abc.** Assume abc. For each fixed integer $r \ge 2$
and each real $\varepsilon > 1/(r-1)$, the product of the $r$-full parts of $n$ and $n+1$,
divided by $n^{1+\varepsilon}$, tends to zero as $n$ tends to infinity. Formal Conjectures
attributes the argument in substance to de Weger and van de Woestijne (1999, Prop. 3.3)
(not read; unverified); the implication from abc is derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/367.lean` (`Erdos367.erdos_367.variants.higher_full_parts_abc_two`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_367.variants.higher_full_parts_abc_two (habc : MetaMathlibExt.AbcConjecture) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 1 / ((r : ℝ) - 1) < ε →
      Tendsto (fun n ↦ ((∏ m ∈ .Ico n (n + 2), Nat.kFullPart r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε))
        atTop (nhds 0) := by
  intro r hr ε he
  obtain ⟨a, ha, hb⟩ := exists_between he
  have pr : 0 < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have ht : (r : ℝ) < (1 + a) * ((r : ℝ) - 1) := by linarith [(div_lt_iff₀ pr).mp ha]
  apply tendsto_div_rpow_of_eventually_le (show 1 + a < 1 + ε by linarith)
  filter_upwards [kFullPart_ascFactorial_bound habc (le_refl 1) hr ht,
    eventually_gt_atTop 0] with n h hn
  exact (Nat.cast_le.mpr (prod_kFullPart_interval_le (k := 2) hn)).trans h.le

/-- **Erdős #935 (i) under abc.** Assume abc. For every real $\varepsilon > 0$ and
every fixed integer $\ell \ge 1$ there is a threshold $N(\ell,\varepsilon)$ such that for
all $n \ge N(\ell,\varepsilon)$ the powerful part of the product of the $\ell+1$ integers
from $n$ through $n+\ell$ is less than $n^{2+\varepsilon}$. The implication from abc is
derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/935.lean` (`Erdos935.erdos_935.variants.parts_i_of_abc`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_935.variants.parts_i_of_abc (habc : MetaMathlibExt.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      (Nat.powerfulPart (n.ascFactorial (ℓ + 1)) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  fun _ he _ hl => kFullPart_ascFactorial_bound habc hl le_rfl (by push_cast; linarith)

/-- **Erdős #367 (i) under abc.** Assuming abc, for each fixed $k \ge 1$ there is a
real sequence $e_k(n) \to 0$ such that the product of the powerful parts of the $k$
integers in $[n,n+k)$ is at most $n^{2+e_k(n)}$ for all sufficiently large $n$.
Both the sequence and the threshold may depend on $k$. Formal Conjectures states this
bound as an open question without assuming abc; the implication from abc is derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/367.lean` (`Erdos367.erdos_367.parts.i`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_367.variants.parts_i_of_abc (habc : MetaMathlibExt.AbcConjecture) : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), Nat.powerfulPart m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k hk
  -- Enlarge the interval by one term to apply #935 even when k = 1.
  let f (n : ℕ) := Nat.powerfulPart (n.ascFactorial (k + 1))
  let e (n : ℕ) := max 0 (Real.logb n (f n) - 2)
  have aux (n : ℕ) (hn : 1 < n) : (1 : ℝ) < n := by exact_mod_cast hn
  have pf (n : ℕ) : (0 : ℝ) < f n := by exact_mod_cast Nat.powerfulPart_pos _
  refine ⟨e, (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [erdos_935.variants.parts_i_of_abc habc _ (half_pos he) k hk,
      eventually_gt_atTop 1] with n h hn
    have pn := aux n hn
    have le := Real.logb_le_logb_of_le pn (pf n) h.le
    rw [Real.logb_rpow (by linarith) pn.ne'] at le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ e n from le_max_left _ _)]
    exact max_lt he (by linarith)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have pn := aux n hn
    have sub : Ico n (n + k) ⊆ Ico n (n + (k + 1)) := Ico_subset_Ico le_rfl (by omega)
    calc
      _ ≤ (f n : ℝ) := Nat.cast_le.mpr ((prod_le_prod_of_subset_of_one_le sub
        fun m _ _ => Nat.powerfulPart_pos m).trans (prod_kFullPart_interval_le (by omega)))
      _ = (n : ℝ) ^ Real.logb n (f n) := (Real.rpow_logb (by linarith) pn.ne' (pf n)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le pn.le (by unfold e; grind)

/-- **Erdős #935 (iii) under abc.** Assuming abc, for each fixed integer $\ell \ge 2$ the
powerful part of $n(n+1)\cdots(n+\ell)$ divided by $n^{\ell+1}$ tends to zero as $n$ tends
to infinity. It follows from `erdos_935.variants.parts_i_of_abc`, as Formal Conjectures
notes; the Lean proof is derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/935.lean` (`Erdos935.erdos_935.variants.parts_iii_of_abc`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_935.variants.parts_iii_of_abc (habc : MetaMathlibExt.AbcConjecture) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ (Nat.powerfulPart (n.ascFactorial (ℓ + 1)) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  intro ℓ hl
  simp_rw [← Real.rpow_natCast]
  have hℓ : (2 : ℝ) ≤ ℓ := by exact_mod_cast hl
  apply tendsto_div_rpow_of_eventually_le (u := 2 + 1 / 2) (by push_cast; linarith)
  exact (erdos_935.variants.parts_i_of_abc habc (1 / 2) (by norm_num) ℓ
    (by omega)).mono fun _ h => h.le

/- The Pell unit 19601 + 6930√8 has second coordinate 5 modulo 25.
Taking fifth powers advances the precision one digit at a time. -/
private lemma pell_unit_step (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v : ℕ, u ^ 2 = 8 * v ^ 2 + 1 ∧ u ≡ 1 [MOD 5] ∧ v ≡ 5 ^ k [MOD 5 ^ k * 5] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨19601, 6930, by norm_num, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨u, v, e, hu, hv⟩ := ih
    have q : 5 ^ k ∣ v := (hv.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have f : 5 ∣ v := (dvd_pow_self 5 (by omega : k ≠ 0)).trans q
    refine ⟨u * (1 + 96 * v ^ 2 + 1024 * v ^ 4), v * (5 + 160 * v ^ 2 + 1024 * v ^ 4), ?_, ?_, ?_⟩
    · rw [mul_pow, e]; ring
    · have zv := Nat.modEq_zero_iff_dvd.mpr f
      simpa using hu.mul (((Nat.ModEq.refl 1).add ((zv.pow 2).mul_left 96)).add
        ((zv.pow 4).mul_left 1024))
    · have dv : 5 ^ (k + 1) * 5 ∣ v ^ 3 := by
        rw [pow_succ, pow_succ, sq]
        exact mul_dvd_mul (mul_dvd_mul q f) f
      rw [show v * (5 + 160 * v ^ 2 + 1024 * v ^ 4) = v * 5 + v ^ 3 * (160 + 1024 * v ^ 2) by ring,
        pow_succ]
      exact ((hv.mul_right' 5).add (Nat.modEq_zero_iff_dvd.mpr (dv.trans (dvd_mul_right _ _))))

private lemma pell_lift (k : ℕ) (hk : 1 ≤ k) :
    ∃ x y : ℕ, x ^ 2 = 8 * y ^ 2 + 1 ∧ x ≡ 3 [MOD 5] ∧ y ≡ 1 [MOD 5] ∧ 5 ^ k ∣ x ^ 2 + 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨3, 1, by norm_num, by decide, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨x, y, e, hx, hy, z, hz⟩ := ih
    obtain ⟨u, v, p, hu, hv⟩ := pell_unit_step k hk
    let q := 5 ^ k
    have fq : 5 ∣ q := dvd_pow_self 5 (by omega : k ≠ 0)
    have qv : q ∣ v := (hv.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have fv := Nat.modEq_zero_iff_dvd.mpr (fq.trans qv)
    have su : u ≡ 1 [MOD q * 5] := by
      have cp : Nat.Coprime 5 (u + 1) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
        (fun dv => (by decide : ¬ 5 ∣ 1 + 1) (((hu.add_right 1).dvd_iff dvd_rfl).mp dv))
      have cp' : Nat.Coprime (q * 5) (u + 1) := by
        rw [show q * 5 = 5 ^ (k + 1) by rfl]
        exact cp.pow_left _
      apply Nat.ModEq.cancel_right_of_coprime cp'.gcd_eq_one
      have dv : q * 5 ∣ 8 * v ^ 2 := dvd_mul_of_dvd_right (by
        rw [sq]; exact mul_dvd_mul qv (fq.trans qv)) _
      rw [mul_add, ← sq, p, mul_one, one_mul, add_assoc, add_comm 1 u]
      simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right (u + 1)
    have iter (i : ℕ) : ∃ a b : ℕ, a ^ 2 = 8 * b ^ 2 + 1 ∧ a ≡ 3 [MOD 5] ∧ b ≡ 1 [MOD 5] ∧
        a ^ 2 + 1 ≡ x ^ 2 + 1 + q * (48 * i) [MOD q * 5] := by
      induction i with
      | zero => exact ⟨x, y, e, hx, hy, by simp; rfl⟩
      | succ i ih =>
        obtain ⟨a, b, g, ha, hb, c⟩ := ih
        refine ⟨u * a + 8 * v * b, v * a + u * b, ?_, ?_, ?_, ?_⟩
        · calc
            _ = 8 * (v * a + u * b) ^ 2 + (u ^ 2 * a ^ 2 + 64 * v ^ 2 * b ^ 2) -
                  (8 * v ^ 2 * a ^ 2 + 8 * u ^ 2 * b ^ 2) := by
              rw [Nat.sub_eq_of_eq_add' (by ring :
                8 * (v * a + u * b) ^ 2 + (u ^ 2 * a ^ 2 + 64 * v ^ 2 * b ^ 2) =
                (8 * v ^ 2 * a ^ 2 + 8 * u ^ 2 * b ^ 2) + (u * a + 8 * v * b) ^ 2)]
            _ = _ := by rw [p, g]; ring_nf; omega
        · simpa using (hu.mul ha).add ((fv.mul_left 8).mul hb)
        · simpa using (fv.mul ha).add (hu.mul hb)
        · have av : v * b ≡ q [MOD q * 5] := (hv.mul_right b).trans (by simpa using hb.mul_left' q)
          have aa : u * a + 8 * v * b ≡ a + 8 * q [MOD q * 5] := by
            rw [mul_assoc 8]; simpa using (su.mul_right a).add (av.mul_left 8)
          have zz := Nat.modEq_zero_iff_dvd.mpr fq
          have t : 16 * a + 64 * q ≡ 48 [MOD 5] := by
            simpa using (ha.mul_left 16).add (zz.mul_left 64)
          apply ((aa.pow 2).add_right 1).trans
          rw [show (a + 8 * q) ^ 2 + 1 = a ^ 2 + 1 + q * (16 * a + 64 * q) by ring,
              show x ^ 2 + 1 + q * (48 * (i + 1)) = x ^ 2 + 1 + q * (48 * i) + q * 48 by ring]
          exact c.add (t.mul_left' q)
    obtain ⟨a, b, g, ha, hb, c⟩ := iter (3 * z)
    refine ⟨a, b, g, ha, hb, ?_⟩
    rw [pow_succ]
    apply (c.dvd_iff dvd_rfl).mpr
    rw [hz]
    exact ⟨29 * z, by unfold q; ring⟩

private lemma square_le_powerfulPart {a n : ℕ} (hn : 0 < n) (h : a ^ 2 ∣ n) :
    a ^ 2 ≤ Nat.powerfulPart n := by
  have ha := Nat.pos_of_dvd_of_pos h hn
  apply Nat.le_of_dvd (Nat.powerfulPart_pos _)
  apply (Nat.factorization_le_iff_dvd ha.ne' (Nat.powerfulPart_pos _).ne').mp
  intro p
  have l := (Nat.factorization_le_iff_dvd ha.ne' hn.ne').mpr h p
  rw [Nat.powerfulPart_factorization]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at l ⊢
  split <;> omega

private lemma frequently_large_powerfulParts (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, C * (n : ℝ) ^ 2 < ((∏ i ∈ Icc n (n + 2), Nat.powerfulPart i : ℕ) : ℝ) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  let j := m + N + 2
  obtain ⟨x, y, e, _, _, hv⟩ := pell_lift (2 * j) (by unfold j; omega)
  let n := 8 * y ^ 2
  have h : (5 ^ j) ^ 2 ∣ n + 2 := by rw [mul_comm, pow_mul, e] at hv; exact hv
  have l : j < (5 ^ j) ^ 2 := (Nat.lt_two_pow_self).trans_le (by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 5) j).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have le := l.trans_le (Nat.le_of_dvd (by omega) h)
  have pn : 0 < n := by unfold j at le; omega
  refine ⟨n, by unfold j at le; omega, ?_⟩
  have left : n ≤ 2 * Nat.powerfulPart n := by
    have b := square_le_powerfulPart (a := 2 * y) pn ⟨2, by unfold n; ring⟩
    unfold n at *; nlinarith
  have mid : n ≤ Nat.powerfulPart (n + 1) := by
    have h1 : n + 1 = x ^ 2 := e.symm
    exact (Nat.le_succ n).trans <| h1.le.trans (square_le_powerfulPart (by omega) h1.symm.dvd)
  have right : m < Nat.powerfulPart (n + 2) := (show m ≤ j by unfold j; omega).trans_lt
    (l.trans_le (square_le_powerfulPart (by omega) h))
  have small : 2 * C < Nat.powerfulPart (n + 2) := hm.trans (by exact_mod_cast right)
  rw [show Icc n (n + 2) = {n, n + 1, n + 2} by ext i; simp; omega, prod_insert (by simp),
    prod_pair (by omega)]
  push_cast
  have nl : (n : ℝ) ≤ 2 * (Nat.powerfulPart n : ℝ) := by exact_mod_cast left
  have nm : (n : ℝ) ≤ (Nat.powerfulPart (n + 1) : ℝ) := by exact_mod_cast mid
  calc
    _ < ((Nat.powerfulPart (n + 2) : ℝ) / 2) * n ^ 2 := by gcongr; linarith
    _ = (n : ℝ) / 2 * (n * (Nat.powerfulPart (n + 2) : ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith

/-- **Erdős #935 (ii).** For every fixed integer $\ell \ge 2$ and every real $C$,
the powerful part of $n(n+1)\cdots(n+\ell)$ exceeds $Cn^2$ for arbitrarily large $n$.
This lower bound is unconditional. The proof uses solutions of the Pell equation
$x^2 - 8y^2 = 1$; Formal Conjectures credits this construction to van Doorn
(`Erdos935.erdos_935.variants.ell_two`). The Lean proof is derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/935.lean` (`Erdos935.erdos_935.parts.ii`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_935.parts.ii :
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < (Nat.powerfulPart (n.ascFactorial (ℓ + 1)) : ℝ) := by
  intro ℓ hl C
  apply ((frequently_large_powerfulParts C).and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨h, hn⟩
  apply h.trans_le
  apply Nat.cast_le.mpr
  have sub : Icc n (n + 2) ⊆ Icc n (n + ℓ) := Icc_subset_Icc le_rfl (by omega)
  refine (prod_le_prod_of_subset_of_one_le sub fun i _ _ => Nat.powerfulPart_pos i).trans ?_
  rw [← Ico_add_one_right_eq_Icc, Nat.add_assoc]
  exact prod_kFullPart_interval_le hn

/-- **Erdős #935, three factors.** For every real $C$ the powerful part of
$n(n+1)(n+2)$ exceeds $Cn^2$ for arbitrarily large $n$, unconditionally. Formal Conjectures
credits the Pell equation construction for this case to van Doorn; the Lean proof is
`erdos_935.parts.ii` at $\ell = 2$.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/935.lean` (`Erdos935.erdos_935.variants.ell_two`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_935.variants.ell_two :
    ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < (Nat.powerfulPart (n.ascFactorial 3) : ℝ) :=
  erdos_935.parts.ii 2 le_rfl

/-- **Erdős #367 (ii).** The assertion that for each fixed $k \ge 1$ the product of the
powerful parts of the $k$ integers in $[n,n+k)$ is $O_k(n^2)$ is false. Formal Conjectures
credits this negative answer for every $k \ge 3$ to van Doorn. The proof here uses $k=3$ and
the Pell equation construction of `erdos_935.parts.ii`, and is unconditional.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/367.lean` (`Erdos367.erdos_367.parts.ii`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_367.parts.ii : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), Nat.powerfulPart m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro H
  obtain ⟨C, _, hc⟩ := (H 3 (by decide)).exists_pos
  obtain ⟨n, h, le⟩ := ((frequently_large_powerfulParts C).and_eventually hc.bound).exists
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (n : ℝ)),
    Nat.abs_cast, show n + 3 = (n + 2) + 1 by omega, Ico_add_one_right_eq_Icc] at le
  exact h.not_ge le

end MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc
