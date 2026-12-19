/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# A reciprocal-rank runtime with unavoidable polynomial-clock timeouts

On a shell of $M=2^n$ words, use the integer quotient of $M$ by the word's one-based rank.
Quotients up to $\lfloor\sqrt M\rfloor$ incur time $n$ times the quotient; the higher ones
are reassigned to the ordinary $n$-step case. The resulting runtime has a finite normalized
square-root moment, but no polynomial cutoff has a negligible timeout set.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint author draft, second separating runtime profile on p. 277, with Example 15.3, pp. 270–271,
and Definitions 15.4 and 15.10, pp. 273 and 276,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies approximate inverse-square masses, not a particular rounding algorithm.

On rounding, with $M=2^n$ and $k\le\lfloor\sqrt M\rfloor$: flooring $M/k^2$ never erases a
tier, since $M/k^2\ge1$. Flooring the unrounded window difference $M/(k(k+1))$ can: for $M=16$
and $k=4$ it gives $0$, whereas the actual count $\lfloor M/k\rfloor-\lfloor M/(k+1)\rfloor$ of
words in the tier is $1$. The clock here uses the difference of floors, so every tier up to
$\lfloor\sqrt M\rfloor$ is nonempty.
-/

public section

namespace ComplexityTheory.ReciprocalClock

open Finset Filter
open scoped Topology

private def level (n : ℕ) (x : Fin (2 ^ n)) :=
  let j := 2 ^ n / (x.val + 1)
  if j ≤ Nat.sqrt (2 ^ n) then j else 1

/-- **A reciprocal-rank clock on binary words.**
Number the $n$-bit words from rank $1$ to $2^n$, retaining leading zeros. The clock charges
$n k$ where $k$ is the integer quotient of $2^n$ by rank unless $k>\sqrt{2^n}$, in which
case it charges $n$. The length-zero shell has zero mass in the distribution below.

Source: Arora and Barak, 8 January 2007 draft, second example after Definition 15.10, p. 277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The integer quotient realizes the source's
inverse-square frequency profile up to its specified ceiling without fractional word counts. -/
def time (n : ℕ) (x : Fin (2 ^ n)) : ℕ := n * level n x

private def initial (M t : ℕ) := univ.filter (fun x : Fin M ↦ x.val < t)

private theorem initial_card {M t : ℕ} (h : t ≤ M) : (initial M t).card = t := by
  rcases h.eq_or_lt with h | h
  · simp [initial, h]
  · let b : Fin M := ⟨t, h⟩
    have he : initial M t = Iio b := by ext x; simp [initial, b, Fin.lt_def]
    rw [he, Fin.card_Iio]

private theorem quotient {M t : ℕ} (ht : 0 < t) (x : Fin M) :
    t ≤ M / (x.val + 1) ↔ x.val < M / t := by
  rw [Nat.le_div_iff_mul_le (by omega), ← Nat.succ_le_iff, Nat.le_div_iff_mul_le ht, Nat.mul_comm]

private theorem window {n k h : ℕ} (hk : 2 ≤ k) (hkh : k ≤ h) (hh : h ≤ Nat.sqrt (2 ^ n)) :
    (univ.filter (fun x : Fin (2 ^ n) ↦ k ≤ level n x ∧ level n x ≤ h)).card =
      2 ^ n / k - 2 ^ n / (h + 1) := by
  let M := 2 ^ n
  have he : univ.filter (fun x : Fin M ↦ k ≤ level n x ∧ level n x ≤ h) =
      initial M (M / k) \ initial M (M / (h + 1)) := by
    apply Finset.ext; intro x; rw [Finset.mem_sdiff]
    simp only [initial, mem_filter, mem_univ, true_and]
    rw [← quotient (by omega : 0 < k), ← quotient (by omega : 0 < h + 1)]
    dsimp [level, M]; split <;> omega
  have sub : initial M (M / (h + 1)) ⊆ initial M (M / k) := by
    intro x hx; simp only [initial, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans_le (Nat.div_le_div_left (by omega) (by omega))
  rw [he, card_sdiff_of_subset sub, initial_card (Nat.div_le_self ..),
    initial_card (Nat.div_le_self ..)]

/-- **Exact multiplicity of every nonordinary runtime tier.**
At positive length $n$, put $M=2^n$. For $2\le k\le\lfloor\sqrt M\rfloor$, precisely
$\lfloor M/k\rfloor-\lfloor M/(k+1)\rfloor$ words cost $nk$. Thus the fraction differs from
$1/(k(k+1))$ by less than one word's mass, $1/M$. The cap sends only larger quotients to tier one.

Source: Arora and Barak, 8 January 2007 draft, second separation example on p. 277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies approximately
$1/k^2$ of the words at time proportional to $kn$; the floors give an exact finite realization. -/
theorem tier_count {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hmax : k ≤ Nat.sqrt (2 ^ n)) :
    (univ.filter (fun x : Fin (2 ^ n) ↦ time n x = n * k)).card =
      2 ^ n / k - 2 ^ n / (k + 1) := by
  convert window hk le_rfl hmax using 2
  ext x; simp only [mem_filter, mem_univ, true_and, time, Nat.mul_right_inj hn.ne']
  omega

/-- **Inverse-square frequency holds uniformly through the last tier.**
For a positive length $n$ and $2\le k\le\lfloor\sqrt{2^n}\rfloor$, the fraction of $n$-bit
words with time exactly $nk$ is between $1/(4k^2)$ and $2/k^2$, the endpoint
$k=\lfloor\sqrt{2^n}\rfloor$ included.

Source: Arora and Barak, 8 January 2007 draft, second separation example, p. 277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies explicit constants for
the draft's approximate inverse-square masses, for the integer clock defined here. -/
theorem inverse_square_tiers {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hmax : k ≤ Nat.sqrt (2 ^ n)) :
    let w := (univ.filter (fun x : Fin (2 ^ n) ↦ time n x = n * k)).card
    2 ^ n ≤ 4 * k ^ 2 * w ∧ k ^ 2 * w ≤ 2 * 2 ^ n := by
  intro w
  let M := 2 ^ n
  let a := M / k
  let b := M / (k + 1)
  have hab : b ≤ a := Nat.div_le_div_left (by omega) (by omega)
  have hw : w + b = a := by dsimp [w]; rw [tier_count hn hk hmax]; exact Nat.sub_add_cancel hab
  have h1 : k * a ≤ M := Nat.mul_div_le ..
  have h2 : M < k * (a + 1) := Nat.lt_mul_div_succ M (by omega)
  have h3 : (k + 1) * b ≤ M := Nat.mul_div_le ..
  have h4 : M < (k + 1) * (b + 1) := Nat.lt_mul_div_succ M (by omega)
  have hs : k * k ≤ M := Nat.le_sqrt.mp hmax
  have hka : k ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr hs
  have hwpos : 1 ≤ w := by
    by_contra! hh; have : w = 0 := by omega
    have hba : b = a := by omega
    rw [hba] at h3; nlinarith
  rw [← hw] at h1 h2
  change M ≤ 4 * k ^ 2 * w ∧ k ^ 2 * w ≤ 2 * M
  have e1 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < k + 1)
  have e2 := Nat.mul_le_mul_right k h3
  have e3 := Nat.mul_le_mul_right (k + 1) h1
  have e4 := Nat.mul_lt_mul_of_pos_right h4 (by omega : 0 < k)
  constructor
  · nlinarith [Nat.mul_le_mul_left (k ^ 2 + k) hwpos,
      Nat.mul_le_mul_left (2 * w) (show k ≤ k ^ 2 by nlinarith)]
  · nlinarith [Nat.mul_le_mul_left k (show 1 ≤ w by omega)]

/-- **At least half of the shell has ordinary linear cost.**
At every length $n$, at least half of the $2^n$ words of length $n$ have time exactly $n$.

Source: Arora and Barak, 8 January 2007 draft, p. 277, second runtime example,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This handles the $k=1$ tier of the
source's inverse-square profile under the integer rounding chosen here. -/
theorem ordinary_count (n : ℕ) :
    2 ^ n ≤ 2 * (univ.filter (fun x : Fin (2 ^ n) ↦ time n x = n)).card := by
  -- Every word of rank greater than `2^n / 2` has quotient one and costs `n`; reassigning
  -- excessively large quotients to this tier can only increase its mass.
  let M := 2 ^ n
  have hs : univ \ initial M (M / 2) ⊆
      univ.filter (fun x : Fin M ↦ time n x = n) := by
    intro x hx
    have hu : ¬ x.val < M / 2 := by simpa [initial] using (mem_sdiff.mp hx).2
    have qlt := (quotient (by decide : 0 < 2) x).not.mpr hu
    have qpos : 1 ≤ M / (x.val + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [one_mul]; exact x.isLt)
    have eq : M / (x.val + 1) = 1 := by omega
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    simp [time, level, ← show M = 2 ^ n from rfl, eq]
  have h := card_le_card hs
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    initial_card (Nat.div_le_self ..)] at h
  dsimp only [M] at h; omega

private theorem avg_time (n : ℕ) :
    (∑ x : Fin (2 ^ n), (time n x : ℝ)) ≤ (2 : ℝ) ^ n * n * (1 + n) := by
  let M := 2 ^ n
  have hsum : (∑ x : Fin M, (time n x : ℝ)) ≤
      ∑ x : Fin M, ((n : ℝ) * M) * ((x.val + 1 : ℕ) : ℝ)⁻¹ := by
    apply sum_le_sum; intro x _
    have hq : level n x ≤ M / (x.val + 1) := by
      dsimp only [level]; split
      · exact le_rfl
      · apply (Nat.le_div_iff_mul_le (by omega)).mpr
        rw [one_mul]; exact Nat.succ_le_of_lt x.isLt
    calc
      _ ≤ (n : ℝ) * (M / (x.val + 1) : ℕ) := by exact_mod_cast Nat.mul_le_mul_left n hq
      _ ≤ (n : ℝ) * ((M : ℝ) / (x.val + 1 : ℕ)) := by gcongr; exact Nat.cast_div_le
      _ = _ := by ring
  have hhar : (∑ i : Fin M, ((i.val + 1 : ℕ) : ℝ)⁻¹) = (harmonic M : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (((i + 1 : ℕ) : ℝ))⁻¹)]
    simp [harmonic]
  have hl : Real.log (M : ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    simp only [M, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← mul_sum, hhar] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ ((n : ℝ) * M) * (1 + n) := by gcongr; linarith [harmonic_le_one_add_log M]
    _ = _ := by simp [M, mul_comm]

/-- **The length-normalized square-root runtime has finite expectation.**
Give each positive length $n$ mass $1/(n(n+1))$, uniformly divided among its $2^n$ words. Under
this law the expectation of $\sqrt{t(x)}/n$ is finite: the series over $n$ of
$\frac{1}{n(n+1)}\cdot\frac{1}{n}\cdot2^{-n}\sum_{|x|=n}\sqrt{t(x)}$ is summable (its
$n=0$ term is zero, since division by zero gives zero).

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, pp. 270–271, Definition 15.4,
p. 273, and second example on p. 277, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This verifies the average-time criterion with root index two for the explicit profile. -/
theorem finite_moment : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n + 1))) *
    ((∑ x : Fin (2 ^ n), Real.sqrt (time n x)) / (2 : ℝ) ^ n) / n) := by
  -- The mean cost per shell is at most `n (1 + n)` by the harmonic sum (`avg_time`);
  -- Cauchy–Schwarz then bounds the mean square root by `2 n`.
  apply Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let s := ∑ x : Fin (2 ^ n), Real.sqrt (time n x)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (2 ^ n))))
    (f := fun x ↦ Real.sqrt (time n x))
  simp only [card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : s ≤ (2 : ℝ) ^ n * (2 * n) := by
    have hb := (mul_le_mul_of_nonneg_left (avg_time n) (by positivity : 0 ≤ (2 : ℝ) ^ n))
    have hn2 : (n : ℝ) * (1 + n) ≤ (2 * n) ^ 2 := by nlinarith
    have hs : s ^ 2 ≤ ((2 : ℝ) ^ n * (2 * n)) ^ 2 := by
      calc
        _ ≤ _ := h
        _ ≤ _ := hb
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn2 (sq_nonneg ((2 : ℝ) ^ n))]
    exact le_of_sq_le_sq hs (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change 1 / ((n : ℝ) * (n + 1)) * (s / 2 ^ n) / n ≤ 2 * (1 / (n : ℝ) ^ 2)
  have hs : s / (2 : ℝ) ^ n ≤ 2 * n := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ ≤ 1 / ((n : ℝ) * (n + 1)) * (2 * n) / n := by gcongr
    _ ≤ _ := by field_simp; nlinarith

private theorem long_shell (d : ℕ) : ∀ᶠ n : ℕ in atTop, 16 * (n ^ d) ^ 2 ≤ 2 ^ n := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt (d * 2) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [he.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)] with n hn
  have h := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n) (by norm_num : (0 : ℝ) < 16)).mp hn
  rw [pow_mul] at h; exact_mod_cast (show 16 * ((n : ℝ) ^ d) ^ 2 ≤ (2 : ℝ) ^ n by linarith)

private theorem many {n k : ℕ} (hk : 2 ≤ k) (hm : 16 * k ^ 2 ≤ 2 ^ n) :
    2 ^ n ≤ 4 * k *
      (univ.filter (fun x : Fin (2 ^ n) ↦ k ≤ level n x ∧ level n x ≤ 2 * k)).card := by
  let M := 2 ^ n
  have hmax : 2 * k ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by dsimp [M]; nlinarith)
  rw [window hk (by omega) hmax]
  have hz := Nat.lt_mul_div_succ M (by omega : 0 < k)
  have hy := Nat.mul_div_le M (2 * k + 1)
  have hle : M / (2 * k + 1) ≤ M / k := Nat.div_le_div_left (by omega) (by omega)
  have hx := Nat.sub_add_cancel hle
  change M ≤ 4 * k * (M / k - M / (2 * k + 1))
  nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k by omega),
    congrArg (fun u ↦ k * u) hx, show 4 * k ≤ M by dsimp [M]; nlinarith]

/-- **Every polynomial cutoff misses an inverse-polynomial fraction on large shells.**
If $T(n)\le C n^d$ eventually for natural $C,d$, at least a $1/(4n^{d+1})$ fraction of every
sufficiently long shell takes more than $T(n)$ steps. The bound counts words, without making
any assumption about which language a timed computation decides.

Source: Arora and Barak, 8 January 2007 draft, second separation example on p. 277,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This quantifies the source's claim that
polynomial clocks miss an inverse-polynomial fraction of inputs at every large length. -/
theorem timeout_density (T : ℕ → ℕ) (C d : ℕ) (hT : ∀ᶠ n in atTop, T n ≤ C * n ^ d) :
    ∀ᶠ n in atTop, 2 ^ n ≤ 4 * n ^ (d + 1) *
      (univ.filter (fun x : Fin (2 ^ n) ↦ T n < time n x)).card := by
  filter_upwards [hT, long_shell (d + 1), eventually_ge_atTop (max 8 (C + 1))]
    with n limT hl hn
  let k := n ^ (d + 1)
  have hn8 : 8 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hk : 2 ≤ k := by dsimp [k]; rw [pow_succ]; nlinarith [Nat.pow_pos hn0 (n := d)]
  let B := univ.filter (fun x : Fin (2 ^ n) ↦ T n < time n x)
  have hsub : univ.filter (fun x : Fin (2 ^ n) ↦ k ≤ level n x ∧ level n x ≤ 2 * k) ⊆ B := by
    intro x hx; have h := (mem_filter.mp hx).2.1
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    have hc : C < n := by omega
    have hz : C * n ^ d < k := by
      dsimp [k]; rw [pow_succ, Nat.mul_comm (n ^ d) n]
      exact Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hn0)
    unfold time; nlinarith [Nat.le_mul_of_pos_left (level n x) (by omega : 0 < n)]
  exact (many hk hl).trans (Nat.mul_le_mul_left _ (card_le_card hsub))

/-- **Every polynomial cutoff leaves a polynomially weighted nonsummable timeout set.**
If a cutoff $T(n)$ is eventually bounded by $C n^d$, then weighting its timeout probability
by $n^{d+4}$ gives a divergent series over the same length law. This describes the timeouts
of this clock, not the errors of every algorithm for a language. The constants $C,d$ may be zero.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.10 and the second separation example,
pp. 276–277, <https://theory.cs.princeton.edu/complexity/book.pdf>. The inverse-polynomial
timeout mass obstructs the heuristic cutoff criterion, despite the finite average-time moment. -/
theorem unavoidable_timeouts (T : ℕ → ℕ) (C d : ℕ) (hT : ∀ᶠ n in atTop, T n ≤ C * n ^ d) :
    ¬ Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n + 1))) * (n : ℝ) ^ (d + 4) *
      ((univ.filter (fun x : Fin (2 ^ n) ↦ T n < time n x)).card / (2 : ℝ) ^ n)) := by
  intro hs
  obtain ⟨n, ⟨small, hm⟩, hn8⟩ := (((hs.tendsto_atTop_zero.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)).and (timeout_density T C d hT)).and (eventually_ge_atTop 8)).exists
  let B := univ.filter (fun x : Fin (2 ^ n) ↦ T n < time n x)
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hM : (2 : ℝ) ^ n ≤ 4 * (n : ℝ) ^ (d + 1) * B.card := by exact_mod_cast hm
  change 1 / ((n : ℝ) * (n + 1)) * (n : ℝ) ^ (d + 4) * ((B.card : ℝ) / 2 ^ n) < 1 at small
  have pos : 0 < (n : ℝ) := by positivity
  have hg : (n : ℝ) * (n + 1) * 4 ≤ (n : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (sq_nonneg (n : ℝ))]
  have bound := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (n : ℝ) * (n + 1))
  have endb := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (n : ℝ) ^ (d + 1) * B.card)
  rw [show d + 4 = (d + 1) + 3 by omega, pow_add] at small
  field_simp at small
  nlinarith

end ComplexityTheory.ReciprocalClock
