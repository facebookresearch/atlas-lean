/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare
public import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Twisted fourth moments in the elementary product ranges

For a polynomial of length $M$ twisting a fourth moment of length $K$,
the ordinary mean square suffices if $MK^2\le U$, and the trivial pointwise
bound on the twist suffices if $K^2\le U\le M^2$. In the latter range we
bound the twist uniformly and integrate the fourth power of the second factor.
-/

noncomputable section

namespace MetaMathlibExt.DirichletPolynomial

open Finset MeasureTheory

/-- **Divisor control of coefficients.** For nonnegative integers $N,r$ and a real
constant $C$, the complex coefficients $c_n$ satisfy $n|c_n|^2\le C\tau(n)^r$ for
$1\le n\le N$, where $\tau(n)$ counts positive divisors. The condition is vacuous at
$N=0$. -/
@[expose] public def Controlled (N r : ℕ) (C : ℝ) (c : ℕ → ℂ) : Prop :=
  ∀ n ∈ Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 ≤ C * n.divisors.card ^ r

private def pairs (M K n : ℕ) :=
  ((Icc 1 M) ×ˢ (Icc 1 K)).filter (fun p => p.1 * p.2 = n)

private def coeff (M K : ℕ) (c d : ℕ → ℂ) (n : ℕ) :=
  ∑ p ∈ pairs M K n, c p.1 * d p.2

private theorem pairs_card_le (M K n : ℕ) (hn : 0 < n) :
    (pairs M K n).card ≤ n.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨_, he⟩ := mem_filter.mp hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, he.symm⟩, hn.ne'⟩
  · rintro ⟨a, b⟩ hx ⟨e, f⟩ hy he
    change a = e at he
    subst e
    obtain ⟨hm, he₁⟩ := mem_filter.mp hx
    have he₂ := (mem_filter.mp hy).2
    have ha : 0 < a := (mem_Icc.mp (mem_product.mp hm).1).1
    exact Prod.ext rfl (Nat.mul_left_cancel ha (he₁.trans he₂.symm))

private theorem coeff_value (M K : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    value (M * K) (coeff M K c d) t = value M c t * value K d t := by
  let f := fun p : ℕ × ℕ => c p.1 * d p.2 *
    Complex.exp (-(Real.log (p.1 * p.2 : ℕ) : ℂ) * Complex.I * t)
  have hmap : ∀ p ∈ Icc 1 M ×ˢ Icc 1 K, p.1 * p.2 ∈ Icc 1 (M * K) := by
    intro p hp
    obtain ⟨hm, hk⟩ := mem_product.mp hp
    obtain ⟨hm₀, hm₁⟩ := mem_Icc.mp hm
    obtain ⟨hk₀, hk₁⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.mul_pos hm₀ hk₀, Nat.mul_le_mul hm₁ hk₁⟩
  calc
    _ = ∑ n ∈ Icc 1 (M * K), ∑ p ∈ pairs M K n, f p := by
      unfold value coeff
      apply sum_congr rfl
      intro n _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro p hp
      dsimp [f]
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ Icc 1 M ×ˢ Icc 1 K, f p := sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ => p.1 * p.2) hmap f
    _ = _ := by
      unfold value
      rw [sum_product, sum_mul_sum]
      refine sum_congr rfl fun m hm => sum_congr rfl fun k hk => ?_
      have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hm).1)
      have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hk).1)
      dsimp [f]
      rw [Nat.cast_mul, Real.log_mul hm₀ hk₀, Complex.ofReal_add,
        mul_mul_mul_comm (c m) _ (d k), ← Complex.exp_add]
      congr 2
      ring

private theorem card_divisors_mono {a n : ℕ} (h : a ∣ n) (hn : n ≠ 0) :
    a.divisors.card ≤ n.divisors.card := by
  refine card_le_card fun x hx => ?_
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans h, hn⟩

private theorem coeff_control {M K r s : ℕ} {C D : ℝ} {c d : ℕ → ℂ}
    (hc : Controlled M r C c) (hd : Controlled K s D d) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Controlled (M * K) (r + s + 2) (C * D) (coeff M K c d) := by
  intro n hn
  have hn₀ : 0 < n := (mem_Icc.mp hn).1
  let S := pairs M K n
  let P := (n.divisors.card : ℝ)
  have hp : 0 ≤ P := by unfold P; positivity
  have hcard : (S.card : ℝ) ≤ P := Nat.cast_le.mpr (pairs_card_le M K n hn₀)
  have hterm (p : ℕ × ℕ) (h : p ∈ S) :
      (n : ℝ) * ‖c p.1 * d p.2‖ ^ 2 ≤ C * D * P ^ (r + s) := by
    obtain ⟨hm, he⟩ := mem_filter.mp h
    obtain ⟨hm₁, hk₁⟩ := mem_product.mp hm
    have ha : (p.1.divisors.card : ℝ) ≤ P := Nat.cast_le.mpr
      (card_divisors_mono (show p.1 ∣ n from ⟨p.2, he.symm⟩) hn₀.ne')
    have hb : (p.2.divisors.card : ℝ) ≤ P := Nat.cast_le.mpr
      (card_divisors_mono (show p.2 ∣ n from ⟨p.1, he.symm.trans (Nat.mul_comm _ _)⟩) hn₀.ne')
    have hx : p.1 * ‖c p.1‖ ^ 2 ≤ C * P ^ r := (hc p.1 hm₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) hC)
    have hy : p.2 * ‖d p.2‖ ^ 2 ≤ D * P ^ s := (hd p.2 hk₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hD)
    rw [← he, Nat.cast_mul, norm_mul, mul_pow, pow_add]
    calc
      _ = (p.1 * ‖c p.1‖ ^ 2) * (p.2 * ‖d p.2‖ ^ 2) := by ring
      _ ≤ (C * P ^ r) * (D * P ^ s) := mul_le_mul hx hy (by positivity) (by positivity)
      _ = _ := by ring
  let F := fun p : ℕ × ℕ => ‖c p.1 * d p.2‖
  have hcs : (∑ p ∈ S, F p) ^ 2 ≤ S.card * ∑ p ∈ S, F p ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) F
  have hs : (n : ℝ) * ∑ p ∈ S, F p ^ 2 ≤ S.card * (C * D * P ^ (r + s)) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact sum_le_sum hterm
  have hnorm : ‖coeff M K c d n‖ ≤ ∑ p ∈ S, F p := norm_sum_le _ _
  calc
    _ ≤ (n : ℝ) * ((S.card : ℝ) * ∑ p ∈ S, F p ^ 2) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs) (by positivity)
    _ = (S.card : ℝ) * ((n : ℝ) * ∑ p ∈ S, F p ^ 2) := by ring
    _ ≤ (S.card : ℝ) * (S.card * (C * D * P ^ (r + s))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ P * (P * (C * D * P ^ (r + s))) := by gcongr
    _ = C * D * P ^ (r + s + 2) := by rw [pow_add]; ring

private theorem energy {N r : ℕ} {C : ℝ} {c : ℕ → ℂ} (hC : 0 ≤ C)
    (hc : Controlled N r C c) :
    ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 ≤ C * (1 + Real.log N) ^ (2 ^ r : ℕ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le r N) hC)
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  rw [← mul_div_assoc, le_div_iff₀ hn₀, mul_comm]
  exact hc n hn

private theorem small_square_on {N r : ℕ} {C U V : ℝ} {c : ℕ → ℂ}
    (hC : 0 ≤ C) (hc : Controlled N r C c) (hn : 1 ≤ N) (hNV : (N : ℝ) ≤ V)
    (hU₀ : 0 ≤ U) (hUV : U ≤ V) :
    (∫ t in U / 2..U, ‖value N c t‖ ^ 2) ≤
      5 * C * V * (1 + Real.log V) ^ (2 ^ r + 1 : ℕ) := by
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hV := hn'.trans hNV
  have hnlog := Real.log_nonneg hn'
  have hlog := Real.log_le_log (by linarith : 0 < (N : ℝ)) hNV
  have hL : 1 ≤ 1 + Real.log V := by linarith
  have hfactor : U - U / 2 + 4 * N * (1 + Real.log N) ≤ 5 * V * (1 + Real.log V) := by
    have hp : (N : ℝ) * (1 + Real.log N) ≤ V * (1 + Real.log V) := by gcongr
    nlinarith [mul_nonneg (by linarith : 0 ≤ V) (Real.log_nonneg hV)]
  apply (integral_norm_sq_le N c (show U / 2 ≤ U by linarith)).trans
  calc
    _ ≤ (5 * V * (1 + Real.log V)) * (C * (1 + Real.log V) ^ (2 ^ r : ℕ)) := by
      apply mul_le_mul hfactor _ (by positivity) (by positivity)
      exact (energy hC hc).trans (by gcongr)
    _ = _ := by rw [pow_succ]; ring

private theorem small_square {N r : ℕ} {C U : ℝ} {c : ℕ → ℂ}
    (hC : 0 ≤ C) (hc : Controlled N r C c) (hn : 1 ≤ N) (hNU : (N : ℝ) ≤ U) :
    (∫ t in U / 2..U, ‖value N c t‖ ^ 2) ≤
      5 * C * U * (1 + Real.log U) ^ (2 ^ r + 1 : ℕ) :=
  small_square_on hC hc hn hNU ((Nat.cast_nonneg N).trans hNU) le_rfl

private theorem controlled_pow {N r : ℕ} {C : ℝ} {c : ℕ → ℂ} (hC : 0 ≤ C)
    (hc : Controlled N r C c) (m : ℕ) (hm : 1 ≤ m) :
    ∃ d, Controlled (N ^ m) (r * m + 2 * (m - 1)) (C ^ m) d ∧
      ∀ t, value (N ^ m) d t = value N c t ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨c, by simpa using hc, by simp⟩
  | succ m hm ih =>
    obtain ⟨d, hd, he⟩ := ih
    rw [pow_succ, pow_succ C, show r * (m + 1) + 2 * (m + 1 - 1) =
      r * m + 2 * (m - 1) + r + 2 by rw [Nat.mul_succ]; omega]
    exact ⟨_, coeff_control hd hc (pow_nonneg hC _) hC, fun t => by
      rw [coeff_value, he, pow_succ]⟩

/-- **Even moments of a finite Dirichlet polynomial.** Suppose $N,m$ are positive integers,
$r$ is a nonnegative integer, $C,U$ are nonnegative, and $V$ majorizes $U$ and $N^m$.
If $n|c_n|^2 \le C\tau(n)^r$ for $1 \le n \le N$, then the integral of the $2m$-th
power of the absolute value of $\sum_{n \le N} c_n n^{-it}$ from $U/2$ to $U$ is at most
$5 C^m V(1+\log V)^{2^{rm+2(m-1)}+1}$. -/
public theorem even_moment_of_length_le {N m r : ℕ} {C U V : ℝ} {c : ℕ → ℂ}
    (hn : 1 ≤ N) (hm : 1 ≤ m) (hlen : (N : ℝ) ^ m ≤ V) (hU : 0 ≤ U) (hUV : U ≤ V)
    (hC : 0 ≤ C) (hc : Controlled N r C c) :
    (∫ t in U / 2..U, ‖value N c t‖ ^ (2 * m)) ≤
      5 * C ^ m * V * (1 + Real.log V) ^ (2 ^ (r * m + 2 * (m - 1)) + 1 : ℕ) := by
  obtain ⟨d, hd, he⟩ := controlled_pow hC hc m hm
  have h := small_square_on (pow_nonneg hC _) hd (Nat.one_le_pow m N hn)
    (by simpa using hlen) hU hUV
  simpa only [he, norm_pow, ← pow_mul, Nat.mul_comm m 2] using h

/-- **Twisted fourth moment with a product-length majorant.** Let $M,K$ be positive
integers, $r,s$ nonnegative integers and $C,D,U,V$ nonnegative reals with $U\le V$ and
$MK^2\le V$. Let $A(t)=\sum_{m=1}^M c_m m^{-it}$ and $B(t)=\sum_{k=1}^K d_k k^{-it}$.
Suppose the complex coefficients satisfy $m|c_m|^2\le C\tau(m)^r$ for $1\le m\le M$
and $k|d_k|^2\le D\tau(k)^s$ for $1\le k\le K$, where $\tau$ counts positive divisors.
Then $\int_{U/2}^U |A(t)|^2|B(t)|^4\,dt\le 5CD^2V(1+\log V)^{2^{r+2s+4}+1}$. -/
public theorem twisted_fourth_of_length_le {M K r s : ℕ} {C D U V : ℝ} {c d : ℕ → ℂ}
    (hm : 1 ≤ M) (hk : 1 ≤ K) (hprod : (M : ℝ) * K ^ 2 ≤ V) (hU₀ : 0 ≤ U) (hUV : U ≤ V)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : Controlled M r C c) (hd : Controlled K s D d) :
    (∫ t in U / 2..U, ‖value M c t‖ ^ 2 * ‖value K d t‖ ^ 4) ≤
      5 * C * D ^ 2 * V * (1 + Real.log V) ^ (2 ^ (r + 2 * s + 4) + 1 : ℕ) := by
  have hsq := coeff_control hd hd hD hD
  have htr := coeff_control hc hsq hC (mul_nonneg hD hD)
  have hNV : (↑(M * (K * K)) : ℝ) ≤ V := by simpa [sq] using hprod
  have h := small_square_on (mul_nonneg hC (mul_nonneg hD hD)) htr
    (Nat.mul_pos hm (Nat.mul_pos hk hk)) hNV hU₀ hUV
  simp only [coeff_value, norm_mul, mul_pow] at h
  rw [show r + (s + s + 2) + 2 = r + 2 * s + 4 by omega,
    show 5 * (C * (D * D)) = 5 * C * D ^ 2 by ring] at h
  simpa only [← pow_add] using h

/-- **Twisted fourth moment for short products.** Let $M,K$ be positive integers,
$r,s$ nonnegative integers and $C,D,U$ nonnegative reals with $MK^2\le U$.
Let $A(t)=\sum_{m=1}^M c_m m^{-it}$ and $B(t)=\sum_{k=1}^K d_k k^{-it}$.
Suppose the complex coefficients satisfy $m|c_m|^2\le C\tau(m)^r$ for $1\le m\le M$
and $k|d_k|^2\le D\tau(k)^s$ for $1\le k\le K$, where $\tau$ counts positive divisors.
Then $\int_{U/2}^U |A(t)|^2|B(t)|^4\,dt\le 5CD^2U(1+\log U)^{2^{r+2s+4}+1}$. -/
public theorem twisted_fourth_short {M K r s : ℕ} {C D U : ℝ} {c d : ℕ → ℂ}
    (hm : 1 ≤ M) (hk : 1 ≤ K) (hprod : (M : ℝ) * K ^ 2 ≤ U)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : Controlled M r C c) (hd : Controlled K s D d) :
    (∫ t in U / 2..U, ‖value M c t‖ ^ 2 * ‖value K d t‖ ^ 4) ≤
      5 * C * D ^ 2 * U * (1 + Real.log U) ^ (2 ^ (r + 2 * s + 4) + 1 : ℕ) := by
  have hU : 0 ≤ U := le_trans (by positivity) hprod
  exact twisted_fourth_of_length_le hm hk hprod hU le_rfl hC hD hc hd

private theorem pointwise {N r : ℕ} {C : ℝ} {c : ℕ → ℂ} (hC : 0 ≤ C)
    (hc : Controlled N r C c) (t : ℝ) :
    ‖value N c t‖ ^ 2 ≤ N * (C * (1 + Real.log N) ^ (2 ^ r : ℕ)) := by
  have hb : ‖value N c t‖ ≤ ∑ n ∈ Icc 1 N, ‖c n‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    simp
  have hh := sum_mul_sq_le_sq_mul_sq (Icc 1 N) (fun _ => (1 : ℝ)) (fun n => ‖c n‖)
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (energy hC hc) (Nat.cast_nonneg N))
  simpa using hh

/-- **Twisted fourth moment with a long twist.** Let $M,K$ be positive integers,
$r,s$ nonnegative integers and $C,D,U$ nonnegative reals with $K^2\le U\le M^2$.
Let $A(t)=\sum_{m=1}^M c_m m^{-it}$ and $B(t)=\sum_{k=1}^K d_k k^{-it}$.
Suppose the complex coefficients satisfy $m|c_m|^2\le C\tau(m)^r$ for $1\le m\le M$
and $k|d_k|^2\le D\tau(k)^s$ for $1\le k\le K$, where $\tau$ counts positive divisors.
Then $\int_{U/2}^U |A(t)|^2|B(t)|^4\,dt\le
5CD^2 M^2\sqrt U (1+\log M)^{2^r}(1+\log U)^{2^{2s+2}+1}$.

Source: [Baker, Harman and Pintz, *The difference between consecutive primes, II*
(§2, proof of Lemma 2, p. 536)][baker2001difference]. -/
public theorem twisted_fourth_long_twist {M K r s : ℕ} {C D U : ℝ} {c d : ℕ → ℂ}
    (hm : 1 ≤ M) (hk : 1 ≤ K) (hK : (K : ℝ) ^ 2 ≤ U) (hM : U ≤ (M : ℝ) ^ 2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : Controlled M r C c) (hd : Controlled K s D d) :
    (∫ t in U / 2..U, ‖value M c t‖ ^ 2 * ‖value K d t‖ ^ 4) ≤
      5 * C * D ^ 2 * M ^ 2 * Real.sqrt U * (1 + Real.log M) ^ (2 ^ r : ℕ) *
        (1 + Real.log U) ^ (2 ^ (2 * s + 2) + 1 : ℕ) := by
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hU : 1 ≤ U := le_trans (one_le_pow₀ hk') hK
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hM₀ := Real.log_nonneg (show 1 ≤ (M : ℝ) by exact_mod_cast hm)
  have hUlog := Real.log_nonneg hU
  have hsq : (∫ t in U / 2..U, ‖value K d t‖ ^ 4) ≤
      5 * D ^ 2 * U * (1 + Real.log U) ^ (2 ^ (2 * s + 2) + 1 : ℕ) := by
    have h := small_square (mul_nonneg hD hD) (coeff_control hd hd hD hD)
      (Nat.mul_pos hk hk) (show (↑(K * K) : ℝ) ≤ U by simpa [sq] using hK)
    simp only [coeff_value, norm_mul, mul_pow, ← pow_add, show s + s + 2 = 2 * s + 2 by omega]
      at h
    rw [sq D]
    exact h
  let B := (M : ℝ) * (C * (1 + Real.log M) ^ (2 ^ r : ℕ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv (N : ℕ) (v : ℕ → ℂ) : Continuous (value N v) := by unfold value; fun_prop
  have hmono : (∫ t in U / 2..U, ‖value M c t‖ ^ 2 * ‖value K d t‖ ^ 4) ≤
      ∫ t in U / 2..U, B * ‖value K d t‖ ^ 4 := by
    have hv₁ := hv M c
    have hv₂ := hv K d
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact fun t _ => mul_le_mul_of_nonneg_right (pointwise hC hc t) (by positivity)
  rw [intervalIntegral.integral_const_mul] at hmono
  apply hmono.trans
  apply (mul_le_mul_of_nonneg_left hsq hB).trans
  have hmu : U ≤ M * Real.sqrt U := by
    have hs := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg M, hM⟩
    nlinarith [Real.sq_sqrt hU₀, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg U)]
  dsimp [B]
  calc
    _ ≤ (M * (C * (1 + Real.log M) ^ (2 ^ r : ℕ))) *
        (5 * D ^ 2 * (M * Real.sqrt U) * (1 + Real.log U) ^ (2 ^ (2 * s + 2) + 1 : ℕ)) := by
      gcongr
    _ = _ := by ring

end MetaMathlibExt.DirichletPolynomial
