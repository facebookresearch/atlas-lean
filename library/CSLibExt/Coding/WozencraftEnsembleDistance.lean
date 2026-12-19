/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Wozencraft
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Low-distance members of the binary Wozencraft ensemble

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.3, Theorem 10.3.1, pp. 193–194.
-/

@[expose] public section

namespace Cslib.CodingTheory.Justesen

open Finset Real Filter
open scoped Topology

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

/-- **Bad multipliers.** Fix an additive labeling $\varphi:F\simeq\mathbb F_2^k$ of a finite
field. At radius $e$, count a unit $u$ as bad if some nonzero message produces a word of weight
at most $e$ under $a\mapsto(\varphi(a),\varphi(ua))$. Each multiplier is counted only once.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.3, Theorem 10.3.1, pp. 193–194 (binary ensemble). -/
def badMultipliers (φ : F ≃+ (Fin k → ZMod 2)) (e : ℕ) : Finset Fˣ :=
  univ.filter fun u ↦ ∃ a : F, a ≠ 0 ∧ hammingNorm (wozencraftEncode φ u a) ≤ e

omit [DecidableEq F] in
private theorem card_field (φ : F ≃+ (Fin k → ZMod 2)) : Fintype.card F = 2^k := by
  simpa [ZMod.card] using Fintype.card_congr φ.toEquiv

private theorem bad_card (φ : F ≃+ (Fin k → ZMod 2)) (e : ℕ) :
    (badMultipliers φ e).card ≤ (∑ j ∈ range (e+1), (k+k).choose j) - 1 := by
  classical
  let D := badMultipliers φ e
  let B := Hamming.ball (0 : Fin (k+k) → ZMod 2) e
  have wit (u : D) : ∃ a : F, a ≠ 0 ∧ hammingNorm (wozencraftEncode φ u.val a) ≤ e :=
    (mem_filter.mp u.property).2
  choose msg hne hlow using wit
  let f (u : D) := wozencraftEncode φ u.val (msg u)
  have hf (u : D) : f u ∈ B.erase 0 := by
    apply mem_erase.mpr
    refine ⟨fun hz ↦ hne u ?_, ?_⟩
    · exact (wozencraftEncode_eq_iff φ (u := u.val) (v := u.val) (a' := 0)).mp
        (hz.trans (map_zero _).symm) |>.1
    · exact Hamming.mem_ball.mpr (by simpa only [hammingDist_zero_left] using hlow u)
  have inj : Function.Injective (fun u : D ↦ (⟨f u, hf u⟩ : B.erase 0)) := by
    intro u v h
    exact Subtype.ext
      (((wozencraftEncode_eq_iff φ).mp (congrArg Subtype.val h)).2.resolve_left (hne u))
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe] at h
  rw [card_erase_of_mem (show 0 ∈ B by simp [B]), Hamming.card_ball] at h
  simpa [Fintype.card_fin, ZMod.card] using h

/-- **Finite ensemble bound.** For a finite field $F$ additively identified with the $k$-bit
vectors by $\varphi$, call $u\ne0$ bad if $(\varphi(a),\varphi(ua))$ has at most $e$ nonzero
bits for some $a\ne0$. At any integer radius $e\ge0$, the fraction of bad multipliers among
the units is at most $\max\{V-1,0\}/\max\{2^k-1,0\}$, where $V=\sum_{j=0}^e\binom{2k}{j}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.3, proof of Theorem 10.3.1, p. 194. A low-weight nonzero word
witnesses at most one bad multiplier. Here the argument gives the explicit binary bound
(V−1)/(2^k−1) at every inclusive integer radius. -/
theorem wozencraft_bad_fraction_le_volume (φ : F ≃+ (Fin k → ZMod 2)) (e : ℕ) :
    ((badMultipliers φ e).card : ℝ) / Fintype.card Fˣ ≤
      (((∑ j ∈ range (e+1), (2 * k).choose j) - 1 : ℕ) : ℝ) / ((2^k-1 : ℕ) : ℝ) := by
  rw [Fintype.card_units, card_field φ, two_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bad_card φ e)) (by positivity)

/-- **Exponential fraction bound.** Fix a finite field $F$ with an additive bijection $\varphi$ to
$k$-bit vectors. Choose $0\le\rho\le1/2$ and an integer $0\le e\le2k\rho$. A nonzero
multiplier $u$ is bad when $(\varphi(a),\varphi(ua))$ has at most $e$ nonzero bits for some
$a\ne0$. The fraction of bad units is at most $2\exp[-k(\ln2-2h(\rho))]$, with $h$ binary
entropy in nats.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.3, Theorem 10.3.1 and (10.5)–(10.7), pp. 193–194. The source
estimates q-ary bad codes asymptotically. The binary prefactor 2 and the finite exponent −k(ln
2−2h(ρ)), with h in nats, are derived here. -/
theorem wozencraft_bad_fraction_le_exp (φ : F ≃+ (Fin k → ZMod 2)) {e : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 (1 / 2)) (he : (e : ℝ) ≤ ρ * (2 * k)) :
    ((badMultipliers φ e).card : ℝ) / Fintype.card Fˣ ≤
      2 * exp (-(log 2 - 2 * binEntropy ρ) * k) := by
  have hv := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
    (q := 2) (n := k+k) (e := e) (by decide) hρ.1 (by norm_num; exact hρ.2)
    (by push_cast; linarith)
  simp only [Nat.reduceSub, one_pow, mul_one, qaryEntropy_two, Nat.cast_add] at hv
  have hc : ((badMultipliers φ e).card : ℝ) ≤ exp ((k+k : ℝ) * binEntropy ρ) :=
    (Nat.cast_le.mpr ((bad_card φ e).trans (Nat.sub_le _ _))).trans hv
  have hk : 2 ≤ (2^k : ℕ) := by rw [← card_field φ]; exact Fintype.one_lt_card
  have hden : (2:ℝ)^k ≤ 2 * (Fintype.card Fˣ : ℝ) := by
    rw [Fintype.card_units, card_field φ, Nat.cast_sub (by omega)]
    push_cast
    have : (2:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
    linarith
  have hpos : (0:ℝ) < Fintype.card Fˣ := Nat.cast_pos.mpr Fintype.card_pos
  have hex : exp (-(log 2 - 2 * binEntropy ρ) * k) = exp ((k+k : ℝ)*binEntropy ρ) / (2:ℝ)^k := by
    rw [show -(log 2 - 2 * binEntropy ρ) * k = (k+k)*binEntropy ρ - k*log 2 by ring,
      exp_sub, exp_nat_mul, exp_log (by norm_num : 0 < (2:ℝ))]
  rw [hex, div_le_iff₀ hpos]
  calc _ ≤ exp ((k+k : ℝ) * binEntropy ρ) := hc
       _ ≤ _ := by
         field_simp
         nlinarith [mul_le_mul_of_nonneg_left hden (exp_pos ((k+k : ℝ) * binEntropy ρ)).le]

/-- **Vanishing bad fraction.** Fix $0\le\rho\le1/2$ with binary entropy $h(\rho)<(\ln2)/2$ in
nats. For any $\varepsilon>0$, all sufficiently large $k$ have the following property. For
every finite field $F$ additively identified with the $k$-bit vectors by $\varphi$ and every
integer $0\le e\le2k\rho$, fewer than an $\varepsilon$ fraction of nonzero $u\in F$ give a
word $(\varphi(a),\varphi(ua))$ of weight at most $e$ for any nonzero message $a$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.3, Theorem 10.3.1, pp. 193–194 (binary asymptotic abundance).
-/
theorem eventually_wozencraft_bad_fraction_lt {ρ ε : ℝ} (hρ : ρ ∈ Set.Icc 0 (1 / 2))
    (hH : binEntropy ρ / log 2 < 1 / 2) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
      (φ : F ≃+ (Fin k → ZMod 2)) (e : ℕ), (e : ℝ) ≤ ρ * (2 * k) →
      ((badMultipliers φ e).card : ℝ) / Fintype.card Fˣ < ε := by
  have hc : -(log 2 - 2 * binEntropy ρ) < 0 := by
    have := (div_lt_iff₀ (log_pos one_lt_two)).mp hH
    linarith
  have ht := (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually_lt_const (by simpa using hε))
  exact ⟨K, fun k hk F _ _ _ φ e he ↦ (wozencraft_bad_fraction_le_exp φ hρ he).trans_lt (hK k hk)⟩

end Cslib.CodingTheory.Justesen
