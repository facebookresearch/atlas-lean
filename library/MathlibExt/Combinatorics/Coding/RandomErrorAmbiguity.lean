/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Data.Finset.Max

/-!
# Ambiguity under uniform additive errors

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.24(1), p. 159; The exercise asks for a transmitted word with ambiguity on
almost all error patterns above the list-decoding capacity rate. Here the error law is specified
as uniform on a finite set, with a finite pair count and an asymptotic specialization to a
closed Hamming ball. -/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.RandomErrorAmbiguity

open Finset Real
open MathlibExt.InformationTheory.HammingBallVolume

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] {n : ℕ}

/-- **Unambiguous error patterns.** Let $C$ be a code in $A^n$ over a finite additive alphabet,
$c$ the transmitted codeword, $r$ a natural radius, and $E$ a set of allowed error words of
weight at most $r$. Keep the errors $z\in E$ for which the closed radius-$r$ ball around $c+z$
contains at most one codeword. It contains $c$ under the stated assumptions, so this means
exactly one. Sampling uniformly from nonempty $E$ gives each of its patterns equal probability.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.24(1), p. 159; The exercise asks when another candidate is present near the
corrupted word. Here unambiguous errors are defined inside a specified support set of weight at
most r; the transmitted word is then itself in the closed decoding ball. -/
def unambiguousErrors (C E : Finset (Fin n → A)) (r : ℕ) (c : Fin n → A) : Finset (Fin n → A) :=
  E.filter fun z ↦ (C ∩ Hamming.ball (c + z) r).card ≤ 1

/-- **Finite random-error ambiguity bound.** Let $C\subseteq A^n$ be nonempty, with $A$ a finite
additive commutative group of size $q$. Let $E$ be any nonempty set of errors of weight at most
$r$, sampled uniformly. At some transmitted codeword the fraction of errors leaving a unique
radius-$r$ candidate is at most $q^n/(|C||E|)$. One may take $E$ to be the whole closed ball
or a nonempty exact-weight shell; the denominator uses the actual size of the chosen set.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercises 7.23 and 7.24(1), pp. 158–159; the first exercise asks for graph degree
estimates and is suggested for the random-error converse. Here counting pairs gives some
transmitted word with unambiguous fraction at most q^n/(|C||E|) for any nonempty uniform error
set E within the radius. -/
theorem exists_fraction_le (C E : Finset (Fin n → A)) (r : ℕ) (hC : C.Nonempty) (hE : E.Nonempty)
    (hw : ∀ z ∈ E, hammingNorm z ≤ r) :
    ∃ c ∈ C, ((unambiguousErrors C E r c).card : ℝ) / E.card ≤
      (Fintype.card A : ℝ) ^ n / (C.card * (E.card : ℝ)) := by
  let good := unambiguousErrors C E r
  have mem {c z} (hc : c ∈ C) (hz : z ∈ good c) : c ∈ C ∩ Hamming.ball (c + z) r := by
    refine mem_inter.mpr ⟨hc, Hamming.mem_ball.mpr ?_⟩
    simpa [hammingDist, hammingNorm, Pi.add_apply] using hw z (mem_filter.mp hz).1
  let recv (p : (c : Fin n → A) × (Fin n → A)) := p.1 + p.2
  have inj : Set.InjOn recv (C.sigma good : Set ((c : Fin n → A) × (Fin n → A))) := by
    rintro ⟨c,z⟩ h ⟨b,w⟩ h' eq
    obtain ⟨hc,hz⟩ := mem_sigma.mp h
    obtain ⟨hb,hw'⟩ := mem_sigma.mp h'
    change c + z = b + w at eq
    have he : c = b := card_le_one_iff.mp (mem_filter.mp hz).2 (mem hc hz)
      (eq ▸ mem hb hw')
    subst b
    exact congrArg (Sigma.mk c) (add_left_cancel eq)
  have count := card_le_card_of_injOn recv (t := univ) (fun _ _ ↦ mem_univ _) inj
  rw [card_sigma, card_univ, Fintype.card_pi_const] at count
  obtain ⟨c,hc,hmin⟩ := C.exists_min_image (fun c ↦ (good c).card) hC
  have hmul : C.card * (good c).card ≤ Fintype.card A ^ n := by
    simpa using (sum_le_sum fun b hb ↦ hmin b hb).trans count
  have hcpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hepos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  refine ⟨c, hc, ?_⟩
  rw [div_le_div_iff₀ hepos (mul_pos hcpos hepos)]
  have hreal : (C.card : ℝ) * (good c).card ≤ (Fintype.card A : ℝ) ^ n := by exact_mod_cast hmul
  change ((good c).card : ℝ) * _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hreal hepos.le]

/-- **Exponential scarcity from a finite volume surplus.** Let $C,E\subseteq A^n$ be nonempty
over a finite additive commutative group of cardinality $q\ge2$. Sample uniformly from $E$,
whose errors all have weight at most $r$. If $|C||E|\ge q^n q^{\gamma n}$ for some $\gamma>0$,
then one transmitted word has unambiguous fraction at most $q^{-\gamma n}$, with candidates
always taken from the entire closed radius-$r$ ball.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.24(1), p. 159; The exercise asks for exponentially rare unique outcomes with a
positive rate gap γ. Here the finite volume surplus |C||E|≥q^(n+γn) implies an unambiguous
fraction at most q^(−γn) for some word; positivity of γ is needed to interpret this as decay,
not for the finite comparison. -/
theorem exists_fraction_le_rpow (C E : Finset (Fin n → A)) (r : ℕ) (hC : C.Nonempty)
    (hE : E.Nonempty) (hw : ∀ z ∈ E, hammingNorm z ≤ r) (hq : 2 ≤ Fintype.card A)
    {γ : ℝ} (_hγ : 0 < γ) (hslack : (Fintype.card A : ℝ) ^ n * (Fintype.card A : ℝ) ^ (γ * n) ≤
      C.card * (E.card : ℝ)) : ∃ c ∈ C, ((unambiguousErrors C E r c).card : ℝ) / E.card ≤
        (Fintype.card A : ℝ) ^ (-(γ * n)) := by
  have hq' : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (show 0 < Fintype.card A by omega)
  obtain ⟨c,hc,h⟩ := exists_fraction_le C E r hC hE hw
  refine ⟨c, hc, h.trans ?_⟩
  rw [rpow_neg hq'.le, ← one_div, div_le_div_iff₀ (by positivity) (rpow_pos_of_pos hq' _),
    one_mul]
  exact hslack

/-- **Finite correction at an integral radius.**
Let $C$ be a nonempty length-$n$ code over a finite additive commutative group of size $q\ge2$.
Assume $n>0$, $0\le r\le n$ integral, and base-$q$ rate at least $1-H_q(r/n)+\gamma$ with
$\gamma>0$. For some transmitted word, uniform errors in the closed ball of radius $r$ leave a
unique candidate with probability at most $(n+1)q^{-\gamma n}$. Here $H_q$ is entropy in nats
divided by $\log q$. This uses the shell at weight $r$ only to lower-bound the size of the sampled
ball. The condition $\gamma>0$ matches the asymptotic statement; this finite bound does not use it.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.24(1), p. 159; The exercise asks for an asymptotic ambiguity conclusion above
rate 1−H_q(ρ). Here uniform closed-ball errors at integer radius r give the finite uniqueness
bound (n+1)q^(−γn), with entropy in base q; γ>0 is relevant to decay, and a shell is used only
to bound ball size. -/
theorem exists_ball_fraction_le (C : Finset (Fin n → A)) (hC : C.Nonempty) (hn : 0 < n)
    (hq : 2 ≤ Fintype.card A) {r : ℕ} (hr : r ≤ n) {γ : ℝ} (_hγ : 0 < γ)
    (hR : 1 - qaryEntropy (Fintype.card A) (r / (n : ℝ)) / log (Fintype.card A) + γ ≤
      log C.card / (n * log (Fintype.card A))) :
    let E := Hamming.ball (0 : Fin n → A) r
    ∃ c ∈ C, ((unambiguousErrors C E r c).card : ℝ) / E.card ≤
      (n + 1 : ℝ) * (Fintype.card A : ℝ) ^ (-(γ * n)) := by
  let q := Fintype.card A
  let E := Hamming.ball (0 : Fin n → A) r
  let H := qaryEntropy q (r / (n : ℝ))
  have hq₁ : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hl : 0 < log (q : ℝ) := log_pos hq₁
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hE : E.Nonempty := ⟨0, by simp [E]⟩
  have hV : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hw (z : Fin n → A) (hz : z ∈ E) : hammingNorm z ≤ r := by
    simpa only [hammingDist_zero_left] using Hamming.mem_ball.mp hz
  obtain ⟨c, hcC, h⟩ := exists_fraction_le C E r hC hE hw
  refine ⟨c, hcC, h.trans ?_⟩
  have hterm : n.choose r * (q - 1) ^ r ≤ ∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j :=
    single_le_sum (f := fun j ↦ n.choose j * (q - 1) ^ j) (fun _ _ ↦ Nat.zero_le _) (by simp)
  have hv : exp (n * H) ≤ E.card * (n + 1 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mp
    refine (choose_mul_pow_ge hq hn hr).trans ?_
    rw [show E.card = ∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j by simp [E, q]]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ q by omega)]
    exact_mod_cast hterm
  have hrate := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hl)).mp hR
  change (1 - H / log q + γ) * (n * log q) ≤ log C.card at hrate
  have hx : n * log q + log q * (γ * n) ≤ log C.card + n * H := by
    nlinarith only [hrate, congrArg (fun z : ℝ ↦ z * n) (div_mul_cancel₀ H hl.ne')]
  have hx' := exp_le_exp.mpr hx
  rw [exp_add, exp_nat_mul, exp_log (zero_lt_one.trans hq₁),
    ← rpow_def_of_pos (zero_lt_one.trans hq₁), exp_add, exp_log hc] at hx'
  have htotal := hx'.trans (mul_le_mul_of_nonneg_left hv hc.le)
  change (q : ℝ) ^ n / (C.card * (E.card : ℝ)) ≤ (n + 1 : ℝ) * (q : ℝ) ^ (-(γ * n))
  rw [rpow_neg (zero_lt_one.trans hq₁).le, ← div_eq_mul_inv,
    div_le_div_iff₀ (mul_pos hc hV) (rpow_pos_of_pos (zero_lt_one.trans hq₁) _)]
  linarith only [htotal]

/-- **Uniform ball errors above list-decoding capacity.** Fix a finite additive alphabet of
size $q\ge2$, $0\le\rho<1-1/q$, and a rate gap $\gamma>0$. For all sufficiently large $n$,
every nonempty code of base-$q$ rate at least $1-H_q(\rho)+\gamma$ has a codeword at which the
unambiguous fraction is at most $q^{-\gamma n/2}$. Here $H_q$ is normalized by $\log q$;
errors are uniform on the **closed ball** of radius $\lfloor\rho n\rfloor$, not on its outer
shell. All remaining error patterns give at least two distinct radius-compatible codewords.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.24(1), p. 159; The exercise asks for some codeword with overwhelmingly
ambiguous random errors when the rate exceeds 1−H_q(ρ) by γ>0. Here for fixed q, ρ<1−1/q and
sufficiently large n, uniform errors on the closed radius-⌊ρn⌋ ball leave a unique candidate
with probability at most q^(−γn/2), using base-q entropy. -/
theorem eventually_exists_ambiguous (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hq : 2 ≤ Fintype.card A) {ρ γ : ℝ} (hρ : ρ ∈ Set.Ico 0 (1 - 1 / (Fintype.card A : ℝ)))
    (hγ : 0 < γ) : ∃ N : ℕ, ∀ n ≥ N, ∀ C : Finset (Fin n → A), C.Nonempty →
      1 - qaryEntropy (Fintype.card A) ρ / log (Fintype.card A) + γ ≤
        log C.card / (n * log (Fintype.card A)) →
      let r := ⌊ρ * n⌋₊
      let E := Hamming.ball (0 : Fin n → A) r
      ∃ c ∈ C, ((unambiguousErrors C E r c).card : ℝ) / E.card ≤
        (Fintype.card A : ℝ) ^ (-((γ / 2) * n)) := by
  let q := Fintype.card A
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by exact hq)
  have hl : 0 < log (q : ℝ) := log_pos hq'
  have hρ₁ : ρ ≤ 1 := hρ.2.le.trans (sub_le_self _ (by positivity))
  obtain ⟨N,hN⟩ := sum_choose_mul_pow_ge_exp hq hρ.1 hρ₁ (mul_pos (half_pos hγ) hl)
  refine ⟨max N 1, fun n hn C hC hrate ↦ ?_⟩
  let r := ⌊ρ * n⌋₊
  let E := Hamming.ball (0 : Fin n → A) r
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hv : exp (n * qaryEntropy q ρ - γ / 2 * log q * n) ≤ E.card := by
    simpa [E, r, Hamming.card_ball, q] using hN n (le_of_max_le_left hn)
  have hrate' := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn') hl)).mp hrate
  change (1 - qaryEntropy q ρ / log q + γ) * (n * log q) ≤ log C.card at hrate'
  have hexp : n * log q + log q * (γ / 2 * n) ≤ log C.card +
      (n * qaryEntropy q ρ - γ / 2 * log q * n) := by
    have hcancel : qaryEntropy q ρ / log q * log q = qaryEntropy q ρ := div_mul_cancel₀ _ hl.ne'
    nlinarith only [hrate', congrArg (fun z : ℝ ↦ z * n) hcancel]
  have hw (z : Fin n → A) (hz : z ∈ E) : hammingNorm z ≤ r := by
    simpa only [hammingDist_zero_left] using Hamming.mem_ball.mp hz
  apply exists_fraction_le_rpow C E r hC ⟨0, by simp [E]⟩ hw hq (half_pos hγ)
  have h := exp_le_exp.mpr hexp
  rw [exp_add, exp_nat_mul, exp_log (zero_lt_one.trans hq'),
    ← rpow_def_of_pos (zero_lt_one.trans hq'), exp_add, exp_log hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv hc.le)

end MathlibExt.Combinatorics.Coding.RandomErrorAmbiguity
