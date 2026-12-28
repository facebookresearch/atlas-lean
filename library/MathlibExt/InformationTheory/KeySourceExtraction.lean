/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Probability.MarkovMixing
import Mathlib.Probability.Distributions.Uniform
import MathlibExt.Probability.Concentration.HoeffdingPi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Key-source extraction and statistical one-time secrecy

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.10, pp. 207–208. The exercise asks for both implications and gives asymptotic length
conditions. The problem comes from D. Bosley and Y. Dodis, *Does privacy require true randomness?*,
Theory of Cryptography (TCC 2007), LNCS 4392, Springer, 2007, pp. 1–20, numbered as in the authors'
version of November 28, 2006, Lemma 1, Lemma 2 with its proof and Theorem 1(a)
(not read; unverified), which contain the finite error accounting and the random-coloring argument
formalized here. The existence proof here supplies no efficient coloring algorithm.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.KeySourceExtraction

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_comm tvDist_eq_sum_abs_sub_div_two)

variable {K M C B A : Type*}

/-- **Finite key law.** Key-source classes are sets of normalized nonnegative atom tables.
No particular entropy bound or algebraic structure on the keys is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, pp. 207–208, uses a class of distributions on bit-string keys; this representation
allows any finite key alphabet. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

/-- **A finite uniform input.** Every element has mass the reciprocal of the alphabet size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10(2a), p. 208, uses uniform message bits at each fixed key; here the same uniform law
is defined on any finite nonempty alphabet. -/
noncomputable def uniform (A : Type*) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

/-- **Mass of an output event.** Push an input law through a deterministic map and test
membership in a subset of outputs, summing the original masses over its preimage.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, compares ciphertext laws in statistical distance. The finite event
formulation is used here. -/
noncomputable def event [Fintype A] [DecidableEq B] (p : Law A) (f : A → B) (T : Finset B) : ℝ :=
  ∑ x, p.mass x * (if f x ∈ T then 1 else 0)

/-- **Deterministic extraction for a class of key laws.** For every allowed input law, every
event in the output alphabet has probability within the error of its uniform probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10(1)–(2), p. 208, asks about deterministic bit extractors; this definition uses all
events on an arbitrary nonempty finite output alphabet. -/
def Extracts [Fintype K] [Fintype B] [DecidableEq B] (sources : Set (Law K)) (f : K → B)
    (error : ℝ) : Prop := ∀ p ∈ sources, ∀ T, |event p f T - T.card / (Fintype.card B : ℝ)| ≤ error

/-- **Pairwise one-time statistical secrecy.** For a fixed key law from the class and any two
fixed messages, the ciphertexts have event probabilities differing by at most the given error.
This compares the two ciphertext laws; it does not require either one to be uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, defines this pairwise statistical criterion for bit strings. No
computational, multi-use or authentication guarantee is considered here. -/
def Secret [Fintype K] [DecidableEq C] (sources : Set (Law K)) (enc : K → M → C)
    (error : ℝ) : Prop := ∀ p ∈ sources, ∀ u w T,
    |event p (enc · u) T - event p (enc · w) T| ≤ error

/-- **An extracted additive pad.** Subtracting the extracted key recovers the message for every
key. If that pad is within $e$ of uniform then every pair of ciphertext laws is within $2e$.
Translation is a permutation, so the same uniform reference works for both messages.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10(1), p. 208, asks for a $2e$-secure encryption from an $e$-extractor on bits. The
argument here applies to any finite additive commutative group. -/
theorem pad [Fintype K] [Fintype M] [AddCommGroup M] [DecidableEq M]
    (sources : Set (Law K)) (ext : K → M) {e : ℝ} (h : Extracts sources ext e) :
    (∀ k u, (ext k + u) - ext k = u) ∧ Secret sources (fun k u ↦ ext k + u) (2 * e) := by
  refine ⟨fun k u ↦ by abel, ?_⟩; intro p hp u w T
  have bound (m : M) : |event p (fun k ↦ ext k + m) T - T.card / (Fintype.card M : ℝ)| ≤ e := by
    let U := T.map (Equiv.addRight (-m)).toEmbedding
    have hm (x : M) : x ∈ U ↔ x + m ∈ T := by simp [U, Equiv.addRight]
    simpa only [event, hm, U, card_map] using h p hp U
  linarith [abs_sub_le (event p (fun k ↦ ext k + u) T) (T.card / (Fintype.card M : ℝ))
    (event p (fun k ↦ ext k + w) T), bound u, bound w,
    abs_sub_comm (T.card / (Fintype.card M : ℝ)) (event p (fun k ↦ ext k + w) T)]

private lemma mean_le [Fintype A] (p : Law A) (f : A → ℝ) {c e : ℝ} (h : ∀ x, |f x - c| ≤ e) :
    |(∑ x, p.mass x * f x) - c| ≤ e := by
  have he v : (∑ x, p.mass x * v) = v := by rw [← sum_mul, p.total, one_mul]
  calc
    _ = |∑ x, p.mass x * (f x - c)| := by simp [mul_sub, sum_sub_distrib, he]
    _ ≤ ∑ x, p.mass x * |f x - c| := by simpa [abs_mul, abs_of_nonneg (p.nonneg _)] using
                                              abs_sum_le_sum_abs (fun x ↦ p.mass x * (f x - c)) univ
    _ ≤ ∑ x, p.mass x * e := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x)
    _ = e := he e

/-- **Extracting keys by encrypting a fixed message.**
For finite key, message, colour and ciphertext sets, the message set nonempty, assume pairwise
ciphertext secrecy with error $a$. Supply one coloring of ciphertexts that is $b$-close to
uniform for a uniform message at each fixed key. Coloring the encryption of any fixed message
then extracts from every key law in the class with error $a+b$. The auxiliary map must be the
same for every key.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10(2b), p. 208, asks for the all-zero message and equal errors. D. Bosley and Y. Dodis,
*Does privacy require true randomness?*, Theory of Cryptography (TCC 2007), LNCS 4392, Springer,
2007, pp. 1–20, numbered as in the authors' version of November 28, 2006, Lemma 1
(not read; unverified). -/
theorem fixed_message [Fintype K] [Fintype M] [Nonempty M] [Fintype B] [DecidableEq C]
    [DecidableEq B] [Finite C] (sources : Set (Law K)) (enc : K → M → C) (color : C → B)
    (zero : M) {a b : ℝ} (hs : Secret sources enc a)
    (hc : ∀ k T, |event (uniform M) (fun u ↦ color (enc k u)) T -
      T.card / (Fintype.card B : ℝ)| ≤ b) :
    Extracts sources (fun k ↦ color (enc k zero)) (a + b) := by
  classical
  let _ := Fintype.ofFinite C
  intro p hp T
  let A k u := if color (enc k u) ∈ T then (1 : ℝ) else 0
  let obs u := ∑ k, p.mass k * A k u
  let target := T.card / (Fintype.card B : ℝ)
  let mix := ∑ u, (uniform M).mass u * obs u
  have ha : |mix - obs zero| ≤ a := by
    apply mean_le; intro u
    simpa [obs, A, event] using hs p hp u zero (univ.filter fun c ↦ color c ∈ T)
  have he : mix = ∑ k, p.mass k * event (uniform M) (fun u ↦ color (enc k u)) T := by
    dsimp [mix, obs, event, A]; simp_rw [mul_sum]; rw [sum_comm]; congr 1; funext k
    exact sum_congr rfl fun u _ ↦ by ring
  have hb : |mix - target| ≤ b := he ▸ mean_le p _ (fun k ↦ hc k T)
  change |obs zero - target| ≤ a + b; rw [abs_sub_comm] at ha
  exact (abs_sub_le _ mix _).trans (add_le_add ha hb)

/-- **One common coloring for all fixed keys.** For a finite ciphertext set, write $K,M,R$
for the numbers of keys, messages and colors, with $M,R\ge1$. If $2K2^R\exp(-2M b ^ 2)<1$
at positive error $b$, some deterministic coloring makes every fixed-key encryption of a
uniform message $b$-close to uniform on the colors. Correct decryption guarantees distinct
ciphertexts within a key; the images of different keys need not be disjoint. The coloring is
existential, not efficiently computed.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10(2a), p. 208, asks for a simultaneous deterministic extractor for fixed-key sources at
the stated bit lengths. D. Bosley and Y. Dodis, *Does privacy require true randomness?*, Theory of
Cryptography (TCC 2007), LNCS 4392, Springer, 2007, pp. 1–20, numbered as in the authors' version of
November 28, 2006, Lemma 2 and its proof by random coloring (not read; unverified). The factor 2 in
the condition here comes from bounding both tails. -/
theorem common_coloring [Fintype K] [Fintype M] [Nonempty M] [Finite C] [Fintype B]
    [Nonempty B] [DecidableEq B] (enc : K → M → C) (dec : K → C → M)
    (correct : ∀ k u, dec k (enc k u) = u) {b : ℝ} (hb : 0 < b)
    (budget : Fintype.card K * (2 : ℝ) ^ Fintype.card B *
      (2 * exp (-2 * b ^ 2 * Fintype.card M)) < 1) :
    ∃ color : C → B, ∀ k T, |event (uniform M) (fun u ↦ color (enc k u)) T -
      T.card / (Fintype.card B : ℝ)| ≤ b := by
  classical
  let _ := Fintype.ofFinite C
  let _ : MeasurableSpace B := ⊤
  let _ : DiscreteMeasurableSpace B := ⟨fun _ ↦ trivial⟩
  let μ : Measure B := Measure.uniformOfFinset univ
  have : IsProbabilityMeasure μ := ⟨by
    simpa [μ, Measure.uniformOfFinset_apply] using ENNReal.div_self
      (a := (Fintype.card B : ℝ≥0∞)) (by positivity) (by finiteness)⟩
  let P := Measure.pi fun _ : C ↦ μ
  let F (T : Finset B) : B → ℝ := (T : Set B).indicator 1
  have hm (T : Finset B) : ∫ x, F T x ∂μ = T.card / (Fintype.card B : ℝ) := by
    rw [show F T = (T : Set B).indicator (1 : B → ℝ) from rfl,
      integral_indicator_one T.measurableSet, Measure.real_def]
    simp [μ, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  let mean (T : Finset B) := T.card / (Fintype.card B : ℝ)
  let bad (i : K × Finset B) : Set (C → B) := {h | b <
    |event (uniform M) (fun u ↦ h (enc i.1 u)) i.2 - mean i.2|}
  have hM : 0 < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have tail (i : K × Finset B) : P.real (bad i) ≤ 2 * exp (-2 * b ^ 2 * Fintype.card M) := by
    obtain ⟨k,T⟩ := i
    have hi : Function.Injective (enc k) := (show Function.LeftInverse (dec k) (enc k) from
      correct k).injective
    let U := univ.image (enc k)
    have hU : U.card = Fintype.card M := (card_image_of_injective univ hi).trans card_univ
    have H := measure_pi_le_abs_sum_sub_integral_le (μ := μ) (f := F T)
      (fun _ _ ↦ trivial) (a := 0) (b := 1) (fun y ↦ by
        by_cases h : y ∈ T <;> simp [F, h]) U (mul_nonneg hb.le hM.le)
    let big : Set (C → B) := {h | b * Fintype.card M ≤
      |∑ c ∈ U, (F T (h c) - ∫ y, F T y ∂μ)|}
    have sub : bad (k,T) ⊆ big := by
      intro h hbad
      change b < |event (uniform M) (fun u ↦ h (enc k u)) T - mean T| at hbad
      change _ ≤ |∑ c ∈ U, _|
      have hex : event (uniform M) (fun u ↦ h (enc k u)) T =
          (∑ u, F T (h (enc k u))) / Fintype.card M := by
        simp only [event, uniform, F, Set.indicator, Pi.one_apply, mem_coe, ← mul_sum,
          div_eq_inv_mul]
      rw [hex, div_sub' hM.ne', abs_div, abs_of_pos hM, lt_div_iff₀ hM] at hbad
      rw [show U = univ.image (enc k) from rfl, sum_image hi.injOn, hm, sum_sub_distrib]
      simpa [mean, mul_comm] using hbad.le
    have small : P (bad (k,T)) ≤ 2 * ENNReal.ofReal (exp (-2 * (b * Fintype.card M)^2 /
        (Fintype.card M * (1 - 0 : ℝ)^2))) := by
      refine (measure_mono sub).trans ?_; simpa only [P, big, hU] using H
    have ex : -2 * (b * Fintype.card M)^2 / (Fintype.card M * (1 - 0 : ℝ)^2) =
        -2 * b ^ 2 * Fintype.card M := by field_simp; ring
    rw [ex] at small
    simpa [Measure.real_def, ENNReal.toReal_mul, (exp_pos _).le] using
      ENNReal.toReal_mono (by finiteness) small
  have union := (measureReal_iUnion_fintype_le (μ := P) bad).trans (sum_le_sum fun i _ ↦ tail i)
  have hu : P.real (⋃ i, bad i) < 1 := union.trans_lt (by simpa [Nat.cast_pow] using budget)
  by_contra! hnone
  have hall : (⋃ i, bad i) = Set.univ := Set.eq_univ_of_forall fun h ↦ by
    obtain ⟨k,T,hbad⟩ := hnone h; exact Set.mem_iUnion.mpr ⟨(k,T), hbad⟩
  rw [hall, probReal_univ] at hu; exact hu.false

private lemma threshold {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (m : ℕ)
    (h : logb 2 x + 2 * logb 2 (1 / b) ≤ m) : x ≤ b ^ 2 * 2 ^ m := by
  rw [two_mul, ← add_assoc] at h
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hne : (2 : ℝ) ≠ 1 := by norm_num
  have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rw [Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_logb hpos hne hx,
    Real.rpow_logb hpos hne (one_div_pos.mpr hb), Real.rpow_natCast] at H
  field_simp at H; nlinarith

/-- **Bit lengths in the converse.** Let the key have $n$ bits and the message $m$ bits. A
correct one-time encryption with ciphertexts in a finite set and pairwise error $a$ yields a
deterministic extractor with error $a+b$ and any integer output length $r$ satisfying
$r+2\log_2(1/b)\le m$, provided $m\ge\log_2(n+1)+2\log_2(1/b)$ and $b>0$. The map is chosen
once, independently of the law of the key. In particular the output length can be rounded
down, not up.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10(2a–b), p. 208, asks for output $m-2\log_2(1/b)-O(1)$ with error $2b$ when
$m\ge\log_2 n+2\log_2(1/b)+O(1)$. D. Bosley and Y. Dodis, *Does privacy require true randomness?*,
Theory of Cryptography (TCC 2007), LNCS 4392, Springer, 2007, pp. 1–20, numbered as in the authors'
version of November 28, 2006, Theorem 1(a) (not read; unverified). No efficient algorithm is
asserted. -/
theorem bit_converse [Finite C] [DecidableEq C] (n m r : ℕ) (sources : Set (Law (Fin n → Bool)))
    (enc : (Fin n → Bool) → (Fin m → Bool) → C) (dec : (Fin n → Bool) → C → (Fin m → Bool))
    (correct : ∀ k u, dec k (enc k u) = u) {a b : ℝ} (hb : 0 < b) (hs : Secret sources enc a)
    (hn : logb 2 (n + 1) + 2 * logb 2 (1 / b) ≤ m) (hr : r + 2 * logb 2 (1 / b) ≤ m) :
    ∃ ext : (Fin n → Bool) → (Fin r → Bool), Extracts sources ext (a + b) := by
  have h1 := threshold hb (by positivity : (0 : ℝ) < n + 1) m hn
  have hlog : logb 2 ((2 : ℝ) ^ r) = r := by
    rw [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have h2 := threshold hb (by positivity : (0 : ℝ) < 2 ^ r) m (hlog ▸ hr)
  have hc : (2 : ℝ)^n * 2 ^ (2 ^ r : ℕ) * (2 * exp (-2 * b ^ 2 * 2 ^ m)) < 1 := by
    let j := n + 2 ^ r + 1
    have he : (2 : ℝ)^n * 2 ^ (2 ^ r : ℕ) * 2 = exp (j * log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [j, pow_add]
    rw [← mul_assoc, he, ← Real.exp_add, Real.exp_lt_one_iff]
    have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    have hj : 0 < (j : ℝ) := by dsimp [j]; positivity
    have hlt : j * log 2 < (j : ℝ) := by nlinarith [mul_pos hj (by linarith : 0 < 1 - log 2)]
    dsimp [j] at hlt ⊢; push_cast at hlt ⊢; linarith
  obtain ⟨color,hc'⟩ := common_coloring (B := Fin r → Bool) enc dec correct hb (by simpa using hc)
  exact ⟨_, fixed_message sources enc color (fun _ ↦ false) hs hc'⟩

/-- **Discrete event criterion for total variation.** For normalized atom laws on a shared
finite output alphabet, the half-$L^1$ distance is at most $e$ precisely when every event
discrepancy is at most $e$. The set of outputs with positive mass difference attains the bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.1(1), p. 202, asks for the bounded-test and half-$L^1$ identity. Here the event
formulation used for Problem 6.10, p. 208, is linked to total variation. -/
theorem event_iff [Fintype B] [DecidableEq B] (p q : Law B) (e : ℝ) :
    (∀ T, |event p id T - event q id T| ≤ e) ↔ tvDist p.mass q.mass ≤ e := by
  have positive (u v : Law B) : tvDist u.mass v.mass = ∑ y, max (u.mass y - v.mass y) 0 := by
    have h y : |u.mass y - v.mass y| =
        2 * max (u.mass y - v.mass y) 0 - (u.mass y - v.mass y) := by
      rcases le_total (u.mass y - v.mass y) 0 with hh | hh <;>
        simp [abs_of_nonpos, abs_of_nonneg, *]
      ring
    rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [h]; rw [sum_sub_distrib, ← mul_sum,
      sum_sub_distrib, u.total, v.total]; ring
  have gap (u v : Law B) T : event u id T - event v id T =
      ∑ y, (if y ∈ T then u.mass y - v.mass y else 0) := by
    simp only [event, id_eq, ← sum_sub_distrib, mul_ite, mul_one, mul_zero]
    exact sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  have hb (u v : Law B) T : event u id T - event v id T ≤ tvDist u.mass v.mass := by
    rw [gap, positive]; apply sum_le_sum; intro y _; split_ifs <;> simp
  constructor
  · intro h
    have he := le_trans (le_abs_self _) (h (univ.filter fun y ↦ q.mass y < p.mass y))
    rw [gap] at he; rw [positive]; convert he using 1
    apply sum_congr rfl; intro y _; simp only [mem_filter, mem_univ, true_and]
    split_ifs with hy
    · exact max_eq_left (sub_nonneg.mpr hy.le)
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))
  · intro h T; apply abs_le.mpr
    constructor
    · linarith [hb q p T, tvDist_comm p.mass q.mass]
    · exact (hb p q T).trans h

end MathlibExt.InformationTheory.KeySourceExtraction
