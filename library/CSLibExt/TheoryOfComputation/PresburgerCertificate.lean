/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBoundDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PneqEXP
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
import CSLibExt.TheoryOfComputation.PresburgerCertificate.Internal.Device
import CSLibExt.TheoryOfComputation.PresburgerLowerBound
import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.SelfReference

/-!
# Certificates for truth in Presburger arithmetic are doubly exponentially long

`presburger_certificate_length`: suppose that the truth of sentences of Presburger arithmetic can be
certified, and that certificates are checked in polynomial time. Then, for some `c > 0` that does
not depend on the kind of certificate and for every large `n`, some true sentence of length `n` has
only certificates of more than `2 ^ 2 ^ (c * n)` letters.

This is the form for certificates of the lower bound for nondeterministic machines in
`FischerRabinWanted.fischer_rabin_presburger`, and the proof follows the proof of that theorem: a
sentence says that no accepting run for its own code is recorded within the bound of `runF`. The
register device (`Internal.Device`) guesses a certificate and runs a one-tape machine over any
finite alphabet, so that no nondeterministic machine over `{0, 1}` has to be built.

The lower bound is due to Fischer and Rabin, whose paper the docstring of the theorem cites.

This formalisation makes no claim of independence or priority.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerCertificate

open Internal Cslib.Logic.FischerRabinWanted
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open PresburgerLowerBound.Internal PresburgerLowerBound.Internal.Fm
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/- The number `2 ^ (κ / 2)` stays small compared to `2 ^ κ` when a linear function of `κ` is added
and the sum is multiplied by a constant. -/
private theorem exists_growth (e C a : ℕ) :
    ∃ N, ∀ κ ≥ N, e * (2 ^ (κ / 2) + C * (κ + 1) + a) ≤ 2 ^ κ := by
  refine ⟨4 * (e * (1 + 4 * C + a)), fun κ hκ => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = κ / 4 := ⟨_, rfl⟩
  have h1 : 2 ^ (κ / 2) * 2 ^ (κ / 2) ≤ 2 ^ κ := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : y + 1 ≤ 2 ^ (κ / 2) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : e * (1 + 4 * C + a) ≤ y := by omega
  have h4 : κ + 1 ≤ 4 * (y + 1) := by omega
  generalize 2 ^ (κ / 2) = X at h1 h2 ⊢
  have h5 : X + C * (κ + 1) + a ≤ (1 + 4 * C + a) * X := by
    have h6 : C * (κ + 1) ≤ C * (4 * X) := Nat.mul_le_mul_left _ (by omega)
    have h7 : a * 1 ≤ a * X := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  calc e * (X + C * (κ + 1) + a) ≤ e * ((1 + 4 * C + a) * X) := Nat.mul_le_mul_left _ h5
    _ = e * (1 + 4 * C + a) * X := (Nat.mul_assoc ..).symm
    _ ≤ X * X := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 ^ κ := h1

/- The running time on a certificate of length `m` for a word of length `n`, together with the
bound for the loading phase, is small compared to `2 ^ 2 ^ κ`. -/
private theorem time_le {p : Polynomial ℕ} {a e S C n m κ : ℕ}
    (hp : ∀ j, p.eval j ≤ (j + a) ^ e) (hn : n < C * (κ + 1)) (hm : m ≤ 2 ^ 2 ^ (κ / 2))
    (hg : (e + 1) * (2 ^ (κ / 2) + C * (κ + 1) + (a + S + 20)) ≤ 2 ^ κ)
    (hκ : 4 * n + 10 ≤ 2 ^ κ) :
    3 * (8 ^ (n + 1) + 3 * n + 4 * m + 3 * p.eval (2 * m + 1 + n) + S + 14 + 1) ≤
      2 ^ 2 ^ (κ + 1) := by
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (κ / 2) := ⟨_, rfl⟩
  rw [← hX] at hm hg
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * m + 1 + n + a + S + 14 := ⟨_, rfl⟩
  have h1 : Q ≤ 2 ^ (X + n + a + S + 15) := by
    have h2 : n + a + S + 15 ≤ 2 ^ (n + a + S + 14) := Nat.lt_two_pow_self
    have h3 : 2 ^ (X + n + a + S + 15) = 2 * (2 ^ X * 2 ^ (n + a + S + 14)) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have h4 : 1 ≤ 2 ^ X := Nat.one_le_two_pow
    rw [h3, hQ]
    generalize 2 ^ (n + a + S + 14) = Y at h2 ⊢
    generalize 2 ^ X = Z at hm h4 ⊢
    nlinarith
  have h2 : p.eval (2 * m + 1 + n) ≤ Q ^ e :=
    (hp _).trans (Nat.pow_le_pow_left (by omega) e)
  have h3 : 1 ≤ Q := by omega
  have h4 : 3 * n + 4 * m + 3 * p.eval (2 * m + 1 + n) + S + 14 ≤ 8 * Q ^ (e + 1) := by
    have h5 : Q ≤ Q ^ (e + 1) := Nat.le_self_pow (by omega) Q
    have h6 : Q ^ e ≤ Q ^ (e + 1) := Nat.pow_le_pow_right h3 (by omega)
    omega
  have h5 : 8 * Q ^ (e + 1) ≤ 2 ^ 2 ^ κ := by
    calc 8 * Q ^ (e + 1) ≤ 2 ^ 3 * (2 ^ (X + n + a + S + 15)) ^ (e + 1) :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 _)
      _ = 2 ^ (3 + (X + n + a + S + 15) * (e + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ 2 ^ κ := by
          refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ hg)
          have h6 : (e + 1) * (X + n + a + S + 15) + (e + 1) * 5 ≤
              (e + 1) * (X + C * (κ + 1) + (a + S + 20)) := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_comm (X + n + a + S + 15)]
          omega
  have h6 : 8 ^ (n + 1) * 16 ≤ 2 ^ 2 ^ κ := by
    rw [show 8 = 2 ^ 3 from rfl, show 16 = 2 ^ 4 from rfl, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 2 ^ 10 ≤ 2 ^ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ 2 κ, pow_mul]
  generalize 2 ^ 2 ^ κ = P at h5 h6 h7 ⊢
  generalize 8 ^ (n + 1) = R at h6 ⊢
  nlinarith

/-- **Certificates for Presburger arithmetic are doubly exponentially long.** There is a real
constant `c > 0` with the following property. Let `V` be a test on pairs of binary words that is
computable in polynomial time (`IsPolyTime`), and suppose that a word `w` is the code of a sentence
in `PATheory` if and only if `V (w, y)` holds for some word `y`. Then there is an `n₀` such that for
every `n > n₀` some sentence `φ ∈ PATheory` has length `n` and every word `y` for which
`V (encodeSentence φ, y)` holds has more than `2 ^ (2 ^ (c * n))` letters.

This is the form for certificates of the lower bound of Fischer and Rabin for nondeterministic
algorithms.

Source: M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger
arithmetic", MIT Project MAC Technical Memorandum 43, 1974, also in Complexity of Computation,
SIAM-AMS Proceedings 7:27–41, 1974, Section 1, Theorem 1 and the remark after it on
nondeterministic algorithms;
transcription at https://en.wikisource.org/wiki/Index:Super-exponential_Complexity_of_Presburger_Arithmetic_by_Fischer_and_Rabin_(1974)_-_MIT-LCS-TM-043.pdf -/
theorem presburger_certificate_length : ∃ c : ℝ, 0 < c ∧
    ∀ V : List Bool × List Bool → Bool, IsPolyTime V →
      (∀ w, (∃ y, V (w, y) = true) ↔ w ∈ PACodes) →
      ∃ n₀, ∀ n > n₀, ∃ φ : FRLang.Sentence, sentenceLength φ = n ∧ φ ∈ PATheory ∧
        ∀ y, V (encodeSentence φ, y) = true → (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < y.length := by
  obtain ⟨A, hA⟩ := len_runF
  choose pre hpre hself using fun r => exists_self_reference (Nat.le_add_right 105 r)
  obtain ⟨G, hG⟩ : ∃ G, G = (blk false).length + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (G * A) + 1 := ⟨_, rfl⟩
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (4 * C), by positivity, fun V hV hVs => ?_⟩
  -- a machine that decides whether a word consists of a certificate and a code
  obtain ⟨M, p, hM⟩ := MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.exists_code_of_mem_singleTapeP
    (Cslib.Complexity.P_subset_singleTapeP
      (show (fun x => V (afterFrame x, firstFrame x)) ∈ MetaMathlibExt.ComplexityTheory.P from
        (PolyTime.pair polyAfterFrame polyFirstFrame).comp hV))
  obtain ⟨S, hS⟩ := exists_bounds M
  obtain ⟨a, e, -, hp⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow p
  obtain ⟨N, hN⟩ := exists_growth (e + 1) C (a + S + 20)
  choose B hB using fun r => hA (certRules M blk (pre r)) (certFinals M)
  obtain ⟨n₀, hn₀⟩ := exists_parameters A G start.length (2 ^ N + 10) (by omega) B
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨κ, r, j, hκ, hnκ, hgrow, hnr⟩ := hn₀ n hn
  rw [← hC] at hnκ
  have hNκ : N ≤ κ := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  have h2N := Nat.one_le_two_pow (n := N)
  have hκ3 : 3 < κ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  -- `θ` says that no accepting run for the word that the device loads is recorded within the bound
  -- of `runF`; `φ` says this of its own code
  obtain ⟨u, hu, hpad⟩ := exists_pad (Nat.le_add_right 105 j)
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ :=
    hpad (neg (runF (κ + 3) (certRules M blk (pre r)) (certFinals M)))
  obtain ⟨φ, hφ, e', hφe⟩ :=
    hself r θ ((hθ3 1).2 ((scoped_neg _ _).2 (scoped_runF _ _ _)))
  rw [hθ2, holds_neg] at hφe
  have hlen : (input blk (pre r) θ.enc).length = n := by
    have h1 := len_neg (runF (κ + 3) (certRules M blk (pre r)) (certFinals M))
    rw [hB r, len] at h1
    have h2 : θ.enc.length = 105 + j + 4 + (A * (κ + 3) + B r) := by
      rw [hθ1, List.length_append, hu, h1]
      omega
    have h3 : (θ.enc.flatMap blk).length = θ.enc.length * (blk false).length := by
      simp only [List.length_flatMap, length_blk, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [input, List.length_append, List.length_append, h3, hpre, h2, hnr, hG]
    ring
  have hV' : ∀ y w, V (afterFrame (delimit y ++ w), firstFrame (delimit y ++ w)) = V (w, y) :=
    fun y w => by rw [firstFrame_delimit, afterFrame_delimit]
  have htrue : φ ∈ PATheory := by
    by_contra h1
    obtain ⟨y, hy⟩ := exists_certificate_of_holds hM (not_not.1 (mt hφe.2 h1))
    rw [hV'] at hy
    obtain ⟨φ', h4, h5⟩ := (hVs _).1 ⟨y, hy⟩
    exact h1 (encodeSentence_injective (h4.trans hφ.symm) ▸ h5)
  refine ⟨φ, by rw [sentenceLength, hφ, hlen], htrue, fun y hy => ?_⟩
  by_contra hlt
  have hm : y.length ≤ 2 ^ 2 ^ (κ / 2) := by
    have h1 : 1 / (4 * (C : ℝ)) * n ≤ ((κ / 2 : ℕ) : ℝ) := by
      have h2 : (n : ℝ) < C * (κ + 1) := by exact_mod_cast hnκ
      have h3 : (κ : ℝ) ≤ 2 * ((κ / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : κ ≤ 2 * (κ / 2) + 1)
      have h4 : (3 : ℝ) < κ := by exact_mod_cast hκ3
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : (y.length : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((κ / 2 : ℕ) : ℝ)) :=
      (not_lt.1 hlt).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow_of_exponent_le one_le_two h1))
    have h3 : (2 : ℝ) ^ ((2 : ℝ) ^ ((κ / 2 : ℕ) : ℝ)) = ((2 ^ 2 ^ (κ / 2) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Real.rpow_natCast 2 (2 ^ (κ / 2))
    rw [h3] at h2
    exact_mod_cast h2
  refine hφe.1 htrue ?_
  rw [hφ] at hy
  exact holds_of_certificate hM hS hlen ((hV' _ _).trans hy)
    (nth_prime_le_bd (k := κ + 1) (by omega)
      (time_le hp hnκ hm (hN κ hNκ) (by omega)))

end Cslib.Logic.PresburgerCertificate
