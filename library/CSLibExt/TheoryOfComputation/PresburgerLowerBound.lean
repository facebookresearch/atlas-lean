/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Multiplication
public import CSLibExt.TheoryOfComputation.PresburgerLowerBoundDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.SelfReference
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# The Fischer–Rabin lower bound for Presburger arithmetic

This module proves `fischer_rabin_presburger`: for some `c > 0`, every one-tape Turing machine that
decides Presburger arithmetic, deterministic or nondeterministic, needs more than `2 ^ 2 ^ (c * n)`
steps on some sentence of length `n`, for every large `n`. The definitions of the statement are in
`PresburgerLowerBoundDefs`. The proof is derived here and uses the following modules.

* `Internal.Syntax`: raw formulas, their codes and their meaning.
* `Internal.Multiplication`: short formulas for products with a bounded first factor, for remainders
  and for primality.
* `Internal.Runs`: short formulas about the runs of a register device.
* `Internal.Device`: a register device that writes a word on a tape and simulates a Turing machine
  on it.
* `Internal.SelfReference`: sentences that refer to their own code.
-/

@[expose] public section

namespace Cslib.Logic.FischerRabinWanted

open PresburgerLowerBound.Internal PresburgerLowerBound.Internal.Fm

/-- If `1 ≤ k` and `3 * (j + 1) ≤ 2 ^ 2 ^ k`, then the `j`-th prime, counted from zero, is at most
`bd (k + 2)`. -/
theorem nth_prime_le_bd {k j : ℕ} (hk : 1 ≤ k) (hj : 3 * (j + 1) ≤ 2 ^ 2 ^ k) :
    Nat.nth Nat.Prime j ≤ bd (k + 2) := by
  generalize hm : 2 ^ 2 ^ k = m at hj
  have h4 : 4 ≤ m := by
    rw [← hm]
    calc 4 = 2 ^ 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hN : m ^ 2 ≤ bd (k + 2) := by
    refine le_trans (le_of_eq ?_) (two_pow_two_pow_le_bd (k + 1))
    rw [← hm, ← pow_mul, ← pow_succ]
  refine le_trans (Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count ?_)) hN
  change j < Nat.primeCounting (m ^ 2)
  have h1 := Chebyshev.psi_ge_of_seven_le (n := m ^ 2) (by nlinarith)
  have h2 := Chebyshev.psi_le_primeCounting_mul_log (m ^ 2)
  have hm0 : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have h3 : Real.log ((m ^ 2 : ℕ) : ℝ) ≤ 2 * m := by
    rw [Nat.cast_pow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)
    push_cast
    linarith
  have h5 := Real.log_two_gt_d9
  generalize Nat.primeCounting (m ^ 2) = q at h2
  have h6 : (m : ℝ) ^ 2 * Real.log 2 ≤ q * (2 * m) := by
    have h7 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg q)))
    simpa using h7
  have h8 : (m : ℝ) * Real.log 2 ≤ 2 * q := by
    have : (m : ℝ) * (m * Real.log 2) ≤ m * (2 * q) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h9 : (m : ℝ) ≤ 3 * q := by nlinarith
  have h10 : m ≤ 3 * q := by exact_mod_cast h9
  omega

private theorem sq_le_two_pow {x : ℕ} (hx : 4 ≤ x) : x ^ 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih => rw [pow_succ 2]; nlinarith

/-- An exponential of a linear function outgrows every linear function. -/
private theorem exists_linear_le (C a b : ℕ) (hC : 0 < C) :
    ∃ N, ∀ n ≥ N, a * n + b ≤ 2 ^ (n / C) := by
  refine ⟨C * (a * C + a * C + b + 4), fun n hn => ?_⟩
  have h1 : a * C + a * C + b + 4 ≤ n / C := (Nat.le_div_iff_mul_le hC).2 (by linarith)
  have h2 : n < C * (n / C + 1) := by
    have := Nat.div_add_mod n C
    have := Nat.mod_lt n hC
    rw [Nat.mul_add]
    omega
  refine le_trans ?_ (sq_le_two_pow (x := n / C) (by omega))
  generalize n / C = x at h1 h2
  have h3 : a * n ≤ a * (C * (x + 1)) := Nat.mul_le_mul_left _ h2.le
  have h4 : (a * C + a * C + b + 4) * x ≤ x * x := Nat.mul_le_mul_right _ h1
  nlinarith [Nat.zero_le (a * C * x), Nat.zero_le (b * x)]

/- The parameters for a large length `n`: `2 ^ 2 ^ κ` will bound the number of steps, and `105 + r`
and `105 + j` are the lengths of two paddings that make a sentence exactly `n` bits long. -/
/-- For all natural numbers `A`, `G > 0`, `s` and `b` and every function `B`, each sufficiently large
`n` equals `105 + r + s + G * (105 + j + 4 + (A * (κ + 3) + B r))` for some `κ ≥ 1`, `r` and `j`
with `n < (2 * (G * A) + 1) * (κ + 1)` and `4 * n + b ≤ 2 ^ κ`. -/
theorem exists_parameters (A G s b : ℕ) (hG : 0 < G) (B : ℕ → ℕ) :
    ∃ n₀, ∀ n > n₀, ∃ κ r j, 1 ≤ κ ∧ n < (2 * (G * A) + 1) * (κ + 1) ∧ 4 * n + b ≤ 2 ^ κ ∧
      n = 105 + r + s + G * (105 + j + 4 + (A * (κ + 3) + B r)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (G * A) + 1 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', ∀ r < G, B r ≤ B' :=
    ⟨(Finset.range G).sup B, fun r hr => Finset.le_sup (Finset.mem_range.2 hr)⟩
  obtain ⟨n₁, hn₁⟩ := exists_linear_le C 4 b (by omega)
  refine ⟨n₁ + 2 * (G * (3 * A + B' + 109) + 105 + s + G) + C, fun n hn => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = n / C := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (n - 105 - s) % G := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n - 105 - s) / G := ⟨_, rfl⟩
  have hrG : r < G := hr ▸ Nat.mod_lt _ hG
  have hnm : n = 105 + r + s + G * m := by
    have := Nat.div_add_mod (n - 105 - s) G
    rw [← hr, ← hm] at this
    omega
  have hj : A * (κ + 3) + B r + 109 ≤ m := by
    have h1 : 2 * (G * A) * κ ≤ n := by
      refine le_trans ?_ (Nat.mul_div_le n C)
      rw [← hκ, hC]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * (G * (A * (κ + 3) + B' + 109)) =
      2 * (G * A) * κ + 2 * (G * (3 * A + B' + 109)) := by ring
    have h3 : A * (κ + 3) + B' + 109 ≤ m := Nat.le_of_mul_le_mul_left (by omega) hG
    have := hB' r hrG
    omega
  refine ⟨κ, r, m - (109 + (A * (κ + 3) + B r)), ?_, ?_, hκ ▸ hn₁ n (by omega), ?_⟩
  · rw [hκ]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  · have := Nat.div_add_mod n C
    have := Nat.mod_lt n (by omega : 0 < C)
    rw [← hC, Nat.mul_add, hκ]
    omega
  · rw [show 105 + (m - (109 + (A * (κ + 3) + B r))) + 4 + (A * (κ + 3) + B r) = m by omega]
    exact hnm

/-- The nondeterministic case of the lower bound. -/
private theorem exists_nd_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ M : FRNTM, NdDecides M → ∃ n₀, ∀ n > n₀, ∃ φ : FRLang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        NdNeedsMoreThan M φ k ∧ (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (k : ℝ) := by
  obtain ⟨A, hA⟩ := len_runF
  choose pre hpre hself using fun r => exists_self_reference (Nat.le_add_right 105 r)
  obtain ⟨G, hG⟩ : ∃ G, G = (blk false).length + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (G * A) + 1 := ⟨_, rfl⟩
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (2 * C), by positivity, fun M hM => ?_⟩
  choose B hB using fun r => hA (rules M blk (pre r)) (finals M)
  obtain ⟨n₀, hn₀⟩ := exists_parameters A G start.length (M.n + 10) (by omega) B
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨κ, r, j, hκ, hnκ, hgrow, hnr⟩ := hn₀ n hn
  rw [← hC] at hnκ
  -- `θ` says that `M` does not accept the word loaded by the device; `φ` applies it to its own code
  obtain ⟨u, hu, hpad⟩ := exists_pad (Nat.le_add_right 105 j)
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ := hpad (neg (runF (κ + 3) (rules M blk (pre r)) (finals M)))
  obtain ⟨φ, hφ, e, hφe⟩ :=
    hself r θ ((hθ3 1).2 ((scoped_neg _ _).2 (scoped_runF _ _ _)))
  rw [hθ2, holds_neg] at hφe
  have hlen : (input blk (pre r) θ.enc).length = n := by
    have h1 := len_neg (runF (κ + 3) (rules M blk (pre r)) (finals M))
    rw [hB r, len] at h1
    have h2 : θ.enc.length = 105 + j + 4 + (A * (κ + 3) + B r) := by
      rw [hθ1, List.length_append, hu, h1]
      omega
    have h3 : (θ.enc.flatMap blk).length = θ.enc.length * (blk false).length := by
      simp only [List.length_flatMap, length_blk, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [input, List.length_append, List.length_append, h3, hpre, h2, hnr, hG]
    ring
  have htrue : φ ∈ PATheory := by
    by_contra h1
    obtain ⟨K, c, hc, h2, h3⟩ := accepts_of_holds (not_not.1 (mt hφe.2 h1))
    obtain ⟨φ', h4, h5⟩ := (hM _).1 ⟨K, c, hc, h2, h3⟩
    exact h1 (encodeSentence_injective (h4.trans hφ.symm) ▸ h5)
  refine ⟨φ, by rw [sentenceLength, hφ, hlen], 2 ^ 2 ^ κ, ⟨htrue, fun K hK c hc hs => ?_⟩, ?_⟩
  · refine Bool.eq_false_iff.2 fun ha => hφe.1 htrue ?_
    rw [hφ] at hc
    refine holds_of_accepts hc hs ha (nth_prime_le_bd (k := κ + 1) (by omega) ?_)
    rw [hlen, pow_succ 2 κ, pow_mul]
    generalize hP : 2 ^ 2 ^ κ = P at hK
    have h1 : 8 ^ (n + 1) + 3 * n + M.n + 6 ≤ P := by
      have h2 : 3 * n + M.n + 6 < 2 ^ (3 * n + M.n + 6) := Nat.lt_two_pow_self
      have h3 : 8 ^ (n + 1) ≤ 2 ^ (3 * n + M.n + 6) := by
        rw [show 8 = 2 ^ 3 from rfl, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (3 * n + M.n + 6 + 1) ≤ P := by
        rw [← hP]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h4
      omega
    have h2 : 12 ≤ P := by
      have := Nat.pow_le_pow_right (n := 8) (by norm_num) (by omega : 2 ≤ n + 1)
      omega
    nlinarith
  · have h1 : 1 / (2 * (C : ℝ)) * n < κ := by
      have h2 : (n : ℝ) < C * (κ + 1) := by exact_mod_cast hnκ
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc (2 : ℝ) ^ ((2 : ℝ) ^ (1 / (2 * (C : ℝ)) * n)) < (2 : ℝ) ^ ((2 : ℝ) ^ (κ : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two
            (Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1)
      _ = ((2 ^ 2 ^ κ : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Real.rpow_natCast 2 (2 ^ κ)

/-- A deterministic machine, regarded as a nondeterministic one. -/
private abbrev toND (M : FRDetTM) : FRNTM := ⟨M.n, fun q a => (M.tr q a).toList, M.accept⟩

private theorem ndStep_toND (M : FRDetTM) (c : FRCfg M.n) :
    ndStep (toND M) c = (detStep M c).toList := by
  simp only [ndStep, detStep, toND]
  cases M.tr c.state c.tape.head <;> rfl

private theorem ndRun_toND (M : FRDetTM) (k : ℕ) (c : FRCfg M.n) :
    ndRun (toND M) c k = (detRun M c k).toList := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [ndRun, detRun, ndStep_toND]
    cases detStep M c <;> simp [ih]

private theorem mem_ndRun_toND {M : FRDetTM} {k : ℕ} {c c' : FRCfg M.n} :
    c' ∈ ndRun (toND M) c k ↔ detRun M c k = some c' := by
  rw [ndRun_toND, Option.mem_toList]

private theorem eq_of_halt {M : FRDetTM} {k K : ℕ} {c c₁ c₂ : FRCfg M.n}
    (h1 : detRun M c k = some c₁) (h2 : detStep M c₁ = none) (h3 : detRun M c K = some c₂)
    (h4 : detStep M c₂ = none) : c₁ = c₂ := by
  induction k generalizing c K with
  | zero =>
    obtain rfl : c = c₁ := by simpa [detRun] using h1
    cases K with
    | zero => simpa [detRun] using h3
    | succ K => simp [detRun, h2] at h3
  | succ k ih =>
    cases hs : detStep M c with
    | none => simp [detRun, hs] at h1
    | some c' =>
      cases K with
      | zero =>
        obtain rfl : c = c₂ := by simpa [detRun] using h3
        simp [hs] at h4
      | succ K => exact ih (by simpa [detRun, hs] using h1) (by simpa [detRun, hs] using h3)

private theorem exists_running {M : FRDetTM} {T k : ℕ} {c c₁ : FRCfg M.n}
    (h1 : detRun M c k = some c₁) (hT : T < k) :
    ∃ c₂, detRun M c T = some c₂ ∧ (detStep M c₂).isSome := by
  induction T generalizing c k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨c, rfl, ?_⟩
      cases hs : detStep M c with
      | none => simp [detRun, hs] at h1
      | some c' => rfl
  | succ T ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases hs : detStep M c with
      | none => simp [detRun, hs] at h1
      | some c' =>
        obtain ⟨c₂, h2, h3⟩ := ih (c := c') (k := k) (by simpa [detRun, hs] using h1) (by omega)
        exact ⟨c₂, by simpa [detRun, hs] using h2, h3⟩

private theorem ndDecides_toND {M : FRDetTM} (hM : DetDecides M) : NdDecides (toND M) := by
  intro w
  obtain ⟨k, e, h1, h2, h3⟩ := hM w
  constructor
  · rintro ⟨K, e', h4, h5, h6⟩
    refine h3.1 ?_
    rw [ndStep_toND, Option.toList_eq_nil_iff] at h5
    rwa [eq_of_halt h1 h2 (mem_ndRun_toND.1 h4) h5]
  · intro hw
    exact ⟨k, e, mem_ndRun_toND.2 h1, by rw [ndStep_toND, h2]; rfl, h3.2 hw⟩

/-- **Fischer–Rabin lower bound for Presburger arithmetic.** Let `PATheory` be the set of
sentences in the first-order language with `+` and the constants `0`, `1` that hold in `ℕ`,
with sentences written in a fixed binary prefix code using innermost-first de Bruijn indices.
There is a constant `c > 0` such that every decision procedure for `PATheory` — every
deterministic program `M` with `DetDecides M` (halting with the correct accept/reject answer on
every binary input) and every nondeterministic program `M` with `NdDecides M` (accepting exactly
`PACodes`: an accepting halted computation exists iff the input codes a true sentence), for
single-tape Turing machines on `{0, 1}` (tape cells `Option Bool`, with `none` the blank) — has
a threshold `n₀` such that for every `n > n₀`, some sentence `φ` of binary length `n` needs more
than `2 ^ (2 ^ (c * n))` computation steps: in the deterministic case `DetNeedsMoreThan` (still
running after `k` steps) holds for some `k` above that bound, and in the nondeterministic case the
hard `φ` is true (`φ ∈ PATheory`) and `NdNeedsMoreThan` (no accepting halted computation within `k`
steps, so the shortest accepting computation exceeds `k`) holds for some `k` above that bound.
The cited result motivates this formulation; no comparison of encodings is asserted.
Source: M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger
arithmetic", MIT Project MAC Technical Memorandum 43, 1974, also in Complexity of Computation,
SIAM-AMS Proceedings 7:27–41, 1974, Section 1, Theorem 1 and the remark after it on
nondeterministic algorithms, and Section 2 on the model of algorithms;
transcription at https://en.wikisource.org/wiki/Index:Super-exponential_Complexity_of_Presburger_Arithmetic_by_Fischer_and_Rabin_(1974)_-_MIT-LCS-TM-043.pdf -/
theorem fischer_rabin_presburger : ∃ c : ℝ, 0 < c ∧
    (∀ M : FRDetTM, DetDecides M → ∃ n₀, ∀ n > n₀, ∃ φ : FRLang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        DetNeedsMoreThan M φ k ∧ (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (k : ℝ)) ∧
    (∀ M : FRNTM, NdDecides M → ∃ n₀, ∀ n > n₀, ∃ φ : FRLang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        NdNeedsMoreThan M φ k ∧ (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (k : ℝ)) := by
  obtain ⟨c, hc, h⟩ := exists_nd_lower_bound
  refine ⟨c, hc, fun M hM => ?_, h⟩
  obtain ⟨n₀, hn₀⟩ := h _ (ndDecides_toND hM)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨φ, h1, T, ⟨h2, h3⟩, h4⟩ := hn₀ n hn
  refine ⟨φ, h1, T, ?_, h4⟩
  obtain ⟨k, e, h5, h6, h7⟩ := hM (encodeSentence φ)
  refine exists_running h5 (Nat.lt_of_not_le fun h8 => ?_)
  have h9 := h3 k h8 e (mem_ndRun_toND.2 h5)
    (by rw [ndStep_toND, h6]; rfl)
  exact Bool.false_ne_true (h9.symm.trans (h7.2 ⟨φ, rfl, h2⟩))

end Cslib.Logic.FischerRabinWanted
