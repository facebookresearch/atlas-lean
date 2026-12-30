/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Good–Turing identities

Draw an independent sample `ω : Fin N → α` of size `N` from a distribution `p` on a finite set
`α` of species. This file defines the probability `sampleProb p ω` of the ordered sample, the
number `count ω a` of occurrences of the species `a`, the number `freqOfFreq ω r` of species seen
exactly `r` times, their total population frequency `massSeen p ω r`, and the expectation
`expect N p f` over samples of size `N`. It proves Good's exact identity for the missing mass,
`E[M₀(N)] = E[n₁(N + 1)] / (N + 1)` (`expect_missingMass`), and, for every `r`, the identity
`E[M_r(N)] = (r + 1) E[n_{r+1}(N + 1)] / (N + 1)` for the total population frequency `M_r` of the
species seen exactly `r` times (`expect_massSeen`). The second identity holds for every
real-valued `p`, with the same definitions (`expect_massSeen_eq_expect_freqOfFreq`).

## References

* I. J. Good, "The population frequencies of species and the estimation of population
  parameters", Biometrika 40 (1953) 237–264, doi:10.1093/biomet/40.3-4.237, eqs. 9 and 15.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.GoodTuringWanted

open Finset

/-- The probability `∏ⱼ p(ωⱼ)` of the ordered sample `ω` of size `N` drawn independently from the
species distribution `p`. -/
noncomputable def sampleProb {α : Type*} {N : ℕ} (p : α → ℝ) (ω : Fin N → α) : ℝ :=
  ∏ j, p (ω j)

/-- The number of times species `a` occurs in the sample `ω`. -/
def count {α : Type*} [DecidableEq α] {N : ℕ} (ω : Fin N → α) (a : α) : ℕ := #{j | ω j = a}

/-- `n_r`: the number of species seen exactly `r` times in the sample `ω`. -/
def freqOfFreq {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (ω : Fin N → α) (r : ℕ) : ℕ :=
  #{a | count ω a = r}

/-- The total population frequency `∑_{a : count a = r} p(a)` of the species seen exactly `r`
times in the sample `ω`; for `r = 0` this is the missing mass `M₀`. -/
noncomputable def massSeen {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (p : α → ℝ)
    (ω : Fin N → α) (r : ℕ) : ℝ :=
  ∑ a with count ω a = r, p a

/-- The expectation `∑_ω p(ω) f(ω)` of a function of a sample of size `N` drawn independently from
`p`. -/
noncomputable def expect {α : Type*} [Fintype α] (N : ℕ) (p : α → ℝ) (f : (Fin N → α) → ℝ) : ℝ :=
  ∑ ω : Fin N → α, sampleProb p ω * f ω

private theorem count_cons {α : Type*} [DecidableEq α] {N : ℕ}
    (b : α) (ω : Fin N → α) (a : α) :
    count (Fin.cons b ω) a = (if b = a then 1 else 0) + count ω a := by
  have hc {n : ℕ} (v : Fin n → α) :
      count v a = ∑ j, if v j = a then (1 : ℕ) else 0 := by
    simp [count]
  rw [hc, hc, Fin.sum_univ_succ]
  simp

private theorem sampleProb_cons {α : Type*} {N : ℕ} (p : α → ℝ)
    (b : α) (ω : Fin N → α) :
    sampleProb p (Fin.cons b ω) = p b * sampleProb p ω := by
  simp [sampleProb, Fin.prod_univ_succ]

private theorem sum_samples_succ {α : Type*} [Fintype α] (N : ℕ)
    (f : (Fin (N + 1) → α) → ℝ) :
    ∑ ω, f ω = ∑ b, ∑ ω : Fin N → α, f (Fin.cons b ω) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

private noncomputable def countWeight {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) (r : ℕ) : ℝ :=
  ∑ ω : Fin N → α, if count ω a = r then sampleProb p ω else 0

end WantedExt.Biology.StatisticalGenetics.GoodTuringWanted

namespace Domains.Biology.StatisticalGenetics.GoodTuring

open Finset WantedExt.Biology.StatisticalGenetics.GoodTuringWanted

/-- For a finite species type `α` with decidable equality, an arbitrary weight function
`p : α → ℝ`, a species `a : α` and natural numbers `N` and `r`, splitting off the first draw
of a sample of size `N + 1`: the weight of samples with exactly `r` occurrences of `a` is
`p a` times the weight of size-`N` samples `ω` with `1 + count ω a = r` (first draw `a`), plus
`∑_{b ≠ a} p b` times `countWeight N p a r` (first draw not `a`). -/
private theorem countWeight_succ_split {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) (r : ℕ) :
    countWeight (N + 1) p a r =
      p a * (∑ ω : Fin N → α, if 1 + count ω a = r then sampleProb p ω else 0) +
        (∑ b with b ≠ a, p b) * countWeight N p a r := by
  unfold countWeight
  rw [sum_samples_succ]
  simp_rw [count_cons, sampleProb_cons]
  have h (b : α) (ω : Fin N → α) :
      (if (if b = a then 1 else 0) + count ω a = r then p b * sampleProb p ω else 0) =
      (if b = a then p b else 0) * (if 1 + count ω a = r then sampleProb p ω else 0) +
      (if b ≠ a then p b else 0) * (if count ω a = r then sampleProb p ω else 0) := by
    by_cases hb : b = a <;> simp [hb]
  simp_rw [h, sum_add_distrib, ← mul_sum]
  rw [← sum_mul, ← sum_mul]
  simp [sum_filter]

/-- For a finite species type `α` with decidable equality, an arbitrary weight function
`p : α → ℝ`, an arbitrary function `g : α → ℝ` and natural numbers `N` and `r`, the
expectation of `∑ₐ [count ω a = r] · g a` over samples `ω` of size `N`, with sample weights
from `p`, is `∑ₐ g a * countWeight N p a r`. -/
private theorem expect_sum_count_eq {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (g : α → ℝ) (r : ℕ) :
    expect N p (fun ω => ∑ a, if count ω a = r then g a else 0) =
      ∑ a, g a * countWeight N p a r := by
  unfold expect countWeight
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro ω _
  by_cases h : count ω a = r <;> simp [h, mul_comm]

end Domains.Biology.StatisticalGenetics.GoodTuring

namespace WantedExt.Biology.StatisticalGenetics.GoodTuringWanted

open Finset Domains.Biology.StatisticalGenetics.GoodTuring

private theorem countWeight_zero_succ {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) :
    countWeight (N + 1) p a 0 = (∑ b with b ≠ a, p b) * countWeight N p a 0 := by
  simp [countWeight_succ_split]

private theorem countWeight_succ {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) (r : ℕ) :
    countWeight (N + 1) p a (r + 1) =
      p a * countWeight N p a r + (∑ b with b ≠ a, p b) * countWeight N p a (r + 1) := by
  rw [countWeight_succ_split]
  simp [countWeight, add_comm 1]

private theorem countWeight_zero {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) :
    countWeight N p a 0 = (∑ b with b ≠ a, p b) ^ N := by
  induction N with
  | zero => simp [countWeight, count, sampleProb]
  | succ N ih => rw [countWeight_zero_succ, ih, pow_succ']

private theorem countWeight_one {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) :
    countWeight (N + 1) p a 1 = (N + 1) * p a * (∑ b with b ≠ a, p b) ^ N := by
  induction N with
  | zero =>
    rw [countWeight_succ 0 p a 0]
    simp [countWeight, count, sampleProb]
  | succ N ih =>
    rw [countWeight_succ (N + 1) p a 0, countWeight_zero, ih]
    push_cast
    ring

private theorem expect_massSeen_zero {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) :
    expect N p (fun ω => massSeen p ω 0) =
      ∑ a, p a * (∑ b with b ≠ a, p b) ^ N := by
  simp [massSeen, sum_filter, expect_sum_count_eq, countWeight_zero]

private theorem expect_freqOfFreq_one {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) :
    expect (N + 1) p (fun ω => (freqOfFreq ω 1 : ℝ)) =
      (N + 1) * ∑ a, p a * (∑ b with b ≠ a, p b) ^ N := by
  simp_rw [freqOfFreq, card_filter]
  push_cast
  rw [expect_sum_count_eq, mul_sum]
  simp_rw [countWeight_one, one_mul, mul_assoc]

/-- **The Good–Turing identity for the missing mass** (Good 1953, eq. 15 with `r = 0`, in
total-mass form; its approximation is eq. 9): let `p : α → ℝ` be any real weight function on a
finite set of species (no nonnegativity or unit-sum assumption is needed for this algebraic
identity) and `N` a sample size. Then the weighted sum of `massSeen p ω 0` over samples of size `N`
equals the weighted sum of `freqOfFreq ω 1` over samples of size `N + 1`, divided by `N + 1`; when
`p` is a probability distribution, this is the identity `E[M₀(N)] = E[n₁(N + 1)] / (N + 1)`.

Source: Good (1953), eqs. 15 and 9. -/
public theorem expect_missingMass {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (N : ℕ) :
    expect N p (fun ω => massSeen p ω 0) =
      expect (N + 1) p (fun ω => (freqOfFreq ω 1 : ℝ)) / (N + 1)
    := by
  rw [expect_massSeen_zero, expect_freqOfFreq_one]
  have hN : (N + 1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  exact (mul_div_cancel_left₀ _ hN).symm

-- `r + 1` times the weight of the size-`(N + 1)` samples with exactly `r + 1` occurrences of `a`
-- is `N + 1` times `p a` times the weight of the size-`N` samples with exactly `r` occurrences.
private theorem succ_mul_countWeight_succ {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (a : α) (r : ℕ) :
    (r + 1 : ℝ) * countWeight (N + 1) p a (r + 1) = (N + 1) * (p a * countWeight N p a r) := by
  induction N generalizing r with
  | zero =>
    have h0 (k : ℕ) : countWeight 0 p a (k + 1) = 0 := by simp [countWeight, count]
    rw [countWeight_succ, h0]
    cases r with
    | zero => simp
    | succ r => simp [h0]
  | succ N ih =>
    cases r with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul]
      rw [countWeight_one, countWeight_zero]
      ring
    | succ r =>
      have hX := countWeight_succ N p a r
      have h1 := ih r
      have h2 := ih (r + 1)
      rw [countWeight_succ (N + 1) p a (r + 1)]
      push_cast at h2 ⊢
      linear_combination p a * h1 + (∑ b with b ≠ a, p b) * h2 - ((N : ℝ) + 1) * p a * hX

/-- **Good–Turing identity for species seen $r$ times, with arbitrary real weights.** Let
$\alpha$ be a finite set of species, $p : \alpha \to \mathbb{R}$ any function (its values need
not be nonnegative or sum to $1$), and $N$ and $r$ natural numbers. Write $\alpha^n$ for the set
of sequences $\omega = (\omega_1, \dots, \omega_n)$ of $n$ species. Give such a sequence the
weight $w(\omega) = p(\omega_1) \cdots p(\omega_n)$, which is $1$ when $n = 0$, and for each
species $a$ let $c_a(\omega)$ be the number of indices $j$ with $\omega_j = a$. Then

$$
\sum_{\omega \in \alpha^N} w(\omega) \sum_{a :\, c_a(\omega) = r} p(a)
= \frac{r + 1}{N + 1} \sum_{\omega \in \alpha^{N + 1}} w(\omega) \, \#\{a : c_a(\omega) = r + 1\}.
$$

Source: derived here. -/
public theorem expect_massSeen_eq_expect_freqOfFreq {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (N r : ℕ) :
    expect N p (fun ω => massSeen p ω r) =
      (r + 1) * expect (N + 1) p (fun ω => (freqOfFreq ω (r + 1) : ℝ)) / (N + 1) := by
  have hL : expect N p (fun ω => massSeen p ω r) = ∑ a, p a * countWeight N p a r := by
    simp [massSeen, sum_filter, expect_sum_count_eq]
  have hR : expect (N + 1) p (fun ω => (freqOfFreq ω (r + 1) : ℝ)) =
      ∑ a, countWeight (N + 1) p a (r + 1) := by
    simp_rw [freqOfFreq, card_filter]
    push_cast
    rw [expect_sum_count_eq]
    simp_rw [one_mul]
  have hN : (N + 1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [hL, hR, mul_sum, eq_div_iff hN, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [succ_mul_countWeight_succ]
  ring

-- The hypotheses `hp` and `hp₁` belong to the statement and are kept, but the proof does not use
-- them: the identity holds for every real-valued `p` (`expect_massSeen_eq_expect_freqOfFreq`).
-- The unused-variables linter is off for this reason.
set_option linter.unusedVariables false in
/-- **The Good–Turing identity for species seen `r` times** (Good 1953, eq. 15 multiplied by
eq. 11, in total-mass form; its approximation is eq. 6): let `p` be a probability distribution
on a finite set of species (every `p(a) ≥ 0`, `∑ p(a) = 1`), `N` a sample size and `r` a natural
number. Then the expected total probability of the species seen exactly `r` times in a sample of
size `N` equals `(r + 1) E[n_{r+1}(N + 1)] / (N + 1)`.

Source: Good (1953), eqs. 15, 11 and 6. -/
@[nolint unusedArguments]
public theorem expect_massSeen {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1) (N r : ℕ) :
    expect N p (fun ω => massSeen p ω r) =
      (r + 1) * expect (N + 1) p (fun ω => (freqOfFreq ω (r + 1) : ℝ)) / (N + 1) :=
  expect_massSeen_eq_expect_freqOfFreq p N r

end WantedExt.Biology.StatisticalGenetics.GoodTuringWanted
