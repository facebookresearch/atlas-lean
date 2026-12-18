/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Reliability of concatenated hard-decision decoding

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§§15.1–15.2, Algorithm 15.1.1, pp. 305–306; §15.4, Theorem 15.4.1(c), p. 308: GRS use
independent BSC block errors to bound hard-decoding failure. Here the finite reliability
implication extends to nonidentical independent block laws, without the theorem’s code
construction, rate or time conclusions. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.ConcatenatedChannelReliability

open Finset Real

variable {N m : ℕ} {M A Y : Type*}

/-- **Hard-decision decoding.** Given $N$ received blocks in $Y$, apply the inner decoder
$Y \to A$ separately to each block. Feed the resulting word of $N$ symbol estimates in $A$
to the outer decoder, whose output is a message in $M$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§15.1, Algorithm 15.1.1, p. 305: decode each received inner block, then apply the outer decoder.
Here the composition is defined for arbitrary received-block, symbol and message types. -/
def hardDecode (inner : Y → A) (outer : (Fin N → A) → M) (y : Fin N → Y) : M :=
  outer fun i ↦ inner (y i)

/-- **Reliability under independent block channels.** The outer encoder maps messages in $M$ to
words of $N$ symbols in $A$. For each position $i$ and sent symbol $a$, the nonnegative weights
$W_i(a,y)$ sum to one over the finite set $Y$ of received blocks. Conditional on the message,
these blocks are independent. Assume that the inner decoder $Y \to A$ has error probability
at most $\gamma/2$ for every $i,a$, with $\gamma \ge 0$. Assume the outer decoder returns the
sent message whenever the number of wrong symbol estimates is at most $\gamma N$. Then for
each message the probability of a wrong final decision is at most $\exp(-\gamma N/6)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§15.2, p. 306: for the BSC construction, per-block error ≤γ/2 and correction of ≤γN symbol
errors give failure ≤exp(−γN/6). Here this per-message estimate holds for independent, possibly
nonidentical finite block channels; it bounds failure rather than making the two bad events
identical. -/
theorem hardDecode_failure_le [DecidableEq A] [DecidableEq M] [Fintype Y]
    (enc : M → Fin N → A) (inner : Y → A) (outer : (Fin N → A) → M) (W : Fin N → A → Y → ℝ)
    (hW : ∀ i a y, 0 ≤ W i a y) (hsum : ∀ i a, ∑ y, W i a y = 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (herr : ∀ i a, (∑ y ∈ univ.filter (fun y ↦ inner y ≠ a), W i a y) ≤ γ / 2)
    (hcorr : ∀ msg v, (hammingDist v (enc msg) : ℝ) ≤ γ * N → outer v = msg) (msg : M) :
    (∑ y ∈ univ.filter (fun y ↦ hardDecode inner outer y ≠ msg), ∏ i, W i (enc msg i) (y i)) ≤
      exp (-γ * N / 6) := by
  classical
  let P (i : Fin N) := W i (enc msg i)
  let Z (i : Fin N) (y : Y) : ℝ := if inner y ≠ enc msg i then 2 else 1
  have hZ i y : 0 ≤ Z i y := by
    dsimp [Z]
    split <;> norm_num
  -- Each wrong inner decision doubles the product. Its single-block mean is one plus the
  -- probability of that error.
  have hrow i : ∑ y, P i y * Z i y ≤ exp (γ / 2) := by
    have he y : P i y * Z i y = P i y + (if inner y ≠ enc msg i then P i y else 0) := by
      dsimp only [Z]
      split <;> ring
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter, show ∑ y, P i y = 1 from hsum ..]
    linarith only [herr i (enc msg i), add_one_le_exp (γ / 2)]
  have hmgf : ∑ y : Fin N → Y, ∏ i, (P i (y i) * Z i (y i)) ≤ exp (N * (γ / 2)) := by
    rw [← Fintype.prod_sum (fun (i : Fin N) (b : Y) ↦ P i b * Z i b)]
    calc
      _ ≤ ∏ _ : Fin N, exp (γ / 2) :=
        prod_le_prod₀ (fun i _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hW ..) (hZ i y))
          (fun i _ ↦ hrow i)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, exp_nat_mul]
  let bad := univ.filter fun y ↦ hardDecode inner outer y ≠ msg
  have htail (y : Fin N → Y) (hy : y ∈ bad) : exp (log 2 * (γ * N)) ≤ ∏ i, Z i (y i) := by
    have hh : γ * N < (hammingDist (fun i ↦ inner (y i)) (enc msg) : ℝ) :=
      lt_of_not_ge fun h ↦ (mem_filter.mp hy).2 (hcorr msg _ h)
    have he : ∏ i, Z i (y i) = (2 : ℝ) ^ hammingDist (fun i ↦ inner (y i)) (enc msg) := by
      simp [Z, prod_ite, hammingDist]
    rw [he]
    calc
      _ ≤ exp ((hammingDist (fun i ↦ inner (y i)) (enc msg) : ℝ) * log 2) := by
        apply exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_right hh.le (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      _ = _ := by rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  have htotal : (∑ y ∈ bad, ∏ i, P i (y i)) * exp (log 2 * (γ * N)) ≤ exp (N * (γ / 2)) :=
    calc
      _ = ∑ y ∈ bad, (∏ i, P i (y i)) * exp (log 2 * (γ * N)) := sum_mul ..
      _ ≤ ∑ y ∈ bad, ∏ i, (P i (y i) * Z i (y i)) := by
        apply sum_le_sum
        intro y hy
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (htail y hy) (prod_nonneg fun i _ ↦ hW ..)
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦
        prod_nonneg fun i _ ↦ mul_nonneg (hW ..) (hZ i (y i))).trans hmgf
  refine ((le_div_iff₀ (exp_pos _)).mpr htotal).trans ?_
  rw [← exp_sub, exp_le_exp]
  have hlog : (2 : ℝ) / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  nlinarith only [mul_le_mul_of_nonneg_right hlog (mul_nonneg hγ (Nat.cast_nonneg N))]

/-- **Binary symmetric channel on one block.** For sent and received binary words $x,y$ of
length $m$, multiply one factor per bit: $1-p$ at a match and $p$ at a flip. For $0 \le p \le 1$
this is the probability of receiving $y$ from $x$ under independent flips of probability $p$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§15.2, p. 306, uses independent BSC flips to justify independence across blocks. Here the finite
product of match and flip factors defines the probability of a particular received block for
every p∈[0,1]. -/
def blockMass (p : ℝ) (x y : Fin m → Bool) : ℝ := ∏ j, if y j = x j then 1 - p else p

/-- **Concatenation on the binary symmetric channel.** The outer encoder sends a message to $N$
symbols; the inner encoder maps each symbol to an $m$-bit block. All $Nm$ bits flip independently
with probability $p \in [0,1]$. Suppose each sent symbol is recovered by the inner decoder with
error probability at most $\gamma/2$, where $\gamma \ge 0$. Suppose the outer decoder corrects
all words at Hamming distance at most $\gamma N$ from each encoding. Then, for every message,
inner decisions followed by outer decoding fail with probability at most $\exp(-\gamma N/6)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§15.1, Algorithm 15.1.1, p. 305; §15.2, p. 306; §15.4, Theorem 15.4.1(c), p. 308: the finite
exp(−γN/6) reliability step for independent BSC bits is proved under given constituent-decoder
guarantees. The near-capacity code existence, asymptotic instantiation and polynomial decoding
time are not claimed. -/
theorem bsc_failure_le [DecidableEq A] [DecidableEq M] (enc : M → Fin N → A)
    (innerEnc : A → Fin m → Bool) (inner : (Fin m → Bool) → A) (outer : (Fin N → A) → M)
    {p γ : ℝ} (hp : p ∈ Set.Icc 0 1) (hγ : 0 ≤ γ)
    (herr : ∀ a, (∑ y ∈ univ.filter (fun y ↦ inner y ≠ a), blockMass p (innerEnc a) y) ≤ γ / 2)
    (hcorr : ∀ msg v, (hammingDist v (enc msg) : ℝ) ≤ γ * N → outer v = msg) (msg : M) :
    (∑ y ∈ univ.filter (fun y ↦ hardDecode inner outer y ≠ msg),
      ∏ i, blockMass p (innerEnc (enc msg i)) (y i)) ≤ exp (-γ * N / 6) := by
  apply hardDecode_failure_le enc inner outer (fun _ a ↦ blockMass p (innerEnc a)) _ _ hγ
    (fun _ ↦ herr) hcorr
  · intro i a y
    apply prod_nonneg
    intro j _
    split
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · intro i a
    unfold blockMass
    rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) ↦ if b = innerEnc a j then 1 - p else p)]
    apply prod_eq_one
    intro j _
    cases innerEnc a j <;> simp

end MathlibExt.InformationTheory.ConcatenatedChannelReliability
