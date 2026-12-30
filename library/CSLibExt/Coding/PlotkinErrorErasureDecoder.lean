/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import MathlibExt.InformationTheory.GeneralizedMinimumDistance

/-!
# Two-stage error-and-erasure decoding for the Plotkin construction

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(3), p. 48. The exercise asks for decoding the
finite-field Plotkin construction given two constituent decoders. Here the two-stage method is
verified over additive commutative groups under the stated decoder contracts.
-/

@[expose] public section

namespace Cslib.CodingTheory.PlotkinDecoder

open Finset InformationTheory.GMD

variable {ι A : Type*} [DecidableEq A]

/-- **Keep matching symbols and erase disagreements.**
Given words $a,b$ on the same coordinate set over an alphabet with decidable equality, return
the common symbol wherever $a_i=b_i$ and an erasure (`none`) everywhere else.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(3), p. 48. The hint asks for an intermediate
received word after difference decoding. Here equal symbols are kept and unequal ones become
erasures. -/
def agreement (a b : ι → A) : ι → Option A := fun i ↦ if a i = b i then some (a i) else none

variable [AddCommGroup A]

/-- **Two-stage decoder for a pair of Plotkin constituents.**
Let the alphabet be an additive commutative group with decidable equality. Given decoders
$U$ on words with erasures and $V$ on ordinary words, apply $V$ to the difference of the
received halves $y_2-y_1$. Calling the result $v'$, give $U$ the matching entries of $y_1$
and $y_2-v'$, erasing the others. Return the decoded pair $(u',v')$, not $(u',u'+v')$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(3), p. 48. The exercise suggests decoding the
difference first. Here a concrete second-stage comparison with the corrected difference word
gives an option-valued input and the algorithm returns the two constituent messages. -/
def decode (U : (ι → Option A) → (ι → A)) (V : (ι → A) → (ι → A)) (y₁ y₂ : ι → A) :
    (ι → A) × (ι → A) :=
  let v := V (y₂ - y₁)
  (U (agreement y₁ (y₂ - v)), v)

/-- **The original errors pay for both decoding stages.**
Over an additive commutative group with decidable equality, take any words $u,v,y_1,y_2$ on a
finite coordinate set. Count $E$ symbol errors between the received halves $(y_1,y_2)$ and the
transmitted halves $(u,u+v)$. The difference word $y_2-y_1$ has at most $E$ errors relative to
$v$. Keeping the entries where $y_1$ and $y_2-v$ agree and erasing the others gives a word whose
weighted cost `weightedCost` relative to $u$ (two per supplied wrong symbol, one per erasure) is
at most $E$: a disagreement consumes at least one original error, and an agreed but wrong symbol
requires two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(3), p. 48. The exercise asks to justify
recovery inside half the Plotkin distance. Here a coordinatewise proof shows that the original
error count bounds both the error count in the difference and the weighted cost after
comparison. -/
theorem charge_bounds [Fintype ι] (u v y₁ y₂ : ι → A) :
    let E := hammingDist y₁ u + hammingDist y₂ (u + v)
    hammingDist (y₂ - y₁) v ≤ E ∧ weightedCost u (agreement y₁ (y₂ - v)) ≤ E := by
  intro E
  have diff (a b s t : A) : (if b - a ≠ t then 1 else 0) ≤
      (if a ≠ s then 1 else 0) + (if b ≠ s + t then 1 else 0) := by
    by_cases ha : a = s <;> by_cases hb : b = s + t <;> simp [ha, hb, add_sub_cancel_left] <;>
      split_ifs <;> omega
  have cost (a b s t : A) :
      let z := if a = b - t then some a else none
      2 * (if z.isSome ∧ z ≠ some s then 1 else 0) + (if z = none then 1 else 0) ≤
        (if a ≠ s then 1 else 0) + (if b ≠ s + t then 1 else 0) := by
    by_cases ha : a = s <;> by_cases hb : b = s + t <;> by_cases he : a = b - t <;>
      simp_all [eq_sub_iff_add_eq]
    split_ifs <;> omega
  constructor
  · simpa only [E, hammingDist, card_filter, Pi.add_apply, Pi.sub_apply, sum_add_distrib] using
      (sum_le_sum (s := univ) fun i _ ↦ diff (y₁ i) (y₂ i) (u i) (v i))
  · unfold weightedCost
    rw [card_filter, card_filter, mul_sum]
    dsimp only [E]
    rw [hammingDist, hammingDist, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    convert cost (y₁ i) (y₂ i) (u i) (v i) using 1
    by_cases h : y₁ i = y₂ i - v i <;> simp [agreement, Pi.sub_apply, h]

/-- **Recovery inside the strict Plotkin decoding radius.**
Let $C_1,C_2$ be codes on the same finite coordinate set over an additive commutative group
with decidable equality. Fix natural thresholds $d_1,d_2$. Assume decoder $U$ recovers any
$u\in C_1$ when its observation has $e$ unerased errors and $s$ erasures with $2e+s<d_1$.
Assume decoder $V$ recovers any $v\in C_2$ from a word with $h$ errors if $2h<d_2$. If $u,v$
are transmitted as $(u,u+v)$ and the received pair $(y_1,y_2)$ has $E$ symbol errors across
both halves with $2E<\min(2d_1,d_2)$, the two-stage decoder returns $(u,v)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(3), p. 48. The exercise asks for correction up
to ⌊(d−1)/2⌋ in its q-ary linear construction. Here the decoder contracts imply exact recovery
whenever 2E<min(2d₁,d₂), without a linearity or runtime assumption. -/
theorem decode_correct [Fintype ι] (C₁ C₂ : Set (ι → A)) {d₁ d₂ : ℕ}
    (U : (ι → Option A) → (ι → A)) (V : (ι → A) → (ι → A))
    (hU : ∀ u ∈ C₁, ∀ z, weightedCost u z < d₁ → U z = u)
    (hV : ∀ v ∈ C₂, ∀ z, 2 * hammingDist z v < d₂ → V z = v)
    {u v : ι → A} (hu : u ∈ C₁) (hv : v ∈ C₂) {y₁ y₂ : ι → A}
    (h : 2 * (hammingDist y₁ u + hammingDist y₂ (u + v)) < min (2 * d₁) d₂) :
    decode U V y₁ y₂ = (u, v) := by
  obtain ⟨hd, hc⟩ := charge_bounds u v y₁ y₂
  have h₁ := (lt_min_iff.mp h).1
  have h₂ := (lt_min_iff.mp h).2
  have hdiff : V (y₂ - y₁) = v := hV _ hv _ (by omega)
  rw [decode, hdiff, hU _ hu _ (by omega)]

end Cslib.CodingTheory.PlotkinDecoder
