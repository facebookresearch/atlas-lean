/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ExcursionOrderExtraction
import Mathlib.Tactic.NormNum

/-!
# Asymmetric Markov chain and boundary checks

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.1.1, pp. 167–168, illustrates the iid pair rule. These numerical
Markov-chain comparisons are independent diagnostics, not examples given in the book.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.Probability.ExcursionOrderExtraction

namespace ExcursionOrderExtractionTest

local notation "encode" => (List.flatMap fun k : ℕ ↦ List.replicate k true ++ [false])

/-- **An asymmetric chain where raw ordered pairs are biased.** Starting at zero with
$a=1/2$ and $b=1/3$, the next two observed states are 01 and 10 with unequal probabilities
$1/4$ and $1/6$. Comparing return lengths instead gives each direction mass $7/20$ per pair,
tie mass $3/10$, and mean $50/7$ transitions until publication; each eventual bit has mass $1/2$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.1.1, p. 167, uses iid coin flips. These costs and order masses
are for the specified chain started at zero. -/
theorem asymmetric :
    let a := (1/2 : ℝ); let b := (1/3 : ℝ)
    let f := fun o (z : ℕ × ℕ) ↦ if report z = o then (1 : ℝ) else 0
    path a b false [false,true] = 1/4 ∧ path a b false [true,false] = 1/6 ∧
      score a b (f none) = 3/10 ∧ (∀ bit, score a b (f (some bit)) = 7/20) ∧
      (∀ bit, (∑' j, reached a b (f (some bit)) j []) = 1/2) ∧
      (∑' j, reached a b (fun z ↦ (z.1+1 : ℝ)+(z.2+1)) j []) = 50/7 := by
  intro a b f
  have A := pair a b (by constructor <;> norm_num [a]) (by constructor <;> norm_num [b])
  have B := retry a b (by constructor <;> norm_num [a]) (by constructor <;> norm_num [b])
    (by norm_num [a,b])
  refine ⟨by norm_num [path,a,b],by norm_num [path,a,b],?_,?_,?_,?_⟩
  · convert A.1 using 1; norm_num [a,b]
  · intro bit; convert A.2.1 bit using 1; norm_num [a,b]
  · intro bit; simpa [f,path] using ((B.2.2.1 []).2.2 bit).tsum_eq
  · convert B.2.2.2.tsum_eq using 1; norm_num [a,b]

/-- **Three degeneracies.** If entry is impossible, each excursion has zero ones. If exit
is impossible ($b=0$), the total first-return mass is $1-a$, strictly below one exactly when $a>0$.
If both flips are deterministic, every complete excursion has exactly one one and all pairs tie.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.4.2, p. 35, gives graph-walk context. These boundaries explain why
the finite expected cost theorem excludes chains that cannot emit a bit. -/
theorem boundary (a b : ℝ) :
    (∀ k, weight 0 b k = if k = 0 then 1 else 0) ∧ (∑' k, weight a 0 k) = 1-a ∧
      (∀ k, weight 1 1 k = if k = 1 then 1 else 0) := by
  refine ⟨fun k ↦ ?_, ?_,fun k ↦ ?_⟩
  · cases k <;> simp [weight]
  · have he k : weight a 0 k = if k = 0 then 1-a else 0 := by cases k <;> simp [weight]
    simp_rw [he]; simp
  · rcases k with _|(_|k) <;> simp [weight]

-- Restart after the completed excursion `[0]` at $a=1/2$, $b=1$: `retry` pairs two fresh
-- excursions after it, so each bit gets mass $(1-a)/2=1/4$, half of the past's mass $1/2$.
example (bit : Bool) : HasSum (fun j ↦ reached (1/2 : ℝ) 1
    (fun z ↦ if report z = some bit then 1 else 0) j [0]) (1/4) := by
  have B := retry (1/2 : ℝ) 1 (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num)
  convert (B.2.2.1 [0]).2.2 bit using 1
  norm_num [path]

-- Continuation, which `retry` does not cover: pairing the pending `0` with the next excursion
-- already emits `true` with mass $1/2$ given the past (a later tie, also of mass $1/2$, then
-- retries fairly), so `true` would get $3/4$ in total, not $1/2$.
example : (∑' k : ℕ, weight (1/2 : ℝ) 1 k * (if report (0, k) = some true then 1 else 0)) =
    1/2 := by
  rw [tsum_eq_single 1]
  · norm_num [weight, report]
  · intro k hk; rcases k with _ | _ | k <;> simp_all [weight, report]

-- A successful report followed by an incomplete trailing excursion: decoding keeps the two
-- completed returns of the reported pair and drops the trailing run of ones.
example : decode 0 (encode [0, 2] ++ [true, true]) = [0, 2] ∧ report (0, 2) = some true := by
  decide

end ExcursionOrderExtractionTest
