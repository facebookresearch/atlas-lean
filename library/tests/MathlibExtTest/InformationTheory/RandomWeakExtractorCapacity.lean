/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RandomWeakExtractorCapacity
import Mathlib.Tactic

open Finset Real InformationTheory.RandomWeakExtractor

namespace MathlibExtTest.RandomWeakExtractor

/-- **Five output bits from a two-bit source.** At input length six, min-entropy two and
error $1/8$, nine independent seed bits allow five ordinary output bits. Fixing any seed,
however, maps a four-row support into a test of size at most four out of 32, accepting all
its outputs. A test chosen after seeing that seed can therefore have advantage at least $7/8$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.1.3, Theorem 6.14, pp. 176–177, concerns the output alone.
The integer example and the seed-dependent image test are consequences checked here. -/
public theorem hidden_seed : ∃ E : Fin 64 × Fin 512 → Fin 32, Extracts E 4 (1/8) ∧
    ∀ S : Finset (Fin 64), S.card = 4 → ∀ s : Fin 512,
      ∃ T : Finset (Fin 32), T.card ≤ 4 ∧ ∀ x ∈ S, E (x,s) ∈ T := by
  obtain ⟨E, hE⟩ := dyadic 6 2 3 (by decide)
  refine ⟨E, ?_, ?_⟩
  · change Extracts E (2 ^ 2) (1 / 8)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num]; exact hE
  · intro S hS s
    exact ⟨S.image (fun x ↦ E (x,s)), card_image_le.trans_eq hS,
      fun x hx ↦ mem_image_of_mem _ hx⟩

-- The bridge turns the five-bit example into an atom-cap extractor of the shared encoding.
example : ∃ E : Fin 64 × Fin 512 → Fin 32,
    InformationTheory.ExtractorSampler.Extractor (fun x d ↦ E (x, d)) (1 / ((4 : ℕ) : ℝ)) (1/8) := by
  obtain ⟨E, hE, -⟩ := hidden_seed
  exact ⟨E, (extracts_iff_extractor (by decide) (by decide) E 4 (1/8)).mp hE⟩

/-- **Five rows and three-symbol output.** For any source with atom masses
at most $1/3$, eight seeds suffice for error $1/2$. The support size three need not divide
the input size five.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.1.3, Definition 6.13, p. 176, permits general finite alphabets.
The numerical application of the finite union bound is supplied here. -/
public theorem five_rows : ∃ E : Fin 5 × Fin 8 → Fin 3, Extracts E 3 (1/2) := by
  apply finite_capacity (by decide) (by decide) (by decide) (by decide) (by norm_num)
  norm_num [Nat.choose] at *
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul]
  calc (80 : ℝ) < 2^12 := by norm_num
       _ ≤ (exp 1)^12 := by gcongr; linarith [add_one_le_exp (1 : ℝ)]
       _ = exp 12 := by rw [← exp_nat_mul]; norm_num

-- With two seeds, three supported rows cannot cover enough of nine outputs at error 1/4.
example : ¬ ∃ E : Fin 5 × Fin 2 → Fin 9, Extracts E 3 (1 / 4) := by
  rintro ⟨E, hE⟩
  have h := support_bound (by decide) (by decide) (by decide) (by decide) hE
  norm_num at h

end MathlibExtTest.RandomWeakExtractor
