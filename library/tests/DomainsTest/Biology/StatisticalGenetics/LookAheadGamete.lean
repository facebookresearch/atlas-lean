/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.LookAheadGamete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the look-ahead gamete distribution

With two mated pairs ($S = 4$ founders), one meiosis after the first two and a recombination
frequency $1/4$, the transition probabilities out of every founder origin sum to one, the appendix
recursion and the probability that the founder pair changes both give $1/8$, and the exponent
$T - t$ would give a positive probability at $T - t = 2$. When $T - t = 2$ and $S = 4$, every
founder origin has probability $1/8$ at a locus, the two-locus conditional probabilities are the
transition probabilities of the chain, and with $r_1 = r_2 = 1/5$ the two conditional probabilities
of the page's counterexample are $17/125$ and $1/10$. An individual with gametes $(1, 0)$ and
$(0, 1)$ at two loci with marker effects $1$ and $2$ has GEBV $3$, and with one pair and one locus
whose founder alleles are all $1$, the look-ahead objective is $2\beta_0$.
-/

open Domains.Biology.StatisticalGenetics.LookAheadGamete

namespace DomainsTest.Biology.StatisticalGenetics.LookAheadGamete

-- The rows of the chain for two pairs, `k = 1` and `r = 1/4` sum to one.
example (a : Origin 2) : ∑ b, transitionProb 2 (1 / 4) (breakProb 2 1 (1 / 4)) a b = 1 :=
  (transitionProb_row 2 1 ⟨1 / 4, by norm_num, by norm_num⟩ a).2

-- For two pairs and `r = 1/4`, the third term of the appendix recursion is `1/8`, and it is the
-- probability that the founder pair changes over one later meiosis.
example (R : ℕ → ℝ) (h2 : R 2 = 0)
    (hrec : ∀ i, 2 ≤ i →
      1 - R (i + 1) = (1 - R i) * (1 - 1 / 4) + 2 * (1 / 4) / (2 * (((2 : ℕ+) : ℕ) : ℝ))) :
    R 3 = 1 / 8 ∧ R 3 = breakProb 2 1 (1 / 4) := by
  refine ⟨?_, appendix_recursion 2 (1 / 4) R h2 hrec 3 (by norm_num)⟩
  have h := hrec 2 le_rfl
  rw [h2] at h
  norm_num [PNat.val_ofNat] at h
  linarith

-- The exponent `T - t` at `T - t = 2` gives a positive value for two pairs and `r = 1/4`.
example : 0 < breakProb 2 2 (1 / 4) :=
  breakProb_two_pos 2 (by decide) ⟨1 / 4, by norm_num, by norm_num⟩ (by norm_num)

-- When `T - t = 2` and there are two pairs, each founder origin has probability `1/8` at the
-- second locus.
example (r : Fin 2 → Set.Icc (0 : ℝ) (1 / 2)) (a : Origin 2) :
    exactProb 2 r (fun o => o 1 = a) = 1 / 8 := by
  rw [exactProb_origin 2 r 1 a]
  norm_num [PNat.val_ofNat]

-- When `T - t = 2`, two pairs and two loci, the two-locus conditional probabilities are the
-- transition probabilities of the chain with `R = 0`.
example (r : Fin 1 → Set.Icc (0 : ℝ) (1 / 2)) (a b : Origin 2) :
    exactProb 2 r (fun o => o 0 = a ∧ o 1 = b) / exactProb 2 r (fun o => o 0 = a) =
      transitionProb 2 (r 0) (breakProb 2 0 (r 0)) a b :=
  exactProb_transition 2 r 0 a b

-- The counterexample for two pairs: founders `1` and `0` here are founders `2` and `1` on the page.
example (r : Fin 2 → Set.Icc (0 : ℝ) (1 / 2)) (hr : ∀ l, (r l : ℝ) = 1 / 5) :
    exactProb 2 r (fun o => o 0 = (⟨1, by decide⟩, 0) ∧ o 1 = (⟨0, by decide⟩, 0) ∧
          o 2 = (⟨1, by decide⟩, 0)) /
        exactProb 2 r (fun o => o 0 = (⟨1, by decide⟩, 0) ∧ o 1 = (⟨0, by decide⟩, 0)) =
      17 / 125 ∧
    exactProb 2 r (fun o => o 1 = (⟨0, by decide⟩, 0) ∧ o 2 = (⟨1, by decide⟩, 0)) /
        exactProb 2 r (fun o => o 1 = (⟨0, by decide⟩, 0)) = 1 / 10 :=
  exactProb_not_markov 2 r hr ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl

-- An individual with gametes `(1, 0)` and `(0, 1)` and marker effects `(1, 2)` has GEBV `3`.
example : gebv ![1, 2] ![1, 0] ![0, 1] = 3 := by
  rw [gebv_eq]
  simp [Fin.sum_univ_two]
  norm_num

-- With one pair and one locus where every founder allele is `1`, the objective is `2 β₀`.
example (r : Fin 0 → Set.Icc (0 : ℝ) (1 / 2)) (β : Fin 1 → ℝ) :
    lookAheadObjective 1 0 1 r (fun _ _ _ => 1) β = 2 * β 0 := by
  rw [lookAheadObjective_of_const 1 0 1 r _ β (fun _ => 1) (fun _ _ _ => rfl), gebv_eq]
  simp
  ring

end DomainsTest.Biology.StatisticalGenetics.LookAheadGamete
