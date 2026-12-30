/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetWitnessCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPEquality

/-!
# Restricted signed fourfold sumsets of five positive integers

`scaleFinset` defines dilation and `oddProgression` defines the first odd positive integers.
The fourfold restricted signed sumset of five positive integers has at least 25 elements,
with equality exactly for a dilation of the first five odd positive integers by its minimum.
The proof counts thirteen positive signed sums when a consecutive gap differs from twice
the minimum, and uses the arithmetic-progression equality theorem in the remaining case.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Dilation of a finite set of integers.** For an integer $d$ and a finite set $B$ of
integers, the dilation $d \cdot B$ is the set $\{db : b \in B\}$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, dilation
notation. -/
public def scaleFinset (d : ℤ) (B : Finset ℤ) : Finset ℤ :=
  B.image (fun b => d * b)

/-- **The first $k$ odd positive integers.** For a natural number $k$, this is the set of integers
$\{1, 3, \dots, 2k - 1\} = \{2i + 1 : 0 \le i < k\}$; it is empty when $k = 0$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, odd-progression
notation. -/
public def oddProgression (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (fun i : ℕ => 2 * (i : ℤ) + 1)

private theorem chain_bound (a : Fin 5 → ℤ) (ha : StrictMono a)
    (rows : List (Fin 5 → ℤ)) (hlen : rows.length = 13)
    (hc : ∀ c ∈ rows, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ ∑ i, |c i| = 4)
    (hs : (0 :: rows.map (fun c => ∑ i, c i * a i)).IsChain (· < ·)) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨hp, hd⟩ := List.pairwise_cons.mp hs.pairwise
  have hm : ∀ z ∈ rows.map (fun c => ∑ i, c i * a i),
      z ∈ restrictedSignedSumset 4 (orderedFinset a) := by
    intro z hz
    obtain ⟨c, hcr, rfl⟩ := List.mem_map.mp hz
    exact mem_restrictedSignedSumset_of_fin_coefficients ha.injective c (hc c hcr).1
      (hc c hcr).2
  have hcard := card_restrictedSignedSumset_ge_twice_length
    (hd.imp fun h => ne_of_lt h) hp hm
  simp only [List.length_map, hlen] at hcard
  exact_mod_cast hcard

/-- `chain_certificate ha rows` attempts the goal
`((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26` by `chain_bound`, where
`ha : StrictMono a` with `a : Fin 5 → ℤ`. It closes the goal only when `rows` is a literal list
of thirteen coefficient vectors, each with entries in `{-1, 0, 1}` and absolute values summing
to four (checked by `decide +kernel`), and `omega` can prove that `0` followed by the
row-weighted sums `∑ i, c i * a i` is strictly increasing, using the adjacent inequalities
`a 0 < a 1 < a 2 < a 3 < a 4` and the case hypotheses in the local context. -/
local macro "chain_certificate " ha:ident rows:term : tactic => `(tactic| (
  have h01 := $ha (show (0 : Fin 5) < 1 by decide)
  have h12 := $ha (show (1 : Fin 5) < 2 by decide)
  have h23 := $ha (show (2 : Fin 5) < 3 by decide)
  have h34 := $ha (show (3 : Fin 5) < 4 by decide)
  apply chain_bound _ $ha $rows rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega))

private theorem bound_of_small_last_three_gaps (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0) (hg2 : a 3 - a 2 < 2 * a 0) (hg3 : a 4 - a 3 < 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  by_cases hspan : a 4 - a 1 < 2 * a 0
  · chain_certificate ha
      [![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1],
       ![-1, -1, 0, 1, 1], ![1, -1, 1, 1, 0], ![1, -1, 1, 0, 1],
       ![1, -1, 0, 1, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
       ![1, 1, 1, 1, 0], ![1, 1, 1, 0, 1], ![1, 1, 0, 1, 1],
       ![1, 0, 1, 1, 1]]
  by_cases hwide : a 4 - a 0 < 2 * (a 3 - a 2)
  · chain_certificate ha
      [![0, -1, 1, -1, 1], ![1, -1, -1, 1, 0], ![1, -1, -1, 0, 1],
       ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
       ![0, -1, -1, 1, 1], ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1],
       ![1, -1, 1, 0, 1], ![1, 0, -1, 1, 1], ![1, -1, 0, 1, 1],
       ![0, -1, 1, 1, 1]]
  by_cases hmid : a 4 - a 1 < 2 * (a 3 - a 2)
  · chain_certificate ha
      [![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![-1, 1, -1, 1, 0],
       ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
       ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
       ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 0, 1, 1],
       ![-1, 0, 1, 1, 1]]
  by_cases hleft : a 2 - a 0 < a 3 - a 2
  · chain_certificate ha
      [![1, -1, -1, 1, 0], ![0, -1, 1, -1, 1], ![-1, 0, 1, -1, 1],
       ![-1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1], ![0, -1, -1, 1, 1],
       ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
       ![-1, 1, 1, 0, 1], ![0, 1, -1, 1, 1], ![-1, 1, 0, 1, 1],
       ![-1, 0, 1, 1, 1]]
  by_cases hhalf : a 0 < a 3 - a 2
  · chain_certificate ha
      [![1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1],
       ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1], ![-1, 0, -1, 1, 1],
       ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1], ![1, -1, 0, 1, 1],
       ![0, -1, 1, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
       ![1, 0, 1, 1, 1]]
  by_cases hinner : a 2 - a 1 < a 3 - a 2
  · chain_certificate ha
      [![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![-1, 1, -1, 0, 1],
       ![-1, -1, 1, 0, 1], ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1],
       ![1, -1, 1, 0, 1], ![1, 0, -1, 1, 1], ![-1, 1, 1, 0, 1],
       ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 1, 0, 1],
       ![1, 1, 0, 1, 1]]
  by_cases hright : a 2 - a 0 < a 4 - a 3
  · chain_certificate ha
      [![1, 0, -1, -1, 1], ![1, -1, 0, -1, 1], ![1, -1, -1, 0, 1],
       ![0, -1, 1, -1, 1], ![0, -1, -1, 1, 1], ![-1, -1, 1, 0, 1],
       ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1],
       ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
       ![1, 1, 0, 1, 1]]
  by_cases houter : a 1 - a 0 < a 4 - a 3
  · chain_certificate ha
      [![1, -1, 0, -1, 1], ![1, -1, -1, 0, 1], ![0, -1, 1, -1, 1],
       ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
       ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1],
       ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
       ![1, 0, 1, 1, 1]]
  · chain_certificate ha
      [![-1, 0, 1, 1, -1], ![1, 1, 0, 1, -1], ![-1, -1, 1, 1, 0],
       ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
       ![-1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
       ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1],
       ![0, 1, 1, 1, 1]]

private theorem bound_of_small_second_gap (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  by_cases hg0 : a 1 - a 0 < 2 * a 0
  · rcases lt_trichotomy (a 3 - a 2) (2 * a 0) with hg2 | hg2 | hg2
    · rcases lt_trichotomy (a 4 - a 3) (2 * a 0) with hg3 | hg3 | hg3
      · exact bound_of_small_last_three_gaps a ha hg1 hg2 hg3
      · chain_certificate ha
          [![1, 1, 0, 1, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, -1, 1],
           ![-1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
           ![1, -1, 1, 0, 1], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
           ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1],
           ![0, 1, 1, 1, 1]]
      · by_cases hs : a 1 - a 0 < a 3 - a 2
        · chain_certificate ha
            [![1, -1, -1, 1, 0], ![-1, -1, -1, 0, 1], ![1, -1, 0, -1, 1],
             ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![1, 1, 0, -1, 1],
             ![1, 0, 1, -1, 1], ![0, 1, 1, -1, 1], ![1, -1, 1, 0, 1],
             ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
             ![1, 1, 0, 1, 1]]
        · chain_certificate ha
            [![1, -1, 0, -1, 1], ![1, -1, -1, 0, 1], ![0, -1, 1, -1, 1],
             ![-1, 0, 1, -1, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
             ![0, 1, 1, -1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1],
             ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
             ![1, 0, 1, 1, 1]]
    · chain_certificate ha
        [![1, 1, 1, -1, 0], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
         ![-1, 1, -1, 0, 1], ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1],
         ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1],
         ![0, 1, -1, 1, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
         ![1, 1, 0, 1, 1]]
    · chain_certificate ha
        [![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![1, 1, 0, -1, 1],
         ![-1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1], ![-1, 0, -1, 1, 1],
         ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1],
         ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
         ![1, 0, 1, 1, 1]]
  · chain_certificate ha
      [![0, -1, 1, -1, 1], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
       ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1],
       ![1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![0, -1, 1, 1, 1],
       ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
       ![1, 0, 1, 1, 1]]

private theorem bound_of_regular_second_gap (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 = 2 * a 0) (hn : ¬ ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  rcases lt_trichotomy (a 1 - a 0) (2 * a 0) with hg0 | hg0 | hg0
  · chain_certificate ha
      [![-1, 1, 0, -1, 1], ![0, -1, 1, -1, 1], ![-1, 0, 1, -1, 1],
       ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
       ![0, 1, -1, 1, 1], ![1, -1, 0, 1, 1], ![-1, 1, 0, 1, 1],
       ![0, -1, 1, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
       ![0, 1, 1, 1, 1]]
  · rcases lt_trichotomy (a 3 - a 2) (2 * a 0) with hg2 | hg2 | hg2
    · chain_certificate ha
        [![-1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1],
         ![-1, 0, 1, -1, 1], ![1, 1, -1, 0, 1], ![-1, 0, -1, 1, 1],
         ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
         ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
         ![1, 1, 1, 0, 1]]
    · rcases lt_trichotomy (a 4 - a 3) (2 * a 0) with hg3 | hg3 | hg3
      · chain_certificate ha
          [![-1, 1, 0, 1, -1], ![1, 1, 1, -1, 0], ![-1, 0, 1, 1, -1],
           ![-1, 1, -1, 1, 0], ![-1, 0, 1, -1, 1], ![1, 1, -1, 1, 0],
           ![0, -1, -1, 1, 1], ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1],
           ![1, -1, 1, 1, 0], ![-1, -1, 0, 1, 1], ![0, 1, -1, 1, 1],
           ![-1, 1, 1, 1, 0]]
      · exact (hn (by intro i; fin_cases i <;> assumption)).elim
      · chain_certificate ha
          [![-1, -1, -1, 0, 1], ![1, -1, -1, 0, 1], ![-1, 1, 0, -1, 1],
           ![-1, 0, 1, -1, 1], ![0, -1, -1, 1, 1], ![-1, -1, 1, 0, 1],
           ![-1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1],
           ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
           ![0, 1, 1, 1, 1]]
    · rcases lt_trichotomy (a 4 - a 3) (2 * a 0) with hg3 | hg3 | hg3
      · chain_certificate ha
          [![-1, 1, 0, 1, -1], ![-1, 0, 1, 1, -1], ![-1, 0, 1, -1, 1],
           ![-1, 1, -1, 0, 1], ![1, 1, -1, 1, 0], ![1, 1, -1, 0, 1],
           ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1], ![1, -1, 1, 1, 0],
           ![1, -1, 1, 0, 1], ![-1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1],
           ![1, 1, 1, 1, 0]]
      · chain_certificate ha
          [![-1, -1, -1, 0, 1], ![1, -1, -1, 0, 1], ![-1, 1, -1, 1, 0],
           ![-1, 1, -1, 0, 1], ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1],
           ![1, -1, 1, 0, 1], ![-1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1],
           ![1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
           ![1, 0, 1, 1, 1]]
      · chain_certificate ha
          [![0, 1, -1, -1, 1], ![-1, -1, -1, 0, 1], ![1, -1, -1, 0, 1],
           ![-1, 1, -1, 0, 1], ![1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1],
           ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![0, 1, -1, 1, 1],
           ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
           ![0, 1, 1, 1, 1]]
  · chain_certificate ha
      [![0, -1, 1, -1, 1], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
       ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
       ![1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![0, -1, 1, 1, 1],
       ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
       ![0, 1, 1, 1, 1]]

private theorem nonextremal_bound (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hpos : 0 < a 0) (hn : ¬ ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  rcases lt_trichotomy (a 2 - a 1) (2 * a 0) with hg1 | hg1 | hg1
  · exact bound_of_small_second_gap a ha hg1
  · exact bound_of_regular_second_gap a ha hg1 hn
  · rcases lt_trichotomy (a 3 - a 2) (2 * a 0) with hg2 | hg2 | hg2
    · chain_certificate ha
        [![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1],
         ![-1, 0, 1, -1, 1], ![-1, 0, -1, 1, 1], ![-1, -1, 1, 0, 1],
         ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1], ![-1, 1, 1, 0, 1],
         ![-1, 1, 0, 1, 1], ![1, 1, 1, 0, 1], ![1, 1, 0, 1, 1],
         ![-1, 0, 1, 1, 1]]
    · chain_certificate ha
        [![1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1],
         ![-1, 0, 1, -1, 1], ![1, 0, 1, -1, 1], ![-1, 0, -1, 1, 1],
         ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![-1, 1, 1, 0, 1],
         ![-1, 1, 0, 1, 1], ![1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
         ![1, 0, 1, 1, 1]]
    · chain_certificate ha
        [![-1, 1, 0, -1, 1], ![1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
         ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![1, -1, 1, 0, 1],
         ![-1, -1, 0, 1, 1], ![1, -1, 0, 1, 1], ![-1, 1, 0, 1, 1],
         ![1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
         ![0, 1, 1, 1, 1]]

private theorem odd_image (m : ℤ) :
    orderedFinset (fun i : Fin 5 => m * (2 * (i : ℤ) + 1)) =
      scaleFinset m (oddProgression 5) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨2 * (i : ℤ) + 1,
      Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩, hi⟩
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, hxy⟩

private theorem odd_card (m : ℤ) (hm : 0 < m) :
    ((restrictedSignedSumset 4 (scaleFinset m (oddProgression 5))).card : ℤ) = 25 := by
  let a : Fin 5 → ℤ := fun i => m * (2 * (i : ℤ) + 1)
  have ha : StrictMono a := by
    intro i j hij
    have h : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_left (by omega : 2 * (i : ℤ) + 1 < 2 * (j : ℤ) + 1) hm
  have hp : 0 < a 0 := by simpa [a] using hm
  have hap : IsIndexedAP a (2 * m) := by
    refine ⟨by omega, fun i j hij => ?_⟩
    have h : (j : ℤ) = (i : ℤ) + 1 := by exact_mod_cast hij.symm
    dsimp only [a]
    rw [h]
    ring
  have hc := (card_restrictedSignedSumset_ap_ge 4 5 (by decide) (by decide) a (2 * m)
    ha hp hap).2.mpr (by simp [a])
  convert hc using 1 <;> norm_num [a, odd_image]

private theorem regular_form (a : Fin 5 → ℤ)
    (hg : ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0) :
    orderedFinset a = scaleFinset (a 0) (oddProgression 5) := by
  have h0 : a 1 - a 0 = 2 * a 0 := hg 0
  have h1 : a 2 - a 1 = 2 * a 0 := hg 1
  have h2 : a 3 - a 2 = 2 * a 0 := hg 2
  have h3 : a 4 - a 3 = 2 * a 0 := hg 3
  have ht : a = fun i : Fin 5 => a 0 * (2 * (i : ℤ) + 1) := by
    funext i
    fin_cases i <;> norm_num <;> omega
  calc
    orderedFinset a = orderedFinset (fun i : Fin 5 => a 0 * (2 * (i : ℤ) + 1)) :=
      congrArg orderedFinset ht
    _ = _ := odd_image _

/-- **Restricted signed fourfold sumsets of five positive integers.** Let $A$ be a set of five
positive integers and let $4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. For an
integer $m$ and a set $B$ of integers write $m \cdot B = \{mb : b \in B\}$. Then
$|4^{\wedge}_{\pm} A| \ge 25$, and $|4^{\wedge}_{\pm} A| = 25$ if and only if
$A = m \cdot \{1, 3, 5, 7, 9\}$ for $m = \min A$.

The source states the equality case only in the direction that equality forces this form; the
converse is included here.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 10. -/
public theorem card_restrictedSignedSumset_four_five_ge
    (A : Finset ℤ) (hcard : A.card = 5) (hpos : ∀ a ∈ A, 0 < a) :
    ((restrictedSignedSumset 4 A).card : ℤ) ≥ 25 ∧
    (((restrictedSignedSumset 4 A).card : ℤ) = 25 ↔
      ∃ m ∈ A, (∀ a ∈ A, m ≤ a) ∧ A = scaleFinset m (oddProgression 5))
    := by
  let a : Fin 5 → ℤ := A.orderEmbOfFin hcard
  have ha : StrictMono a := (A.orderEmbOfFin hcard).strictMono
  have hA : orderedFinset a = A := A.image_orderEmbOfFin_univ hcard
  have hp : 0 < a 0 := hpos _ (A.orderEmbOfFin_mem hcard 0)
  have heq : ((restrictedSignedSumset 4 A).card : ℤ) = 25 ↔
      ∃ m ∈ A, (∀ x ∈ A, m ≤ x) ∧ A = scaleFinset m (oddProgression 5) := by
    constructor
    · intro hc
      have hg : ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0 := by
        by_contra hn
        have hb := nonextremal_bound a ha hp hn
        rw [hA] at hb
        omega
      refine ⟨a 0, A.orderEmbOfFin_mem hcard 0, ?_, hA.symm.trans (regular_form a hg)⟩
      intro x hx
      rw [← hA] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha.monotone (Fin.zero_le i)
    · rintro ⟨m, hm, _, rfl⟩
      exact odd_card m (hpos m hm)
  refine ⟨?_, heq⟩
  by_cases hg : ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0
  · have hform := hA.symm.trans (regular_form a hg)
    have hc := odd_card (a 0) hp
    rw [← hform] at hc
    omega
  · have hb := nonextremal_bound a ha hp hg
    rw [hA] at hb
    omega

end

end MetaMathlibExt
