/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.MultiKeyPRF
import Mathlib.Tactic.NormNum

/-!
# Tests for several independent keys of a pseudorandom function

* **The hybrids and the reductions.** For the one-bit function `xorF k x = k xor x` with `Q = 2`
  keys, the distinguisher that queries both oracles at both points and outputs whether both are
  bijective outputs `1` with probability `1`, `1/2` and `1/4` in hybrids `0`, `1` and `2`, since
  every `xorF k` is bijective and a uniformly random function `Bool → Bool` is bijective with
  probability `1/2`. The reduction with its oracle at position `0` queries its oracle for the first
  oracle and answers for the second with its own key; the one at position `1` answers the first
  oracle from its tape and queries its oracle for the second.
* **The lazy table.** A query below the planted position that repeats an earlier one is answered
  from the table and still counts, so the next fresh query gets a later tape entry; a fresh query
  with no tape entry left stops the reduction with output `0`; and the reduction at a position
  `i ≥ Q` answers every query from its tape and asks its own oracle nothing.
* **The hybrid bound is attained.** The multi-key advantage is `3/4`, and the PRF advantages of
  the two reductions are `1/2` and `1/4`, so the sum bound holds with equality.
* **The factor `Q` is needed.** The reduction with a uniform position below `2` has PRF advantage
  `3/8`, half the multi-key advantage, and the multi-key advantage exceeds the PRF advantage of
  each reduction.
* **The asymptotic hypotheses can hold.** The family whose key is the function itself has PRF
  advantage `0` against every distinguisher, so the theorem makes its keys jointly pseudorandom
  against the distinguishers making at most `t n` queries, for every number of keys and every
  query budget, also through the instance for query-bounded distinguishers.
-/

namespace Cslib.Crypto.PRFTests.MultiKeyPRF

open Cslib.Crypto.Framework Cslib.Crypto.PRF Finset

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-! ## The one-bit `xor` function with two keys -/

-- The keyed function `k xor x` on one bit.
private def xorF (k x : Bool) : Bool := xor k x

-- Query both points of both oracles and output whether both oracles are bijective.
private def bothBijective : Unit → OracleComp (Fin 2 × Bool) Bool Bool := fun _ =>
  .liftBind (0, false) fun a => .liftBind (0, true) fun b =>
    .liftBind (1, false) fun c => .liftBind (1, true) fun d => .pure (decide (a ≠ b ∧ c ≠ d))

private theorem bothBijective_queryBounded : ∀ s, FreeM.IsQueryBounded 4 (bothBijective s) :=
  fun _ _ _ _ _ => trivial

private theorem run_bothBijective (s : Unit) (O : Fin 2 × Bool → Bool) :
    (bothBijective s).run O =
      decide (O (0, false) ≠ O (0, true) ∧ O (1, false) ≠ O (1, true)) :=
  rfl

-- In hybrid `i`, an oracle at a position `j ≥ i` is `xorF (ks j)`, which is bijective, so the
-- distinguisher outputs whether the random functions at the positions below `i` are bijective.
private theorem run_bothBijective_hybrid (i : ℕ) (s : Unit) (ks : Fin 2 → Bool)
    (fs : Fin 2 → Bool → Bool) :
    (bothBijective s).run (multiKeyHybridOracle xorF i ks fs) =
      decide ((0 < i → fs 0 false ≠ fs 0 true) ∧ (1 < i → fs 1 false ≠ fs 1 true)) := by
  rw [run_bothBijective]
  by_cases h0 : 0 < i <;> by_cases h1 : 1 < i <;>
    simp [multiKeyHybridOracle, xorF, h0, h1]

-- Hybrid `i` outputs whether the random functions at the positions below `i` are bijective.
private theorem multiKeyHybrid_bothBijective (i : ℕ) :
    multiKeyHybrid xorF bothBijective i = (U (Fin 2 → Bool → Bool)).map fun fs =>
      decide ((0 < i → fs 0 false ≠ fs 0 true) ∧ (1 < i → fs 1 false ≠ fs 1 true)) := by
  simp only [multiKeyHybrid, run_bothBijective_hybrid, PMF.bind_const]

private theorem card_bothBijective_one :
    (univ.filter fun fs : Fin 2 → Bool → Bool => decide ((0 < 1 → fs 0 false ≠ fs 0 true) ∧
      (1 < 1 → fs 1 false ≠ fs 1 true)) = true).card = 8 := by
  decide

private theorem card_bothBijective_two :
    (univ.filter fun fs : Fin 2 → Bool → Bool => decide ((0 < 2 → fs 0 false ≠ fs 0 true) ∧
      (1 < 2 → fs 1 false ≠ fs 1 true)) = true).card = 4 := by
  decide


private theorem card_fun : Fintype.card (Fin 2 → Bool → Bool) = 16 := by
  simp

-- With both oracles real the distinguisher outputs `1` surely, with one random function with
-- probability `1/2` and with two random functions with probability `1/4`.
private theorem winProb_hybrid_zero : winProb (multiKeyHybrid xorF bothBijective 0) = 1 := by
  rw [multiKeyHybrid_bothBijective, winProb_map_uniform]
  simp

private theorem winProb_hybrid_one : winProb (multiKeyHybrid xorF bothBijective 1) = 1 / 2 := by
  rw [multiKeyHybrid_bothBijective, winProb_map_uniform, card_bothBijective_one, card_fun]
  norm_num

private theorem winProb_hybrid_two : winProb (multiKeyHybrid xorF bothBijective 2) = 1 / 4 := by
  rw [multiKeyHybrid_bothBijective, winProb_map_uniform, card_bothBijective_two, card_fun]
  norm_num

/-- The distinguisher's multi-key advantage is `3/4`. -/
example : prfAdvantage (multiKey xorF 2) bothBijective = 3 / 4 := by
  rw [prfAdvantage_multiKey_eq, advantage, winProb_hybrid_zero, winProb_hybrid_two]
  norm_num

/-! ## The reductions -/

-- The reduction with its oracle at position `0` queries its oracle for the first oracle of the
-- distinguisher and answers for the second with `xorF` under its own key.
example (ks : Fin 2 → Bool) (tape : Fin 4 → Bool) (g : Bool → Bool) :
    (multiKeyReduction xorF 4 bothBijective 0 (ks, (), tape)).run g =
      decide (g false ≠ g true ∧ xorF (ks 1) false ≠ xorF (ks 1) true) :=
  rfl

-- The reduction with its oracle at position `1` answers the two fresh queries to the first oracle
-- with the first two tape entries, and queries its oracle for the second.
example (ks : Fin 2 → Bool) (tape : Fin 4 → Bool) (g : Bool → Bool) :
    (multiKeyReduction xorF 4 bothBijective 1 (ks, (), tape)).run g =
      decide (tape 0 ≠ tape 1 ∧ g false ≠ g true) :=
  rfl

/-! ## The lazy table -/

-- Ask the first oracle at `false`, again at `false`, then at `true`, and output `f` of the three
-- answers.
private def repeatQuery (f : Bool → Bool → Bool → Bool) :
    Unit → OracleComp (Fin 2 × Bool) Bool Bool := fun _ =>
  .liftBind (0, false) fun a => .liftBind (0, false) fun b => .liftBind (0, true) fun c =>
    .pure (f a b c)

/-- **A repeated query is answered from the table and counts.** With its oracle at position `1`,
the reduction answers the three queries to the first oracle with the tape entries `0`, `0` and `2`:
the repeated query gets the recorded answer, and the next fresh query, the third query below
position `1`, gets the tape entry `2`. -/
example (f : Bool → Bool → Bool → Bool) (ks : Fin 2 → Bool) (tape : Fin 3 → Bool)
    (g : Bool → Bool) :
    (multiKeyReduction xorF 3 (repeatQuery f) 1 (ks, (), tape)).run g =
      f (tape 0) (tape 0) (tape 2) :=
  rfl

/-- **The tape runs out.** With a tape of two entries, the third query, which the table does not
answer, finds no tape entry `2`, and the reduction stops with output `0`. -/
example (f : Bool → Bool → Bool → Bool) (ks : Fin 2 → Bool) (tape : Fin 2 → Bool)
    (g : Bool → Bool) :
    (multiKeyReduction xorF 2 (repeatQuery f) 1 (ks, (), tape)).run g = false :=
  rfl

/-- **A position `i ≥ Q` plants the oracle nowhere.** At position `2 = Q`, the reduction answers
the four queries of `bothBijective` from its tape and asks its own oracle nothing. -/
example (ks : Fin 2 → Bool) (tape : Fin 4 → Bool) (g : Bool → Bool) :
    (multiKeyReduction xorF 4 bothBijective 2 (ks, (), tape)).run g =
        decide (tape 0 ≠ tape 1 ∧ tape 2 ≠ tape 3) ∧
      (multiKeyReduction xorF 4 bothBijective 2 (ks, (), tape)).queries g = [] :=
  ⟨rfl, rfl⟩

/-! ## The bounds -/

private theorem prfAdvantage_reduction_zero :
    prfAdvantage xorF (multiKeyReduction xorF 4 bothBijective 0) = 1 / 2 := by
  rw [prfAdvantage_multiKeyReduction xorF bothBijective_queryBounded, advantage,
    winProb_hybrid_zero, winProb_hybrid_one]
  norm_num

private theorem prfAdvantage_reduction_one :
    prfAdvantage xorF (multiKeyReduction xorF 4 bothBijective 1) = 1 / 4 := by
  rw [prfAdvantage_multiKeyReduction xorF bothBijective_queryBounded, advantage,
    winProb_hybrid_one, winProb_hybrid_two]
  norm_num

/-- **The hybrid bound is attained.** The advantage `3/4` equals the sum `1/2 + 1/4` of the PRF
advantages of the two reductions. -/
example : prfAdvantage (multiKey xorF 2) bothBijective =
    ∑ i ∈ range 2, prfAdvantage xorF (multiKeyReduction xorF 4 bothBijective i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, prfAdvantage_reduction_zero,
    prfAdvantage_reduction_one, prfAdvantage_multiKey_eq, advantage, winProb_hybrid_zero,
    winProb_hybrid_two]
  norm_num

/-- **The factor `Q` is needed.** The reduction with a uniform position below `2` has PRF advantage
`3/8`, and the multi-key advantage `3/4` exceeds the PRF advantage of each reduction. -/
example : prfAdvantage xorF (multiKeyReductionUniform xorF 4 bothBijective 2) = 3 / 8 ∧
    prfAdvantage xorF (multiKeyReduction xorF 4 bothBijective 0) <
      prfAdvantage (multiKey xorF 2) bothBijective := by
  have h := (multiKey_prf_of_prf.1 xorF 2 4 bothBijective bothBijective_queryBounded).2.1 2
    le_rfl
  have hadv : prfAdvantage (multiKey xorF 2) bothBijective = 3 / 4 := by
    rw [prfAdvantage_multiKey_eq, advantage, winProb_hybrid_zero, winProb_hybrid_two]
    norm_num
  rw [hadv] at h ⊢
  refine ⟨by push_cast at h; linarith, ?_⟩
  rw [prfAdvantage_reduction_zero]
  norm_num

/-! ## The asymptotic statement -/

-- The keyed function whose key is the function itself: its real world is its random world.
private def evalF (_ : ℕ) (k : Bool → Bool) (x : Bool) : Bool := k x

private theorem prfAdvantage_evalF {T : Type} [Fintype T] [Nonempty T] (n : ℕ)
    (B : T → OracleComp Bool Bool Bool) : prfAdvantage (evalF n) B = 0 := by
  have h : prfReal (evalF n) B = prfRand B := rfl
  rw [prfAdvantage, h, sub_self, abs_zero]

/-- **The hypotheses can hold.** For every number of keys `Q.eval n` and every query budget `t n`,
the family `evalF` is a secure PRF against all distinguishers with the reductions' coins, so the
theorem makes its `Q.eval n` keys jointly pseudorandom against the distinguishers making at most
`t n` queries. -/
example (Q : Polynomial ℕ) (t : ℕ → ℕ) :
    PRFSecure (fun n => multiKey (evalF n) (Q.eval n))
      (fun D : (n : ℕ) → Unit → OracleComp (Fin (Q.eval n) × Bool) Bool Bool =>
        ∀ n s, FreeM.IsQueryBounded (t n) (D n s)) :=
  multiKey_prf_of_prf.2 evalF Q t _ (fun _ => True) (fun _ hD => ⟨hD, trivial⟩)
    fun B _ => negligibleAdv_zero.mono fun n => (prfAdvantage_evalF n (B n)).le

-- The same through the instance for the distinguishers making at most `t n` queries.
example (Q : Polynomial ℕ) (t : ℕ → ℕ) :
    PRFSecure (S := fun _ => Unit) (fun n => multiKey (evalF n) (Q.eval n))
      fun D => ∀ n s, FreeM.IsQueryBounded (t n) (D n s) :=
  prfSecure_multiKey_of_queryBounded evalF Q t
    fun B _ => negligibleAdv_zero.mono fun n => (prfAdvantage_evalF n (B n)).le

end Cslib.Crypto.PRFTests.MultiKeyPRF
