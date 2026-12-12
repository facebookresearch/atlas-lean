/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SetBernoulliCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for counting the points of a Bernoulli random subset inside a fixed set

The examples use the rate `p = 1 / 3` (not `1 / 2`, so that `p` and `1 - p` are not
interchangeable), the finite set `u = {0, 1, 2}` of `Fin 4` and the set `v = {1, 2, 3}`, so that
`u ∩ v = {1, 2}` has two points while `u` has three.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Distributions.SetBernoulliCount

open MeasureTheory ProbabilityTheory unitInterval

/-- The rate `1 / 3`. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The set `u = {0, 1, 2}` of `Fin 4`. -/
def u : Finset (Fin 4) := {0, 1, 2}

/-- The set `v = {1, 2, 3}` of `Fin 4`. -/
def v : Finset (Fin 4) := {1, 2, 3}

/-- The value of the rate `third`. -/
theorem third_val : (third : ℝ) = 1 / 3 := rfl

/-- The intersection `u ∩ v = {1, 2}`. -/
theorem u_inter_v :
    (u : Set (Fin 4)) ∩ (v : Set (Fin 4)) = ((({1, 2} : Finset (Fin 4))) : Set (Fin 4)) := by
  rw [← Finset.coe_inter]
  congr 1

/-- The binomial upper tail `P(Bin(2, p) ≥ 1) = 1 - (1 - p) ^ 2`. -/
theorem binomTail_two_one (p : ℝ) : binomTail 2 1 p = 1 - (1 - p) ^ 2 := by
  rw [binomTail, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  norm_num
  ring

/-- The pushforward by `T ↦ T ∩ v` of `setBer(u, 1/3)` is `setBer(u ∩ v, 1/3)`. -/
example : (setBer((u : Set (Fin 4)), third)).map (· ∩ (v : Set (Fin 4))) =
    setBer(((({1, 2} : Finset (Fin 4))) : Set (Fin 4)), third) := by
  rw [map_inter_setBernoulli, u_inter_v]

/-- After intersecting with `v`, the random set equals `{1}` with probability
`(1 / 3) (2 / 3) = 2 / 9`: the point `0 ∈ u \ v` no longer matters. -/
example : ((setBer((u : Set (Fin 4)), third)).map (· ∩ (v : Set (Fin 4)))).real
    {(({1} : Finset (Fin 4)) : Set (Fin 4))} = 2 / 9 := by
  rw [map_inter_setBernoulli, u_inter_v, setBernoulli_real_singleton third
    (by intro x hx; simp_all) (Finset.finite_toSet _), ← Finset.coe_sdiff, Set.ncard_coe_finset,
    Set.ncard_coe_finset, third_val]
  norm_num [show (({1, 2} : Finset (Fin 4)) \ {1}).card = 1 by decide]

/-- Without the intersection, the random subset of `u` equals `{1}` with probability
`(1 / 3) (2 / 3) ^ 2 = 4 / 27`, not `2 / 9`. -/
example : (setBer((u : Set (Fin 4)), third)).real {(({1} : Finset (Fin 4)) : Set (Fin 4))} ≠
    2 / 9 := by
  rw [setBernoulli_real_singleton third (by intro x hx; simp_all [u])
    (Finset.finite_toSet _), ← Finset.coe_sdiff, Set.ncard_coe_finset, Set.ncard_coe_finset,
    third_val]
  norm_num [show (u \ {1}).card = 2 by decide]

/-- The number of kept points of `setBer(u, 1/3)` has the law `Bin(3, 1/3)`. -/
example : (setBer((u : Set (Fin 4)), third)).map Set.ncard = binomial 3 third := by
  rw [map_ncard_setBernoulli (Finset.finite_toSet _), Set.ncard_coe_finset]
  rfl

/-- Exactly two of the three points of `u` are kept with probability
`3 (1 / 3) ^ 2 (2 / 3) = 2 / 9`. -/
example : ((setBer((u : Set (Fin 4)), third)).map Set.ncard).real {2} = 2 / 9 := by
  rw [map_ncard_setBernoulli (Finset.finite_toSet _), Set.ncard_coe_finset,
    binomial_real_singleton, third_val]
  norm_num [show u.card = 3 by decide, Nat.choose]

/-- At least one point of `v` is kept with probability `1 - (2 / 3) ^ 2 = 5 / 9`. -/
example : (setBer((u : Set (Fin 4)), third)).real {T | 1 ≤ (T ∩ (v : Set (Fin 4))).ncard} =
    5 / 9 := by
  rw [setBernoulli_real_le_ncard_inter (Finset.finite_toSet _), u_inter_v, Set.ncard_coe_finset,
    show (({1, 2} : Finset (Fin 4))).card = 2 by decide, binomTail_two_one, third_val]
  norm_num

/-- The same probability is not the three-point tail `1 - (2 / 3) ^ 3 = 19 / 27`. -/
example : (setBer((u : Set (Fin 4)), third)).real {T | 1 ≤ (T ∩ (v : Set (Fin 4))).ncard} ≠
    19 / 27 := by
  rw [setBernoulli_real_le_ncard_inter (Finset.finite_toSet _), u_inter_v, Set.ncard_coe_finset,
    show (({1, 2} : Finset (Fin 4))).card = 2 by decide, binomTail_two_one, third_val]
  norm_num

/-- No point of `v` is kept with probability `(2 / 3) ^ 2 = 4 / 9`. -/
example : (setBer((u : Set (Fin 4)), third)).real {T | (T ∩ (v : Set (Fin 4))).ncard < 1} =
    4 / 9 := by
  rw [setBernoulli_real_ncard_inter_lt (Finset.finite_toSet _), u_inter_v, Set.ncard_coe_finset,
    show (({1, 2} : Finset (Fin 4))).card = 2 by decide, binomTail_two_one, third_val]
  norm_num

/-- For the identity random set with law `setBer(u, 1/3)`, at least one point of `v` is kept with
probability `5 / 9`. -/
example : (setBer((u : Set (Fin 4)), third)).real {ω | 1 ≤ (id ω ∩ (v : Set (Fin 4))).ncard} =
    5 / 9 := by
  rw [IsSetBernoulli.measureReal_le_ncard_inter (u := (u : Set (Fin 4))) (p := third) HasLaw.id
    (Finset.finite_toSet _), u_inter_v, Set.ncard_coe_finset,
    show (({1, 2} : Finset (Fin 4))).card = 2 by decide, binomTail_two_one, third_val]
  norm_num

end MathlibExtTest.Probability.Distributions.SetBernoulliCount
