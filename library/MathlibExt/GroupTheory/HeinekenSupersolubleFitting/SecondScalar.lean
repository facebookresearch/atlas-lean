/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SubdirectSplit
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SecondCenter
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Pairs

/-!
# A scalar identity on the second center preserved by all automorphisms
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement

private theorem delta_on_second {x : P} (hx : x ∈ upperCentralSeries P 2) (y : P) :
    diffWord x y = zP ((3 * x.e) * red y.t) := by
  obtain ⟨hb, hd, hr⟩ := second_coords hx
  apply (inv_mul_eq_iff_eq_mul).2
  change product x y = product (product y x) (zP _)
  ext <;> simp [product, zP, bump, hb, hd, hr, add_comm, mul_comm, mul_assoc]

private theorem zP_pow (k v : F) : (zP v) ^ k.val = zP (k * v) := by
  change (lineP (Multiplicative.ofAdd v)) ^ k.val = _
  rw [← map_pow]
  apply congrArg zP
  change k.val • v = k * v
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- The action of a second-center element is intrinsically expressible using the eleventh-power
map. Unlike a coordinate formula, the same scalar identity is transported by an automorphism. -/
theorem scalar_second (x : P) (hx : x ∈ upperCentralSeries P 2) :
    ∃ n : ℕ, ∀ y : P, diffWord x y = (y ^ 11) ^ n := by
  refine ⟨(3 * x.e).val, fun y => ?_⟩
  rw [eleventh_power, zP_pow, delta_on_second hx]

/-- In a copy of `P`, the difference word of an element of the second center is a fixed power of
the eleventh-power map in its second argument. -/
theorem copy_scalar {G : Type*} [Group G] (e : G ≃* P) (x : G) (hx : x ∈ upperCentralSeries G 2) :
    ∃ n : ℕ, ∀ y : G, diffWord x y = (y ^ 11) ^ n := by
  rw [← comap_upperCentralSeries e] at hx
  obtain ⟨n, hn⟩ := scalar_second (e x) hx
  refine ⟨n, fun y => e.injective ?_⟩
  simpa only [diffWord, map_mul, map_inv, map_pow] using hn (e y)

end HeinekenWitness.Key
