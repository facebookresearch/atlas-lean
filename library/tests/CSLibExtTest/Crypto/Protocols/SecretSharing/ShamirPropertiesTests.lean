/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.SecretSharing.ShamirProperties
import Mathlib.Algebra.Field.ZMod

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Probability.PMF (uniformOfFintype)

instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Three parties at the points `1, 2, 3` of `ZMod 5`, threshold `1`. -/
private def params3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ℕ)
  point_injective := by decide
  point_nonzero := by decide

/-- Two parties at the points `1, 2` of `ZMod 5`, threshold `1`: the case `n = t + 1`. -/
private def params2 : Params (ZMod 5) (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ℕ)
  point_injective := by decide
  point_nonzero := by decide

/-- One party at the point `1`, threshold `0`. -/
private def params1 : Params (ZMod 5) (Fin 1) where
  threshold := 0
  threshold_lt_card := by decide
  point _ := 1
  point_injective := fun a b _ => Subsingleton.elim a b
  point_nonzero := by decide

-- With threshold `0` every share is the secret.
example (r : Randomness params1) (z : ZMod 5) (i : Fin 1) : share params1 r z i = z := by
  have hr : r = 0 := funext fun k => absurd k.2 (by simp [params1])
  subst hr
  simp [share, Polynomial.tailPolynomial]

-- With threshold `1`, `2 * 1 < 3`, so the three products reconstruct the product secret.
example (r r' : Randomness params3) (a b : ZMod 5) :
    reconstruct params3 Finset.univ
      (fun i => share params3 r a i * share params3 r' b i) = a * b :=
  reconstruct_univ_mul params3 (by decide) r r' a b

-- A single party is a coalition of at most `t = 1` parties: its share is uniform.
example (z : ZMod 5) :
    viewDistOf (uniformOfFintype (Randomness params3)) (share params3) {0} z =
      uniformOfFintype (({0} : Finset (Fin 3)) → ZMod 5) :=
  viewDistOf_uniformOfFintype_eq params3 {0} (by decide) z

-- With `n = t + 1 = 2`, the share of party `1` is a fixed combination of the secret and
-- the share of party `0`.
example : ∃ (a : ZMod 5) (b : ({0} : Finset (Fin 2)) → ZMod 5),
    ∀ (r : Randomness params2) (z : ZMod 5),
      share params2 r z 1 = a * z + ∑ i : ({0} : Finset (Fin 2)), b i * share params2 r z i :=
  exists_share_eq_linear_combination params2 {0} (by decide) 1

-- Zero secrets: the joint view is the point mass on the empty family.
example :
    (uniformOfFintype (Fin 0 → Randomness params3)).map
        (fun R => fun k (i : ({0} : Finset (Fin 3))) => share params3 (R k) (Fin.elim0 k) i) =
      uniformOfFintype (Fin 0 → ({0} : Finset (Fin 3)) → ZMod 5) :=
  map_uniformOfFintype_jointView_eq params3 {0} (by decide) 0 Fin.elim0

-- Two nodes at the points `1` and `2`: the Lagrange weights at zero are `2` and `-1`, so
-- reconstruction returns `2 * σ₀ - σ₁` for every pair of values, which fixes both signs and
-- the order of the nodes.
example (σ : ↥(Finset.univ : Finset (Fin 2)) → ZMod 5) :
    reconstruct params2 Finset.univ σ =
      2 * σ ⟨0, Finset.mem_univ _⟩ - σ ⟨1, Finset.mem_univ _⟩ := by
  rw [reconstruct_eq_sum,
    ← (Equiv.subtypeUnivEquiv (fun x : Fin 2 => Finset.mem_univ x)).symm.sum_comp,
    Fin.sum_univ_two]
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have w0 : params2.point 1 / (params2.point 1 - params2.point 0) = 2 := by decide +kernel
  have w1 : params2.point 0 / (params2.point 0 - params2.point 1) = -1 := by decide +kernel
  simp only [Equiv.subtypeUnivEquiv_symm_apply, e0, e1, Finset.prod_singleton, w0, w1]
  ring

-- The empty coalition: its view is the uniform law on the single empty family, and its
-- reconstruction is the empty sum.
example (z : ZMod 5) :
    viewDistOf (uniformOfFintype (Randomness params3)) (share params3) ∅ z =
      uniformOfFintype ((∅ : Finset (Fin 3)) → ZMod 5) :=
  viewDistOf_uniformOfFintype_eq params3 ∅ (by decide) z

example (σ : (∅ : Finset (Fin 3)) → ZMod 5) : reconstruct params3 ∅ σ = 0 := by
  rw [reconstruct_eq_sum]
  simp

-- Two secrets shared with independent randomness, seen by a coalition of exactly `t = 1`
-- party: the joint view is uniform on the `5 ^ 2 = 25` matrices, for every pair of secrets.
example (a b : ZMod 5) (v : Fin 2 → ({0} : Finset (Fin 3)) → ZMod 5) :
    ((uniformOfFintype (Fin 2 → Randomness params3)).map
        (fun R => fun k (i : ({0} : Finset (Fin 3))) => share params3 (R k) (![a, b] k) i)) v =
      (25 : ENNReal)⁻¹ := by
  rw [map_uniformOfFintype_jointView_eq params3 {0} (by decide) 2 ![a, b],
    Cslib.Probability.PMF.uniformOfFintype_apply]
  simp

/--
info: 'Cslib.Crypto.Protocols.SecretSharing.Shamir.shamir_sharing_properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shamir_sharing_properties

end Cslib.Crypto.Protocols.SecretSharing.Shamir
