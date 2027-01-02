/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakShear

/-!
# A Sylow-invariant direct decomposition of the concrete central quotient power
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key (PQ)
open Subgroup hiding commutator
open scoped Pointwise
variable {ι : Type*} [Finite ι] [DecidableEq ι]
private instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The orbit of the unordered coordinate decomposition under all automorphisms of the direct
power. -/
abbrev orbit (ι : Type*) [DecidableEq ι] := MulAction.orbit (MulAut (V ι)) (axes ι)

/-- Central shears alone generate the full automorphism orbit of the coordinate decomposition. -/
theorem orbit_eq_shear : orbit ι = MulAction.orbit (shears ι) (axes ι) := by
  ext D; constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨m, hfix, hq⟩ := monomial_mod_center e
    have h : e * m⁻¹ ∈ shears ι := fun x i => (hq (m.symm x) i).trans (by rw [m.apply_symm_apply])
    have hs : m • axes ι = axes ι := hfix
    refine ⟨⟨_, h⟩, ?_⟩
    change (e * m⁻¹) • axes ι = _
    rw [← hs, mul_smul, inv_smul_smul, hs]
  · rintro ⟨e, rfl⟩; exact ⟨e.val, rfl⟩

/-- The number of decompositions in the orbit of the standard axes is a power of eleven. -/
theorem orbit_card_power : ∃ n : ℕ, Nat.card (orbit ι) = 11 ^ n := by
  rw [orbit_eq_shear]; exact shear_pgroup.card_orbit _

/-- For every five-group acting on a finite direct power of `P / Z(P)`, an automorphic image
of the coordinate decomposition is invariant as an unordered family. The automorphism may be
chosen to act trivially modulo the center. -/
theorem stable_family {Q : Type*} [Group Q] (hQ : IsPGroup 5 Q) (ρ : Q →* MulAut (V ι)) :
    ∃ e : shears ι, ∀ g : Q, ρ g • (e.val • axes ι) = e.val • axes ι := by
  let instAct : MulAction Q (orbit ι) := MulAction.compHom (orbit ι) ρ
  obtain ⟨n, hn⟩ := orbit_card_power (ι := ι)
  obtain ⟨D, hD⟩ := hQ.nonempty_fixed_point_of_prime_not_dvd_card (orbit ι) (by
    rw [hn]; intro h; exact (by decide : ¬5 ∣ 11) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h))
  have hmem : D.val ∈ MulAction.orbit (shears ι) (axes ι) := (orbit_eq_shear (ι := ι)) ▸ D.property
  obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.mp hmem
  refine ⟨e, fun g => ?_⟩
  change e.val • axes ι = D.val at he
  rw [he]
  exact congrArg Subtype.val (hD g)

end HeinekenWitness.Remak
