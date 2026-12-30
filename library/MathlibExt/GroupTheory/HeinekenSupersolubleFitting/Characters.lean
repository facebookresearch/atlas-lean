/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.NilpotencyClass
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Derived
public import Mathlib.Algebra.Field.ZMod

/-!
# The two characters on the abelianization and the fourfold commutator test
-/

@[expose] public section

namespace HeinekenWitness

open scoped commutatorElement

/-- The first short and reduced long coordinates as a homomorphism to a two-dimensional additive
group. -/
def abCoords : P →* Multiplicative (F × F) where
  toFun x := Multiplicative.ofAdd (x.b, red x.t)
  map_one' := by rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change ((product x y).b, red (product x y).t) = (x.b + y.b, red x.t + red y.t)
    simp [product]

/-- Every pair of field coordinates occurs as an abelian coordinate vector. -/
theorem abCoords_surjective : Function.Surjective abCoords := by
  intro v
  obtain ⟨t, ht⟩ := ZMod.castHom_surjective (by decide : 11 ∣ 121) v.toAdd.2
  exact ⟨⟨v.toAdd.1, 0, 0, t⟩, Multiplicative.toAdd.injective (Prod.ext rfl ht)⟩

/-- The action on the two abelian coordinates has weights `s k ^ 3` and `s k`. -/
theorem action_coords (k : Q) (x : P) : (abCoords (action k x)).toAdd =
    (s k ^ 3 * x.b, s k * red x.t) := Prod.ext rfl (red.map_mul _ _)

/-- A nonidentity element of `Q` has distinct weights on the two abelian coordinates. -/
theorem distinct_characters (k : Q) (hk : k ≠ 1) : s k ^ 3 ≠ s k := by
  exact (by decide : ∀ v : ZMod 5, v ≠ 0 → s (Multiplicative.ofAdd v) ^ 3 ≠
    s (Multiplicative.ofAdd v)) k.toAdd hk

/-- The fourfold commutator starting with `b` and repeating `c` equals the nontrivial element `c ^
11`. -/
theorem nonzero_fourfold : ⁅⁅⁅b, c⁆, c⁆, c⁆ = c ^ 11 ∧ c ^ 11 ≠ 1 := by decide

/-- The kernel of the abelian-coordinate map is exactly the derived subgroup of `P`. -/
theorem ab_kernel : abCoords.ker = commutator P := by
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker _)
  intro x hx
  change Multiplicative.ofAdd (x.b, red x.t) = 1 at hx
  have hv : (x.b, red x.t) = (0, 0) := congrArg Multiplicative.toAdd hx
  have hflag : embedP x ∈ flag 3 := by
    change Same 3 (⟨x, 1⟩ : H) 1
    simp only [Same, Nat.one_le_ofNat, SemidirectProduct.one_right, imp_self, Nat.reduceLeDiff,
      SemidirectProduct.one_left, forall_const, Std.le_refl, IsEmpty.forall_iff, and_self, and_true,
      true_and]
    exact ⟨congrArg Prod.snd hv, congrArg Prod.fst hv⟩
  obtain ⟨u, hu, he⟩ := flag_three_le_derived hflag
  exact SemidirectProduct.inl_injective he ▸ hu

/-- Identify the abelianization of `P` with two copies of the additive residue field. -/
noncomputable def abelianizationEquiv : P ⧸ commutator P ≃* Multiplicative (F × F) :=
  (QuotientGroup.quotientMulEquivOfEq ab_kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective abCoords abCoords_surjective)

private instance instPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- For a nonidentity operator, two abelian coordinate vectors with the same eigenvalue give a
trivial fourfold commutator in the first two slots. -/
theorem fourfold_of_common_eigenvalue (k : Q) (hk : k ≠ 1) (μ : F) (x y z w : P)
    (hx : (abCoords (action k x)).toAdd = (μ * x.b, μ * red x.t))
    (hy : (abCoords (action k y)).toAdd = (μ * y.b, μ * red y.t)) : ⁅⁅⁅x, y⁆, z⁆, w⁆ = 1 := by
  rw [action_coords, Prod.mk.injEq] at hx hy
  apply fourfold_of_cross_eq
  by_cases h : s k ^ 3 = μ
  · have hn : s k ≠ μ := h ▸ (distinct_characters k hk).symm
    have h₁ := (mul_eq_mul_right_iff.mp hx.2).resolve_left hn
    have h₂ := (mul_eq_mul_right_iff.mp hy.2).resolve_left hn
    simp [h₁, h₂]
  · have h₁ := (mul_eq_mul_right_iff.mp hx.1).resolve_left h
    have h₂ := (mul_eq_mul_right_iff.mp hy.1).resolve_left h
    simp [h₁, h₂]

end HeinekenWitness
