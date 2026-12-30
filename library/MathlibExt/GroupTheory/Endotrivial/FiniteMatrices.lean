/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# An idempotent with prescribed matrix properties

In prime characteristic a finite character image and scalars from the prime field
generate a finite algebra. Matrix multiplication over this algebra lets us preserve
specified properties while passing to an idempotent.
-/

@[expose] public section

namespace Endotrivial

/-- Let a multiplicatively closed property of finite square matrices over a field
of prime characteristic hold for a matrix whose entries are values of one character
of a finite group, scaled by the inverse of a common natural number. Then it holds
for an idempotent matrix. Apply `exists_idempotent_in_compact_subsemigroup` with
the discrete topology on matrices. -/
theorem character_idempotent {X H k : Type*} [Fintype X] [Group H] [Finite H] [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (χ : H →* kˣ) (n : ℕ)
    (P : Matrix X X k → Prop) (hm : ∀ A B, P A → P B → P (A * B))
    (A : Matrix X X k) (ha : P A) (he : ∀ i j, ∃ h, A i j = (n : k)⁻¹ * ↑(χ h)) :
    ∃ B, P B ∧ B * B = B := by
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  let R := Algebra.adjoin (ZMod p) (Set.range fun h => (χ h : k))
  have : Module.Finite (ZMod p) R := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    rintro _ ⟨h, rfl⟩
    apply IsIntegral.of_pow (n := Nat.card H) Nat.card_pos
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact isIntegral_one
  have : Finite R := Module.finite_of_finite (ZMod p)
  let T := {B : Matrix X X k | P B ∧ ∀ i j, B i j ∈ R}
  have ht : T.Finite := by
    refine Finite.of_injective (fun B : T => fun i j => (⟨B.val i j, B.2.2 i j⟩ : R)) ?_
    exact fun _ _ h => Subtype.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrFun h i) j))
  have hA : A ∈ T := by
    refine ⟨ha, fun i j => ?_⟩
    obtain ⟨h, hh⟩ := he i j
    rw [hh]
    exact R.mul_mem (by simpa using R.algebraMap_mem ((n : ZMod p)⁻¹))
      (Algebra.subset_adjoin ⟨h, rfl⟩)
  have mul : ∀ B ∈ T, ∀ C ∈ T, B * C ∈ T := by
    intro B hb C hc
    refine ⟨hm B C hb.1 hc.1, fun i j => ?_⟩
    rw [Matrix.mul_apply]
    exact R.sum_mem fun l _ => R.mul_mem (hb.2 i l) (hc.2 l j)
  let : TopologicalSpace (Matrix X X k) := ⊥
  have : DiscreteTopology (Matrix X X k) := ⟨rfl⟩
  obtain ⟨B, hb, e⟩ := exists_idempotent_in_compact_subsemigroup
    (fun _ => continuous_of_discreteTopology) T ⟨A, hA⟩ ht.isCompact mul
  exact ⟨B, hb.1, e⟩

end Endotrivial
