/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.ExampleGroup
import Mathlib.Tactic.IntervalCases

/-!
# The two classes in the specified character

The norms of the two coordinates give a three-element quotient of the multiplier action.
This separates the two classes without listing elements of the semidirect product.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

private def residueMap : CoordinateRingˣ →* (ZMod 7 × ZMod 19)ˣ :=
  Units.map <| MonoidHom.prodMap ((powMonoidHom 2).comp QuadraticAlgebra.norm)
    ((powMonoidHom 6).comp QuadraticAlgebra.norm)

private def residueGenerator : (ZMod 7 × ZMod 19)ˣ :=
  ⟨(2, 7), (4, 11), by decide, by decide⟩

private theorem residue_le :
    multiplierComplement ≤ (Subgroup.zpowers residueGenerator).comap residueMap := by
  rw [multiplierComplement, Subgroup.closure_le]
  intro u hu
  rcases hu with rfl | rfl | hu
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · obtain rfl : u = alpha * beta := hu
    exact ⟨1, by decide⟩

private theorem beta_sq_not_mem : beta ^ 2 ∉ multiplierComplement := by
  intro h
  obtain ⟨j, hj⟩ := residue_le h
  change residueGenerator ^ j = residueMap (beta ^ 2) at hj
  have hord : orderOf residueGenerator = 3 := orderOf_eq_prime (by decide) (by decide)
  rw [← zpow_mod_orderOf, hord] at hj
  have hlt : j % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have hle : 0 ≤ j % 3 := Int.emod_nonneg _ (by decide)
  change residueGenerator ^ (j % 3) = residueMap (beta ^ 2) at hj
  generalize hk : j % 3 = k at hj hlt hle
  interval_cases k <;> exact absurd hj (by decide)

/-- **Second supported class.** The vector $e=(1,Y^2)$, with $Y^2-Y+2=0$ over $\mathbb F_{19}$,
is viewed as an element of the additive normal subgroup of the semidirect product.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A)][eisele-margolis2018zassenhaus]. -/
@[expose] public def secondVector : ExampleGroup :=
  SemidirectProduct.inl (Multiplicative.ofAdd ((beta ^ 2 : CoordinateRingˣ) : CoordinateRing))

/-- **Distinct supported classes.** In the concrete semidirect product the diagonal vector
$d=(1,1)$ is not conjugate to $e=(1,Y^2)$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.5(3) and proof of Theorem A)][eisele-margolis2018zassenhaus]. -/
public theorem not_isConj_diagonal_secondVector : ¬ IsConj diagonal secondVector := by
  rintro h
  obtain ⟨y, hy⟩ := isConj_iff.mp h
  have he := congrArg (fun z : ExampleGroup ↦ z.left.toAdd) (mul_inv_eq_iff_eq_mul.mp hy)
  change y.left.toAdd + (y.right.val : CoordinateRing) * 1 =
    ((beta ^ 2 : CoordinateRingˣ) : CoordinateRing) + (1 : CoordinateRing) * y.left.toAdd at he
  rw [mul_one, one_mul, add_comm _ y.left.toAdd, add_right_inj] at he
  exact beta_sq_not_mem (Units.ext he ▸ y.right.property)

/-- **Seven-plane diagonal slice.** For $z=x+yX\in\mathbb F_{49}$, write $b(z)$ for the normal
vector $(z,1)$ in $G$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A)][eisele-margolis2018zassenhaus]. -/
@[expose] public def sevenSlice (z : ZMod 7 × ZMod 7) : ExampleGroup :=
  SemidirectProduct.inl (Multiplicative.ofAdd (⟨z.1, z.2⟩, 1))

/-- **Seven-plane orbit test.** A vector $(x+yX,1)$ belongs to the diagonal class precisely when
$(x^2+xy+3y^2)^2=1$ in $\mathbb F_7$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.5 and proof of Theorem A)][eisele-margolis2018zassenhaus]. -/
public theorem diagonal_class_sevenSlice {z : ZMod 7 × ZMod 7} :
    IsConj diagonal (sevenSlice z) ↔ (z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2) ^ 2 = 1 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := isConj_iff.mp h
    have he := congrArg (fun v : ExampleGroup ↦ v.left.toAdd) (mul_inv_eq_iff_eq_mul.mp hy)
    change y.left.toAdd + (y.right.val : CoordinateRing) * 1 =
      (⟨z.1, z.2⟩, 1) + (1 : CoordinateRing) * y.left.toAdd at he
    rw [mul_one, one_mul, add_comm _ y.left.toAdd, add_right_inj] at he
    obtain ⟨j, hj⟩ := residue_le y.right.property
    change residueGenerator ^ j = residueMap y.right.val at hj
    have hord : orderOf residueGenerator = 3 := orderOf_eq_prime (by decide) (by decide)
    rw [← zpow_mod_orderOf, hord] at hj
    have hv := congrArg (fun u : (ZMod 7 × ZMod 19)ˣ ↦ u.val) hj
    change (↑(residueGenerator ^ (j % 3)) : ZMod 7 × ZMod 19) =
      ((QuadraticAlgebra.norm (y.right.val : CoordinateRing).1) ^ 2,
        (QuadraticAlgebra.norm (y.right.val : CoordinateRing).2) ^ 6) at hv
    rw [he] at hv
    have hlt := Int.emod_lt_of_pos j (by decide : (0 : ℤ) < 3)
    have hle := Int.emod_nonneg j (by decide : (3 : ℤ) ≠ 0)
    generalize hk : j % 3 = k at hv hlt hle
    have hsecond := congrArg Prod.snd hv
    simp only [map_one, one_pow] at hsecond
    interval_cases k
    · have hfirst := congrArg Prod.fst hv
      change (1 : ZMod 7) = (z.1 * z.1 + 1 * z.1 * z.2 - (-3) * z.2 * z.2) ^ 2 at hfirst
      rw [← hfirst.symm]
      ring
    · exact absurd hsecond (by decide)
    · exact absurd hsecond (by decide)
  · intro h
    have cover : ∀ x y : ZMod 7, (x ^ 2 + x * y + 3 * y ^ 2) ^ 2 = 1 →
        ∃ k : Fin 16, (((alpha ^ 3) ^ k.val : CoordinateRingˣ) : CoordinateRing) =
          (⟨x, y⟩, 1) := by decide
    obtain ⟨k, hk⟩ := cover z.1 z.2 h
    let m : multiplierComplement := ⟨(alpha ^ 3) ^ k.val,
      Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _⟩
    apply isConj_iff.mpr
    refine ⟨SemidirectProduct.inr m, mul_inv_eq_iff_eq_mul.mpr (SemidirectProduct.ext ?_ ?_)⟩
    · change 0 + ((m.val : CoordinateRing) * 1) = (⟨z.1, z.2⟩, 1) + 1 * 0
      simpa only [zero_add, mul_one, mul_zero, add_zero] using hk
    · simp [diagonal, sevenSlice]

end MathlibExt.GroupTheory.ZassenhausConjecture
