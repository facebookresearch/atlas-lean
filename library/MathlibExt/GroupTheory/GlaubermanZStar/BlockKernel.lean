/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The kernel on a central summand of the group algebra

An involution acting by left translation pairs up the coefficients of every element it
fixes. Such an element cannot have augmentation one in residue characteristic two.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing

variable {R G : Type*} [CommRing R] [Group G]

/-- **Left stabilizer in the group algebra.** For $e\in R[G]$, with $R$ a commutative ring and
$G$ a group, this is the subgroup consisting of all $g\in G$ for which $ge=e$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, proof of Proposition 13.28)][dade1971blocknotes]. -/
@[expose] public def leftStabilizer (e : MonoidAlgebra R G) : Subgroup G where
  carrier := {g | of R G g * e = e}
  one_mem' := by
    change of R G 1 * e = e
    rw [map_one, one_mul]
  mul_mem' {x y} hx hy := by
    change of R G x * e = e at hx
    change of R G y * e = e at hy
    change of R G (x * y) * e = e
    rw [map_mul, mul_assoc, hy, hx]
  inv_mem' {x} hx := by
    change of R G x * e = e at hx
    change of R G x⁻¹ * e = e
    calc
      of R G x⁻¹ * e = of R G x⁻¹ * (of R G x * e) := congrArg _ hx.symm
      _ = e := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem normal_leftStabilizer {e : MonoidAlgebra R G}
    (he : e ∈ Subalgebra.center R (MonoidAlgebra R G)) : (leftStabilizer e).Normal where
  conj_mem x hx g := by
    have hc := Subalgebra.mem_center_iff.mp he
    change of R G x * e = e at hx
    change of R G (g * x * g⁻¹) * e = e
    rw [map_mul, map_mul, mul_assoc, mul_assoc, hc (of R G g⁻¹), ← mul_assoc (of R G x), hx,
      ← mul_assoc, hc (of R G g), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- **Odd stabilizer of a normalized central element.** Suppose $G$ is finite and the
commutative local ring $R$ has residue characteristic two. If $e\in R[G]$ is central and
has augmentation one, the subgroup of elements $g$ satisfying $ge=e$ is normal of odd order.
No primitivity or idempotence of $e$ is necessary for this direction.

Source: Kernel bound related to [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§13, Proposition 13.28)][dade1971blocknotes]. -/
public theorem normal_odd_leftStabilizer [Finite G] [IsLocalRing R] [CharP (ResidueField R) 2]
    {e : MonoidAlgebra R G} (he : e ∈ Subalgebra.center R (MonoidAlgebra R G))
    (haug : lift R R G 1 e = 1) :
    (leftStabilizer e).Normal ∧ Odd (Nat.card (leftStabilizer e)) := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  refine ⟨normal_leftStabilizer he, Nat.not_even_iff_odd.mp fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp h)
  have hs' := orderOf_eq_prime_iff.mp hs
  let u : G := s.1
  have huu : u * u = 1 := congrArg Subtype.val (show s * s = 1 by simpa [sq] using hs'.1)
  have hne : u ≠ 1 := fun hu ↦ hs'.2 (Subtype.ext hu)
  have hfix (g : G) : e.coeff (u * g) = e.coeff g := by
    have hf : of R G u * e = e := s.2
    have hcoeff := congrArg (fun a : MonoidAlgebra R G ↦ a.coeff (u * g)) hf
    simpa [of_apply] using hcoeff.symm
  let c (g : G) := residue R (e.coeff g)
  have hz : ∑ g : G, c g = 0 := by
    apply Finset.sum_ninvolution (u * ·)
    · intro g
      simp [c, hfix, CharTwo.add_self_eq_zero]
    · exact fun g _ hg ↦ hne (mul_right_cancel (hg.trans (one_mul g).symm))
    · exact fun g ↦ Finset.mem_univ _
    · exact fun g ↦ by rw [← mul_assoc, huu, one_mul]
  have ha : ∑ g : G, e.coeff g = 1 := by
    simpa [lift_apply, Finsupp.sum_fintype] using haug
  have ha' := congrArg (residue R) ha
  rw [map_sum, map_one] at ha'
  exact zero_ne_one (hz.symm.trans ha')

end MathlibExt.GroupTheory.GlaubermanZStar
