/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.VirtualLattice
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The exceptional character on the square quotient

Two integral representations of the symmetry group of a square give the difference
character needed for the larger generalized quaternion groups. Taking this difference
on a group of order eight makes the trace and norm checks finite and independent of
the order of the quaternion group.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open DihedralGroup

private abbrev Plane := Matrix (Fin 2) (Fin 2) ℤ

private def turn : Plane := Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -1 else 1
private def mirror : Plane := Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

private def signMatrix : DihedralGroup 4 → Plane
  | r _ => 1
  | sr _ => mirror

private def planeMatrix : DihedralGroup 4 → Plane
  | r i => turn ^ i.val
  | sr i => mirror * turn ^ i.val

private def signHom : DihedralGroup 4 →* Plane where
  toFun := signMatrix
  map_one' := by decide
  map_mul' := by decide

private def planeHom : DihedralGroup 4 →* Plane where
  toFun := planeMatrix
  map_one' := by decide
  map_mul' := by decide

/-- **Exceptional trace difference on the square group.** For a symmetry $g$ of a square,
subtract the trace of its action on the plane from the trace of the sum of its trivial
and reflection-sign representations. This gives zero at the identity and reflections,
four at the half-turn, and two at either quarter-turn.

Source: Square-quotient form of [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§6, (6.3)–(6.7))][dade1971blocknotes]. -/
@[expose] public def squareDifference : DihedralGroup 4 → ℤ
  | r i => if i = 0 then 0 else if i = 2 then 4 else 2
  | sr _ => 0

private theorem square_trace : ∀ g, squareDifference g =
    (signHom g).trace - (planeHom g).trace := by decide

private noncomputable def complexPlane {A : Type} [Group A] (p : A →* Plane) :
    Representation ℂ A (Fin 2 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp p)

private theorem complexPlane_char {A : Type} [Group A] (p : A →* Plane) (x : A) :
    (complexPlane p).character x = ((p x).trace : ℂ) := by
  change LinearMap.trace ℂ _ (((p x).map (Int.castRingHom ℂ)).toLin') = _
  rw [Matrix.trace_toLin'_eq]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℂ) (p x)).symm

/-- **The square trace difference inflates integrally.** For any homomorphism $q$ from a
finite group $A$ to the symmetry group of a square, the exceptional trace difference
composed with $q$ is an integral combination of the ordinary irreducible characters of $A$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.3)–(6.7) and proof of (6.11))][dade1971blocknotes]. -/
public theorem square_difference_virtual {A : Type} [Group A] [Fintype A]
    (q : A →* DihedralGroup 4) : InCharacterLattice (fun x ↦ (squareDifference (q x) : ℂ)) := by
  obtain ⟨a, ha⟩ := character_in_lattice (complexPlane (signHom.comp q))
  obtain ⟨b, hb⟩ := character_in_lattice (complexPlane (planeHom.comp q))
  refine ⟨fun i ↦ a i - b i, fun x ↦ ?_⟩
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← ha, ← hb, complexPlane_char,
    MonoidHom.comp_apply, square_trace]

/-- **Averages under a surjection.** For a surjection $q:A\to B$ of finite groups and a
complex-valued function $u$ on $B$, the mean of $u\circ q$ on $A$ equals the mean on $B$.

Source: Averaging in the quotient construction of [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§6, proof of (6.11))][dade1971blocknotes]. -/
public theorem mean_of_surjection {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (q : A →* B) (hq : Function.Surjective q) (u : B → ℂ) :
    (Nat.card A : ℂ)⁻¹ * ∑ x, u (q x) = (Nat.card B : ℂ)⁻¹ * ∑ y, u y := by
  have ha (y : B) : ∑ x : A, u (y * q x) = ∑ x : A, u (q x) := by
    obtain ⟨z, rfl⟩ := hq y
    exact Fintype.sum_equiv (Equiv.mulLeft z) _ _ (fun x ↦ congrArg u (q.map_mul z x).symm)
  have hb (x : A) : ∑ y : B, u (y * q x) = ∑ y : B, u y :=
    Fintype.sum_equiv (Equiv.mulRight (q x)) _ _ (fun _ ↦ rfl)
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (y : B) (x : A) ↦
    u (y * q x))
  simp only [ha, hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at h
  field_simp [NeZero.ne (Nat.card A : ℂ), NeZero.ne (Nat.card B : ℂ)]
  linear_combination h

/-- **Moments of the exceptional square character.** For any surjection $q$ of a finite
group onto the symmetries of a square, the inflated trace difference $f$ has mean one and
mean $f(x)f(x^{-1})$ equal to three. It is constant on conjugacy classes and on inverses.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.6)–(6.7) and proof of (6.11))][dade1971blocknotes]. -/
public theorem square_difference_data {A : Type*} [Group A] [Fintype A] (q : A →* DihedralGroup 4)
    (hq : Function.Surjective q) : let f (x : A) := (squareDifference (q x) : ℂ)
    (∀ x y, f (x⁻¹ * y * x) = f y) ∧ (∀ x, f x⁻¹ = f x) ∧
    (Nat.card A : ℂ)⁻¹ * ∑ x, f x = 1 ∧ (Nat.card A : ℂ)⁻¹ * ∑ x, f x * f x⁻¹ = 3 := by
  have hc : ∀ x y : DihedralGroup 4,
      squareDifference (x⁻¹ * y * x) = squareDifference y := by decide
  have hi : ∀ x : DihedralGroup 4, squareDifference x⁻¹ = squareDifference x := by decide
  have hs : ∑ x : DihedralGroup 4, squareDifference x = 8 := by decide
  have ht : ∑ x : DihedralGroup 4, squareDifference x * squareDifference x⁻¹ = 24 := by decide
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · simp only [map_mul, map_inv, hc]
  · simp only [map_inv, hi]
  · rw [mean_of_surjection q hq (fun x ↦ (squareDifference x : ℂ)), ← Int.cast_sum, hs, nat_card]
    norm_num
  · simp only [map_inv]
    rw [mean_of_surjection q hq (fun x ↦ (squareDifference x : ℂ) * (squareDifference x⁻¹ : ℂ))]
    simp only [← Int.cast_mul, ← Int.cast_sum, ht, nat_card]
    norm_num

end MathlibExt.GroupTheory.GlaubermanZStar
