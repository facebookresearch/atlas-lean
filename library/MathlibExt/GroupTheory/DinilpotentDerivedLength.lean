/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination

/-!
# Derived length of products of two nilpotent groups (Kourovka Notebook Problem 5.17)

The counterexample is the central product of two quaternion groups extended by `S₃`.
The three-cycle rotates only the first quaternion factor. The transposition reflects both.
The resulting group of order 192 is a product of an abelian subgroup and a subgroup of class
two. The third derived subgroup contains the shared quaternion sign.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.17 (O. H.
Kegel). UnsolvedMath record UM-00700301 (`KOU-5.17`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DinilpotentDerivedLengthKourovka5Problem17Wanted

open scoped Pointwise commutatorElement

/-- Kourovka 5.17 (O. H. Kegel): if a finite group `G = AB` is the product of subgroups `A` and `B`
nilpotent of classes at most `α` and `β` (`γ_(α+1)(A) = γ_(β+1)(B) = 1`), then
`G^(α + β) = 1`. -/
def dinilpotentDerivedLengthBound : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A B : Subgroup G) (α β : ℕ),
    (A : Set G) * (B : Set G) = Set.univ → A.lowerCentralSeries α = ⊥ →
      B.lowerCentralSeries β = ⊥ → Subgroup.derivedSeries G (α + β) = ⊥

private abbrev F := ZMod 2
private abbrev Plane := F × F

-- In the quaternion normal form ±iˣjʸ this is the exponent of the extra minus sign
-- when multiplying two representatives. Both quaternion factors use the same sign.
private def carry (u v : Plane) : F := u.1 * v.1 + u.2 * v.1 + u.2 * v.2

private structure Body where
  u : Plane
  v : Plane
  z : F
  deriving DecidableEq, Fintype

private def compose (p q : Body) : Body :=
  ⟨p.u + q.u, p.v + q.v, p.z + q.z + carry p.u q.u + carry p.v q.v⟩

private instance : Group Body where
  one := ⟨0, 0, 0⟩
  mul := compose
  inv p := ⟨p.u, p.v, p.z + carry p.u p.u + carry p.v p.v⟩
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_assoc p q r := by
    change compose (compose p q) r = compose p (compose q r)
    simp only [compose, Body.mk.injEq]
    refine ⟨add_assoc .., add_assoc .., ?_⟩
    simp [carry, Prod.fst_add, Prod.snd_add]
    ring

-- Normal form cʳtᵇ in S₃, with tct = c⁻¹.
private structure Motion where
  turns : Fin 3
  flip : Bool
  deriving DecidableEq, Fintype

private instance : Group Motion where
  one := ⟨0, false⟩
  mul s t := ⟨s.turns + (if s.flip then -t.turns else t.turns), s.flip ^^ t.flip⟩
  inv s := ⟨if s.flip then s.turns else -s.turns, s.flip⟩
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide
  inv_mul_cancel := by decide

private def turn (u : Plane) : Plane := (u.2, u.1 + u.2)

private def move (s : Motion) (u : Plane) : Plane :=
  let w := if s.flip then (u.2, u.1) else u
  if s.turns = 0 then w else if s.turns = 1 then turn w else turn (turn w)

private def reflectSign (b : Bool) (u : Plane) : F := if b && u != 0 then 1 else 0

private def reflection (s : Motion) : Motion := ⟨0, s.flip⟩

private def act (s : Motion) (p : Body) : Body :=
  ⟨move s p.u, move (reflection s) p.v, p.z + reflectSign s.flip p.u + reflectSign s.flip p.v⟩

private theorem act_one : ∀ p : Body, act 1 p = p := by decide

private theorem act_comp : ∀ (s t : Motion) (p : Body), act (s * t) p = act s (act t p) := by
  decide +kernel

private theorem move_add : ∀ (s : Motion) (u v : Plane), move s (u + v) = move s u + move s v := by
  decide

private theorem move_carry : ∀ (s : Motion) (u v : Plane),
    carry u v + reflectSign s.flip (u + v) =
      reflectSign s.flip u + reflectSign s.flip v + carry (move s u) (move s v) := by decide

private theorem act_mul (s : Motion) (p q : Body) : act s (p * q) = act s p * act s q := by
  change act s (compose p q) = compose (act s p) (act s q)
  simp only [act, compose, Body.mk.injEq, move_add, true_and]
  have hv := move_carry (reflection s) p.v q.v
  rw [show (reflection s).flip = s.flip from rfl] at hv
  linear_combination move_carry s p.u q.u + hv

private def action : Motion →* MulAut Body where
  toFun s :=
    { toFun := act s
      invFun := act s⁻¹
      left_inv := fun p => by rw [← act_comp, inv_mul_cancel, act_one]
      right_inv := fun p => by rw [← act_comp, mul_inv_cancel, act_one]
      map_mul' := act_mul s }
  map_one' := MulEquiv.ext act_one
  map_mul' s t := MulEquiv.ext (act_comp s t)

private abbrev G := Body ⋊[action] Motion
private instance : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm

-- Present the small subgroups by their normal forms. Closure is checked on the parameters,
-- not by enumerating arbitrary subgroups of the ambient group.
private def fromCoordinates {D : Type} (elt : D → G) (coords : G → D)
    (h₁ : elt (coords 1) = 1)
    (hm : ∀ x y, elt (coords (elt x * elt y)) = elt x * elt y)
    (hi : ∀ x, elt (coords (elt x)⁻¹) = (elt x)⁻¹) : Subgroup G where
  carrier := Set.range elt
  one_mem' := ⟨_, h₁⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, hm x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, hi x⟩

-- A is generated by i in the second quaternion group and the rotation c.
private abbrev AParam := F × F × Fin 3
private def aElt (d : AParam) : G := ⟨⟨0, (d.1, 0), d.2.1⟩, ⟨d.2.2, false⟩⟩
private def aCoords (g : G) : AParam := (g.left.v.1, g.left.z, g.right.turns)
private def A : Subgroup G := fromCoordinates aElt aCoords (by decide) (by decide) (by decide)

-- In B the parities x + y of the two quaternion axes agree, and the motion is 1 or t.
private abbrev BParam := Plane × F × F × Bool
private def bElt (d : BParam) : G :=
  let (u, w, z, t) := d
  ⟨⟨u, (w, u.1 + u.2 + w), z⟩, ⟨0, t⟩⟩
private def bCoords (g : G) : BParam := (g.left.u, g.left.v.1, g.left.z, g.right.flip)
private def B : Subgroup G :=
  fromCoordinates bElt bCoords (by decide) (by decide +kernel) (by decide)

-- The common sign and the diagonal pair (k,k) generate a central subgroup of B
-- containing all its commutators.
private def cElt (d : F × F) : G := ⟨⟨(d.1, d.1), (d.1, d.1), d.2⟩, 1⟩
private def cCoords (g : G) : F × F := (g.left.u.1, g.left.z)
private def C : Subgroup G := fromCoordinates cElt cCoords (by decide) (by decide) (by decide)

-- Remove the rotation, then adjust the second axis by i exactly when parities differ.
private def aPart (g : G) : AParam :=
  let u := move ⟨-g.right.turns, false⟩ g.left.u
  (u.1 + u.2 + g.left.v.1 + g.left.v.2, 0, g.right.turns)

private theorem factorization : (A : Set G) * (B : Set G) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨p, s⟩
  let g : G := ⟨p, s⟩
  let a := aElt (aPart g)
  have hb : bElt (bCoords (a⁻¹ * g)) = a⁻¹ * g :=
    (by decide +kernel : ∀ (p : Body) (s : Motion), let g : G := ⟨p, s⟩;
      let b := (aElt (aPart g))⁻¹ * g; bElt (bCoords b) = b) p s
  exact ⟨a, ⟨_, rfl⟩, a⁻¹ * g, ⟨_, hb⟩, mul_inv_cancel_left a g⟩

private theorem a_class : A.lowerCentralSeries 1 = ⊥ := by
  apply le_antisymm _ bot_le
  change ⁅A, A⁆ ≤ ⊥
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  apply Subgroup.mem_bot.mpr
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    ((by decide : ∀ x y, aElt x * aElt y = aElt y * aElt x) x y)

private theorem b_class : B.lowerCentralSeries 2 = ⊥ := by
  have h : ⁅B, B⁆ ≤ C := by
    apply Subgroup.commutator_le.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, (by decide +kernel : ∀ x y, let z := ⁅bElt x, bElt y⁆; cElt (cCoords z) = z) x y⟩
  apply le_antisymm _ bot_le
  change ⁅⁅B, B⁆, B⁆ ≤ ⊥
  apply Subgroup.commutator_le.mpr
  rintro x hx _ ⟨y, rfl⟩
  obtain ⟨w, rfl⟩ := h hx
  apply Subgroup.mem_bot.mpr
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    ((by decide : ∀ w y, cElt w * bElt y = bElt y * cElt w) w y)

private theorem bracket_mem {n : ℕ} {x y : G} (hx : x ∈ Subgroup.derivedSeries G n)
    (hy : y ∈ Subgroup.derivedSeries G n) : ⁅x, y⁆ ∈ Subgroup.derivedSeries G (n + 1) :=
  Subgroup.commutator_mem_commutator hx hy

private theorem third_ne_bot : Subgroup.derivedSeries G 3 ≠ ⊥ := by
  let j : G := ⟨⟨(0, 1), 0, 0⟩, 1⟩
  let c : G := ⟨1, ⟨1, false⟩⟩
  let t : G := ⟨1, ⟨0, true⟩⟩
  have hj : j ∈ Subgroup.derivedSeries G 0 := Subgroup.mem_top _
  have hc : c ∈ Subgroup.derivedSeries G 0 := Subgroup.mem_top _
  have ht : t ∈ Subgroup.derivedSeries G 0 := Subgroup.mem_top _
  -- These two elements in G'' lift distinct nonzero axes in the first quaternion factor.
  have h₁ := bracket_mem (bracket_mem ht hc) (bracket_mem hc hj)
  have h₂ := bracket_mem (bracket_mem hc ht) (bracket_mem ht hj)
  have h₃ := bracket_mem h₁ h₂
  intro h
  rw [show 0 + 1 + 1 + 1 = 3 by rfl, h, Subgroup.mem_bot] at h₃
  exact (by decide : ⁅⁅⁅t, c⁆, ⁅c, j⁆⁆, ⁅⁅c, t⁆, ⁅t, j⁆⁆⁆ ≠ 1) h₃

/--
Resolved false: the Kourovka Archive answers 5.17 "Not always", citing Cossey and Stonehewer, On the
derived length of finite dinilpotent groups (Bull. London Math. Soc. 30 (1998), 247-250): some
finite `G = AB` with `A`, `B` nilpotent of classes `α`, `β` has `G^(α + β) ≠ 1`. Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.17 (O. H. Kegel);
resolution: J. Cossey and S. E. Stonehewer, On the derived length of finite dinilpotent groups,
Bull. London Math. Soc. 30 (1998), 247-250, Kourovka Archive, Problem 5.17: Not always
(Cossey-Stonehewer), https://doi.org/10.1112/S0024609397004050.
-/
public theorem dinilpotentDerivedLengthBound_refuted : ¬ dinilpotentDerivedLengthBound := by
  intro h
  exact third_ne_bot (h G A B 1 2 factorization a_class b_class)

end MathlibExt.GroupTheory.DinilpotentDerivedLengthKourovka5Problem17Wanted
