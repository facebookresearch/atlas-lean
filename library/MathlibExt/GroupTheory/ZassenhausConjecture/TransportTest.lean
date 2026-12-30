/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.PlaneTransport
public import MathlibExt.GroupTheory.ZassenhausConjecture.Interchange

/-!
# Concrete tests for transport and equality of assignments

All tests are in the two coordinate fields. Their soundness follows by mapping the plane
identities into the abelian normal subgroup and then into the group ring.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

private abbrev K := QuadraticAlgebra (ZMod 7) (-3) 1
private abbrev L := QuadraticAlgebra (ZMod 19) (-2) 1
private abbrev N := Multiplicative CoordinateRing
private abbrev v₇ (m : multiplierComplement) := Units.map (MonoidHom.fst K L) m.val
private abbrev v₁₉ (m : multiplierComplement) := Units.map (MonoidHom.snd K L) m.val

private theorem square₇ (m : multiplierComplement) : (multiplierAction m).toMonoidHom.comp
    firstPlane = firstPlane.comp (planeAut (v₇ m)).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  apply Multiplicative.toAdd.injective
  exact Prod.ext rfl (mul_zero _)

private theorem square₁₉ (m : multiplierComplement) : (multiplierAction m).toMonoidHom.comp
    secondPlane = secondPlane.comp (planeAut (v₁₉ m)).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  apply Multiplicative.toAdd.injective
  exact Prod.ext (mul_zero _) rfl

private theorem square_map {A B : Type*} [Group A] [Group B] (m : B →* B) (v : A →* A)
    (f : A →* B) (hf : m.comp f = f.comp v) (x : MonoidAlgebra ℚ A) :
    mapDomainRingHom ℚ m (mapDomainRingHom ℚ f x) =
      mapDomainRingHom ℚ f (mapDomainRingHom ℚ v x) := by
  rw [← RingHom.comp_apply, ← mapDomainRingHom_comp, hf, mapDomainRingHom_comp, RingHom.comp_apply]

/-- **Two-plane transport test.** A multiplier must send the selected direction of the first plane
to its target and do the same in the second. The test checks both directions using the two
coefficients of their defining functionals over $\mathbb F_7$ and $\mathbb F_{19}$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, multiplier action; explicit test proved here)][eisele-margolis2018zassenhaus]. -/
@[expose] public def blockOK (v : CoordinateRing) (i j : PlaneBlockIndex) : Bool :=
  directionOK v.1 i.1 j.1 && directionOK v.2 i.2 j.2

/-- **Soundness of the two-plane test.** A positive transport test for $m:i\to j$ implies the
induced automorphism of the normal group algebra sends $E_i$ to $E_j$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; transport proof here)][eisele-margolis2018zassenhaus]. -/
public theorem blockOK_sound (m : multiplierComplement) {i j : PlaneBlockIndex}
    (hv : blockOK m.val.val i j) :
    mapDomainRingHom ℚ (multiplierAction m).toMonoidHom (normalBlock i) = normalBlock j := by
  obtain ⟨h₇, h₁₉⟩ := Bool.and_eq_true_iff.mp hv
  rw [normalBlock, map_mul, square_map _ _ _ (square₇ m), square_map _ _ _ (square₁₉ m),
    transport_planeBlock (v₇ m) h₇, transport_planeBlock (v₁₉ m) h₁₉]
  rfl

/-- **Equality test for two offsets.** At a given pair of slots, two normal-subgroup vectors
have the same effect when their line functionals have equal values in both $\mathbb F_7$ and
$\mathbb F_{19}$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; explicit coset test here)][eisele-margolis2018zassenhaus]. -/
@[expose] public def sameAt (i : PlaneBlockIndex) (x y : Multiplicative CoordinateRing) : Bool :=
  decide (lineValue i.1 (x.toAdd.1.re, x.toAdd.1.im) = lineValue i.1 (y.toAdd.1.re, y.toAdd.1.im) ∧
    lineValue i.2 (x.toAdd.2.re, x.toAdd.2.im) = lineValue i.2 (y.toAdd.2.re, y.toAdd.2.im))

private theorem split_normal (x : N) :
    firstPlane (.ofAdd (x.toAdd.1.re, x.toAdd.1.im)) *
      secondPlane (.ofAdd (x.toAdd.2.re, x.toAdd.2.im)) = x := by
  apply Multiplicative.toAdd.injective
  exact Prod.ext (add_zero _) (zero_add _)

private theorem split_term (a : PlaneBlockIndex) (x : N) : normalBlock a * of ℚ N x =
    mapDomainRingHom ℚ firstPlane (planeBlock (ZMod 7) a.1 *
      single (Multiplicative.ofAdd (x.toAdd.1.re, x.toAdd.1.im)) 1) *
    mapDomainRingHom ℚ secondPlane (planeBlock (ZMod 19) a.2 *
      single (Multiplicative.ofAdd (x.toAdd.2.re, x.toAdd.2.im)) 1) := by
  simp only [normalBlock, map_mul]
  rw [mul_mul_mul_comm ((mapDomainRingHom ℚ firstPlane) _)]
  congr 1
  change single x 1 = mapDomain firstPlane (single _ _) * mapDomain secondPlane (single _ _)
  rw [mapDomain_single, mapDomain_single, single_mul_single, one_mul, split_normal]

/-- **Equal assignments give equal ring elements.** If the normal vectors in two assignments
agree under both slot functionals, they define the same element of $\mathbb Q[G]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; coset proof here)][eisele-margolis2018zassenhaus]. -/
public theorem translation_eq_of_sameAt {n t : PlaneBlockIndex → Multiplicative CoordinateRing}
    (ht : ∀ i, sameAt i (n i) (t i)) : blockTranslation n = blockTranslation t := by
  apply congrArg (mapDomainRingHom ℚ (SemidirectProduct.inl : N →* ExampleGroup))
  simp only [combineBlocks, MonoidHom.coe_mk, OneHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨h₇, h₁₉⟩ := of_decide_eq_true (ht i)
  rw [split_term, split_term, planeBlock_shift_eq _ h₇, planeBlock_shift_eq _ h₁₉]

end MathlibExt.GroupTheory.ZassenhausConjecture
