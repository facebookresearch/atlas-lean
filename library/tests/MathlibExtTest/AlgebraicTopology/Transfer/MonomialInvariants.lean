/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Borel

/-!
# Tests of the independent-scalar and permutation calculation
-/

noncomputable section
open MonomialTransfer MvPolynomial

namespace MonomialTransferTest

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Q := P (Fin 2) ℚ
private def signs : Diag (Fin 2) ℚ 2 := fun i =>
  if i = 0 then ⟨-1, by change (-1 : ℚˣ)^2 = 1; simp⟩ else 1
private def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private def s : GroupOf (Fin 2) ℚ 2 := SemidirectProduct.inl signs
private def f : GroupOf (Fin 2) ℚ 2 := SemidirectProduct.inr flip

-- Target-index scaling: changing the order of the swap and the sign change is visible at X₁.
example : subst (s * f) (X 1 : Q) = -X 0 ∧ subst (f * s) (X 1 : Q) = X 0 := by
  simp [subst_mul, f, s, AlgHom.comp_apply, pure_scale, pure_rename, scale_X, flip, signs]

-- The symmetric mixed monomial is not diagonal-invariant, despite having even total degree.
example : X 0 * X 1 ∉ fixed (Fin 2) ℚ 2 := by
  intro h
  have eq := ((mem_fixed _).mp h).1 signs
  have ev := congrArg (eval (fun _ : Fin 2 => (1 : ℚ))) eq
  norm_num [map_mul, scale_X, signs] at ev

-- Conversely a product of even powers need not be symmetric; the swap detects this one.
example : X 0 ^ 2 ∉ fixed (Fin 2) ℚ 2 := by
  intro h
  have eq := ((mem_fixed _).mp h).2 flip
  have ev := congrArg (eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) eq
  norm_num [flip] at ev

example : polys ℚ 2 2 (X 0) = X 0 ^ 2 + X 1 ^ 2 := by
  rw [show polys ℚ 2 2 (X 0) = _ from generators_X ..]
  change expand 2 (esymm (Fin 2) ℚ 1) = _
  rw [esymm_one]
  simp [Fin.sum_univ_two]

example : polys ℚ 2 2 (X 1) = X 0 ^ 2 * X 1 ^ 2 := by
  rw [show polys ℚ 2 2 (X 1) = _ from generators_X ..]
  change expand 2 (esymm (Fin 2) ℚ (Fintype.card (Fin 2))) = _
  have e : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide +kernel
  simp [esymm, e, Fin.prod_univ_two]

example : 2 * (polys ℚ 2 2 (X 1)).totalDegree = 8 := (generator_degrees _ _ _ _ (by decide) _).2.2

-- Characteristic divides the group order here, but not the order of the scalar root.
example : (Nat.card (W 3 3 2) : ZMod 3) = 0 := by
  by_contra h; exact (by decide : ¬ 3 < 3) ((tame_order 3 3 2 (by decide)).mp h)

example : Nonempty (FieldPoly 3 3 ≃ₐ[ZMod 3] fixed (Fin 3) (ZMod 3) 2) :=
  ⟨(prime_presentation 3 3 2 (by decide)).choose⟩

example : (Nat.card (W 2 0 1) : ZMod 2) ≠ 0 := (tame_order 2 0 1 (by decide)).mpr (by decide)

example (q : P (Fin 0) ℚ) : q ∈ fixed (Fin 0) ℚ 1 := by
  rw [mem_fixed]; constructor
  · intro a; simpa using scale_expand (d := 1) a q
  · intro σ; have h : σ = 1 := Subsingleton.elim _ _; simp [h]

example (m : ℕ) : Function.Injective (Prufer.stage 5 m) := Prufer.stage_injective _ _

example (x : Prufer.Group 5) : ∃ m a, Prufer.stage 5 m a = x := Prufer.exhaustion 5 x

example (a u : ℤ_[5]) : u • Prufer.stage 5 2 (PadicInt.toZModPow 2 a) =
    Prufer.stage 5 2 (PadicInt.toZModPow 2 u * PadicInt.toZModPow 2 a) := Prufer.stage_scale ..

open SimplicialOrbitTransfer Opposite
open scoped Simplicial

example (x : ((freeSpace (bar (p := 5) (n := 2) (d := 2))).obj (op ⦋0⦌)).V) :
    Function.Injective (fun g : W 5 2 2 => ((freeSpace bar).obj (op ⦋0⦌)).ρ g x) :=
  free_translate ..

example (t : ℕ) (up : H (ZMod 5) (forgetSpace (freeSpace bar)) (2 * t) ≃ₗ[ZMod 5] Input 5 2 t)
    (cov : ∀ (g : W 5 2 2) z, (up (moved (freeSpace bar) _ (2 * t) g z)).val =
      subst g⁻¹ (up z).val) :
    ∃ e : H (ZMod 5) (borelModel 5 2 2) (2 * t) ≃ₗ[ZMod 5] Output 5 2 2 t,
      ∀ z, polys (ZMod 5) 2 2 (e z).val = (up (restriction (freeSpace bar) _ _ z)).val :=
  borel_coordinates t (by decide) (by decide) up cov

end MonomialTransferTest
