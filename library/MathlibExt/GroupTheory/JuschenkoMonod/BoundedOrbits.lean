/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Data.Fintype.Perm

/-! # Finiteness of groups with uniformly bounded integer orbits

A finitely generated group has only finitely many homomorphisms to a given finite group.
When the group acts faithfully and all orbits embed in the same finite set, its actions
on those orbits separate its elements by such homomorphisms.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

private theorem homs_finite {G F : Type*} [Group G] [Group.FG G] [Monoid F] [Finite F] :
    Finite (G →* F) := by
  obtain ⟨S, hgen, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let fs : Finite S := hfin
  refine Finite.of_injective (fun f : G →* F => fun x : S => f x) fun f g h => ?_
  exact MonoidHom.eq_of_eqOn_dense hgen fun x hx => congrFun h ⟨x, hx⟩

/-- A finitely generated group acting faithfully by integer permutations with a common
bound on the displacement of *all group elements* is finite. -/
theorem finite_of_uniform_displacement {G : Type*} [Group G] [Group.FG G]
    (ρ : G →* Equiv.Perm ℤ) (faithful : Function.Injective ρ) (D : ℕ)
    (bound : ∀ (g : G) (z : ℤ), (ρ g z - z).natAbs ≤ D) : Finite G := by
  let action := MulAction.compHom ℤ ρ
  let orbit (z : ℤ) := MulAction.orbit G z
  have bounds (z : ℤ) (x : orbit z) : z - D ≤ x.val ∧ x.val ≤ z + D := by
    obtain ⟨g, he⟩ := x.property
    change ρ g z = x.val at he
    have h := bound g z
    rw [he] at h
    omega
  let position (z : ℤ) : orbit z ↪ Fin (2 * D + 1) :=
    { toFun x := ⟨(x.val - z + D).toNat, by have h := bounds z x; omega⟩
      inj' := by
        intro x y he
        have hx := bounds z x
        have hy := bounds z y
        have he' := congrArg Fin.val he
        apply Subtype.ext
        change (x.val - z + D).toNat = (y.val - z + D).toNat at he'
        omega }
  let φ (z : ℤ) := (Equiv.Perm.viaEmbeddingHom (position z)).comp (MulAction.toPermHom G (orbit z))
  let Q := Equiv.Perm (Fin (2 * D + 1))
  let homFinite : Finite (G →* Q) := homs_finite
  refine Finite.of_injective (fun g : G => fun f : G →* Q => f g) fun a b he => ?_
  apply faithful
  apply Equiv.ext
  intro z
  have he' := Equiv.Perm.viaEmbeddingHom_injective (position z) (congrFun he (φ z))
  let x : orbit z := ⟨z, MulAction.mem_orbit_self z⟩
  exact congrArg Subtype.val (Equiv.congr_fun he' x)

end MathlibExt.GroupTheory.JuschenkoMonod
