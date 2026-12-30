/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Module.FiniteFreeResolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic

/-!
# Tests: modules with a finite free resolution
-/

open CategoryTheory MathlibExt.Algebra

universe u

namespace MathlibExtTest.Algebra.Module.FiniteFreeResolution

section

variable {R : Type u} [Ring R] (M : Type u) [AddCommGroup M] [Module R M]

-- The modules with a finite free resolution of length one are those isomorphic to some `Rᵐ`.
private theorem length_one_iff :
    HasFreeResolution R 1 M ↔ ∃ m : ℕ, Nonempty ((Fin m → R) ≃ₗ[R] M) := by
  constructor
  · rintro ⟨m, f, hf, hk⟩
    have : Subsingleton (LinearMap.ker f) := hk
    have h : LinearMap.ker f = ⊥ := (Submodule.subsingleton_iff_eq_bot).1 this
    exact ⟨m, ⟨.ofBijective f ⟨LinearMap.ker_eq_bot.1 h, hf⟩⟩⟩
  · rintro ⟨m, ⟨e⟩⟩
    refine ⟨m, e.toLinearMap, e.surjective, ?_⟩
    change Subsingleton (LinearMap.ker e.toLinearMap)
    rw [LinearEquiv.ker]
    infer_instance

-- A finite free resolution of length `d + 1` is one of length `d` in the sense of Mathlib.
private theorem length_iff (d : ℕ) : HasFreeResolution R (d + 1) M ↔
    ObjectProperty.hasFiniteResolutionOfLength
    (fun N : ModuleCat.{u} R ↦ Module.Finite R N ∧ Module.Free R N) d (.of R M) := by
  constructor
  · intro h
    induction d generalizing M with
    | zero =>
      obtain ⟨m, ⟨e⟩⟩ := (length_one_iff M).1 h
      exact .zero _ ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
    | succ d ih =>
      obtain ⟨m, f, hf, hk⟩ := h
      exact .succ _ d (LinearMap.shortExact_shortComplexKer hf) ⟨inferInstance, inferInstance⟩
        (ih (LinearMap.ker f) hk)
  · have free (N : ModuleCat.{u} R) (h : Module.Finite R N ∧ Module.Free R N) :
        ∃ m : ℕ, Nonempty ((Fin m → R) ≃ₗ[R] N) := by
      obtain ⟨_, _⟩ := h
      exact ⟨_, ⟨((Module.Free.chooseBasis R N).reindex (Fintype.equivFin _)).equivFun.symm⟩⟩
    have key (N : ModuleCat.{u} R) (n : ℕ) (h : ObjectProperty.hasFiniteResolutionOfLength
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X ∧ Module.Free R X) n N) :
        HasFreeResolution R (n + 1) N := by
      induction h with
      | zero X hX => exact (length_one_iff X).2 (free X hX)
      | succ S n hS h₂ _ ih =>
        obtain ⟨m, ⟨e⟩⟩ := free _ h₂
        refine ⟨m, S.g.hom ∘ₗ e.toLinearMap, hS.moduleCat_surjective_g.comp e.surjective, ?_⟩
        rw [LinearMap.ker_comp, ← (ShortComplex.moduleCat_exact_iff_range_eq_ker S).1 hS.exact]
        exact ih.equiv ((LinearEquiv.ofInjective _ hS.moduleCat_injective_f).trans
          (e.ofSubmodule' _).symm)
    exact key _ _

/-- A module has a finite free resolution exactly if it has a finite resolution, in the sense of
Mathlib, by finitely generated free modules. -/
example : HasFiniteFreeResolution R M ↔ ObjectProperty.hasFiniteResolution
    (fun N : ModuleCat.{u} R ↦ Module.Finite R N ∧ Module.Free R N) (.of R M) := by
  rw [ObjectProperty.hasFiniteResolution_iff]
  constructor
  · rintro ⟨_ | d, h⟩
    · have : Subsingleton M := h
      exact ⟨0, .zero _ ⟨inferInstance, inferInstance⟩⟩
    · exact ⟨d, (length_iff M d).1 h⟩
  · rintro ⟨d, h⟩
    exact ⟨d + 1, (length_iff M d).2 h⟩

end

/-- Not every finitely generated projective module has a finite free resolution: over the product
of two copies of a field with two elements, the first factor has none. -/
example (k : Type) [Field k] (hk : Nat.card k = 2) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (k × k) M), Module.Finite (k × k) M ∧
      Module.Projective (k × k) M ∧ ¬ HasFiniteFreeResolution (k × k) M := by
  let _ : Module (k × k) k := Module.compHom k (RingHom.fst k k)
  let i : k →ₗ[k × k] k × k :=
    { toFun x := (x, 0)
      map_add' x y := Prod.ext rfl (add_zero 0).symm
      map_smul' a x := Prod.ext rfl (mul_zero a.2).symm }
  let p : k × k →ₗ[k × k] k :=
    { toFun := Prod.fst
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hp : Module.Projective (k × k) k := .of_split i p (LinearMap.ext fun _ ↦ rfl)
  refine ⟨k, inferInstance, inferInstance, .of_surjective p Prod.fst_surjective, hp, ?_⟩
  rintro ⟨d, h⟩
  obtain ⟨m, n, ⟨e⟩⟩ := h.exists_prod_equiv hp
  have h1 := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_prod, hk, Nat.card_fin, Nat.card_fin,
    show 2 * 2 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_succ'] at h1
  have := Nat.pow_right_injective le_rfl h1
  omega

end MathlibExtTest.Algebra.Module.FiniteFreeResolution
