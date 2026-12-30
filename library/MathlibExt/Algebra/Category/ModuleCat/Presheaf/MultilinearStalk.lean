/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Sheaves.GermTuples
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Multilinear maps on module stalks

For a presheaf of modules over a presheaf of commutative rings,
compatible multisemilinear maps on finite tuples of sections around
a point induce a multilinear map on the stalk. The target is a fixed
module over the stalk ring.
-/

@[expose] public noncomputable section

namespace PresheafOfModules

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf Function

universe u

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (x : X)

/-- Bundle the germ map of a module presheaf as a semilinear map
over the germ map on the rings, by `germ_smul`. -/
def germₛₗ (U : Opens X) (h : x ∈ U) :
    M.obj (op U) →ₛₗ[(R.germ U x h).hom] ↑(stalk M.presheaf x) where
  toFun := germ M.presheaf U x h
  map_add' := map_add (germ M.presheaf U x h).hom
  map_smul' := M.germ_smul x U h

variable {B : Type*} [AddCommGroup B] [Module ↑(R.stalk x) B]

/-- Restriction-compatible multisemilinear functions of a finite
tuple of sections around a point induce a multilinear function of
the corresponding tuple of germs, by `exists_germ_tuple_lift`.
The scalar maps are the ring germ maps to the stalk. -/
theorem exists_multilinear_germ {ι : Type*} [Finite ι]
    (t : ∀ (U : Opens X) (h : x ∈ U),
      (ι → M.obj (op U)) →ₘₛₗ[(R.germ U x h).hom] B)
    (ht : ∀ {U V : Opens X} (f : V ⟶ U) (h : x ∈ V) (a : ι → M.obj (op U)),
      t V h (fun i => M.map f.op (a i)) = t U (leOfHom f h) a) :
    ∃ T : (ι → ↑(stalk M.presheaf x)) →ₘₗ[↑(R.stalk x)] B,
    ∀ (U : Opens X) (h : x ∈ U) (a : ι → M.obj (op U)),
      T (fun i => M.germₛₗ x U h (a i)) = t U h a := by
  obtain ⟨F, hF⟩ := exists_germ_tuple_lift M.presheaf x (ι := ι)
    (fun U h a => t U h a) (fun f h a => ht f h a)
  have he (U : Opens X) (h : x ∈ U) (a : ι → M.obj (op U)) :
      F (M.germₛₗ x U h ∘ a) = t U h a := hF U h a
  refine ⟨{ toFun := F, map_update_add' := ?_, map_update_smul' := ?_ }, hF⟩
  · intro _ v i b c
    obtain ⟨U, h, b, rfl⟩ := exists_germ_eq M.presheaf b
    obtain ⟨V, g, k, c, rfl⟩ := exists_le_germ_eq M.presheaf c h
    obtain ⟨W, l, w, a, ha⟩ := exists_le_germ_tuple M.presheaf x v k
    let d := M.germₛₗ x W w
    have hv : d ∘ a = v := funext ha
    rw [← hv, ← germ_res_apply M.presheaf (homOfLE (l.trans g)) x w b,
      ← germ_res_apply M.presheaf (homOfLE l) x w c]
    change F (update (d ∘ a) i (d _ + d _)) = F (update (d ∘ a) i (d _)) +
      F (update (d ∘ a) i (d _))
    erw [← map_add d, ← comp_update, ← comp_update, ← comp_update, he, he, he,
      MultilinearMap.map_update_add]
  · intro _ v i r b
    obtain ⟨U, h, r, rfl⟩ := R.exists_germ_eq r
    obtain ⟨V, g, k, b, rfl⟩ := exists_le_germ_eq M.presheaf b h
    obtain ⟨W, l, w, a, ha⟩ := exists_le_germ_tuple M.presheaf x v k
    let d := M.germₛₗ x W w
    have hv : d ∘ a = v := funext ha
    rw [← hv, ← R.germ_res_apply (homOfLE (l.trans g)) x w r,
      ← germ_res_apply M.presheaf (homOfLE l) x w b]
    change F (update (d ∘ a) i ((R.germ W x w).hom _ • d _)) =
      (R.germ W x w).hom _ • F (update (d ∘ a) i (d _))
    erw [← map_smulₛₗ d, ← comp_update, ← comp_update, he, he, MultilinearMap.map_update_smul]

/-- A compatible family of semilinear maps on sections around a
point yields a linear map on the stalk. Apply `exists_multilinear_germ`
in arity one using `MultilinearMap.ofSubsingleton`. -/
theorem exists_linear_germ
    (t : ∀ (U : Opens X) (h : x ∈ U), M.obj (op U) →ₛₗ[(R.germ U x h).hom] B)
    (ht : ∀ {U V : Opens X} (f : V ⟶ U) (h : x ∈ V) (a : M.obj (op U)),
      t V h (M.map f.op a) = t U (leOfHom f h) a) :
    ∃ T : ↑(stalk M.presheaf x) →ₗ[R.stalk x] B,
    ∀ (U : Opens X) (h : x ∈ U) (a : M.obj (op U)), T (M.germₛₗ x U h a) = t U h a := by
  obtain ⟨F, hF⟩ := M.exists_multilinear_germ x (B := B) (ι := Unit)
    (fun U h => MultilinearMap.ofSubsingleton _ _ _ () (t U h))
    (fun f h a => ht f h (a ()))
  exact ⟨(MultilinearMap.ofSubsingleton _ _ _ ()).symm F,
    fun U h a => hF U h (fun _ => a)⟩

/-- The descended map of a compatible family of multisemilinear maps
on finite tuples of sections is alternating if the local maps vanish
on repeated arguments. Use `exists_multilinear_germ` and replace one
section in a tuple by another with the same germ. -/
theorem exists_alternating_germ {ι : Type*} [Finite ι]
    (t : ∀ (U : Opens X) (h : x ∈ U),
      (ι → M.obj (op U)) →ₘₛₗ[(R.germ U x h).hom] B)
    (ht : ∀ {U V : Opens X} (f : V ⟶ U) (h : x ∈ V) (a : ι → M.obj (op U)),
      t V h (fun i => M.map f.op (a i)) = t U (leOfHom f h) a)
    (hz : ∀ (U : Opens X) (h : x ∈ U) (a : ι → M.obj (op U)) (i j : ι),
      a i = a j → i ≠ j → t U h a = 0) :
    ∃ T : ↑(stalk M.presheaf x) [⋀^ι]→ₗ[↑(R.stalk x)] B,
    ∀ (U : Opens X) (h : x ∈ U) (a : ι → M.obj (op U)),
      T (fun i => M.germₛₗ x U h (a i)) = t U h a := by
  classical
  obtain ⟨F, hF⟩ := M.exists_multilinear_germ x t ht
  refine ⟨{ F with map_eq_zero_of_eq' := ?_ }, hF⟩
  intro v i j he hij
  obtain ⟨U, _, h, a, ha⟩ := exists_le_germ_tuple M.presheaf x v (Opens.mem_top x)
  change ι → M.obj (op U) at a
  let b : ι → M.obj (op U) := update a i (a j)
  have hb : (fun z => M.germₛₗ x U h (b z)) = v := by
    funext z
    by_cases hzi : z = i
    · subst z
      unfold b
      rw [update_self]
      exact (ha j).trans he.symm
    · unfold b
      rw [update_of_ne hzi]
      exact ha z
  exact (congrArg F hb.symm).trans <| (hF U h b).trans
    (hz U h b i j (by simp [b, hij.symm]) hij)

end PresheafOfModules
