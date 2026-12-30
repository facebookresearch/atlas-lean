/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Presheaf.MultilinearStalk
public import MathlibExt.Algebra.Category.ModuleCat.Presheaf.TensorPower

/-!
# Stalks of sectionwise powers

Taking germs commutes with finite tensor and exterior powers of
presheaves of modules. The maps from the stalks apply the germ
map to each factor. The inverses on words use representatives
on a common open neighborhood.
-/

@[expose] public noncomputable section

namespace PresheafOfModules

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf PiTensorProduct

universe u

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (x : X) (n : ℕ)

/-- Let `M` and `P` be modules over a presheaf of commutative rings `R`. Suppose words of length
`n` in `M` generate each section module of `P` and commute with restriction, and words in the
stalk of `M` at `x` generate the stalk-ring module `B`. Assume section maps to `B`, semilinear
over the germ maps, evaluate words on the germs of their entries, and a linear map back to the
stalk of `P` sends these evaluations to the corresponding word germs. Then there is a linear
equivalence from the stalk of `P` to `B` over `R.stalk x` taking every word germ to its
evaluation. -/
theorem exists_word_stalk_equiv (P : PresheafOfModules.{u} (R ⋙ forget₂ _ _))
    {B : Type*} [AddCommGroup B] [Module ↑(R.stalk x) B]
    (p : ∀ U : Opens X, (Fin n → M.obj (op U)) → P.obj (op U))
    (q : (Fin n → ↑(stalk M.presheaf x)) → B)
    (hp : ∀ U, Submodule.span (R.obj (op U)) (Set.range (p U)) = ⊤)
    (hq : Submodule.span (R.stalk x) (Set.range q) = ⊤)
    (h : ∀ {U V : Opens X} (f : V ⟶ U) (a : Fin n → M.obj (op U)),
      P.map f.op (p U a) = p V (fun i => M.map f.op (a i)))
    (t : ∀ (U : Opens X) (u : x ∈ U), P.obj (op U) →ₛₗ[(R.germ U x u).hom] B)
    (ht : ∀ U u a, t U u (p U a) = q (fun i => M.germₛₗ x U u (a i)))
    (g : B →ₗ[R.stalk x] ↑(stalk P.presheaf x))
    (hg : ∀ U u a, g (q (fun i => M.germₛₗ x U u (a i))) = P.germₛₗ x U u (p U a)) :
    ∃ e : ↑(stalk P.presheaf x) ≃ₗ[R.stalk x] B,
      ∀ U u a, e (P.germₛₗ x U u (p U a)) = q (fun i => M.germₛₗ x U u (a i)) := by
  have hn {U V : Opens X} (f : V ⟶ U) (v : x ∈ V) (z : P.obj (op U)) :
      t V v (P.map f.op z) = t U (leOfHom f v) z := by
    have hz := (Submodule.eq_top_iff'.mp (hp U)) z
    induction hz using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨a, rfl⟩ := ha
      erw [h, ht, ht]
      exact congrArg q (funext fun i => germ_res_apply M.presheaf f x v (a i))
    | zero => erw [map_zero (P.map f.op).hom, map_zero, map_zero]
    | add _ _ _ _ ha hb => erw [map_add (P.map f.op).hom, map_add, ha, hb, map_add]
    | smul r a _ ha =>
      erw [P.map_smul, map_smulₛₗ, ha, map_smulₛₗ]
      exact congrArg (· • t U (leOfHom f v) a) (R.germ_res_apply f x v r)
  obtain ⟨e, he⟩ := P.exists_linear_germ x t (fun f v z => hn f v z)
  have he' (U) (u) (a) : e (P.germₛₗ x U u (p U a)) = q (fun i => M.germₛₗ x U u (a i)) :=
    (he U u _).trans (ht U u a)
  refine ⟨LinearEquiv.ofLinearMap e g ?_ ?_, he'⟩
  · refine LinearMap.ext_on_range hq fun v => ?_
    obtain ⟨U, _, u, a, ha⟩ := exists_le_germ_tuple M.presheaf x v (Opens.mem_top x)
    change Fin n → M.obj (op U) at a
    have hv : v = fun i => M.germₛₗ x U u (a i) := funext fun i => (ha i).symm
    change e (g (q v)) = q v
    rw [hv, hg, he']
  · apply LinearMap.ext
    intro m
    obtain ⟨U, u, a, rfl⟩ := exists_germ_eq P.presheaf m
    have hw : (g.comp e).comp (P.germₛₗ x U u) = P.germₛₗ x U u := by
      refine LinearMap.ext_on_range (hp U) fun b => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, he', hg]
    exact LinearMap.congr_fun hw a

/-- The stalk of the sectionwise tensor power identifies with
the tensor power of the stalk, carrying germs of pure tensors
to pure tensors of germs. Use `exists_word_stalk_equiv`,
`PiTensorProduct.span_tprod_eq_top`, and `PiTensorProduct.lift`. -/
theorem exists_tensorStalkEquiv :
    ∃ e : ↑(stalk (tensorPower n M).presheaf x) ≃ₗ[R.stalk x]
      TensorPower (R.stalk x) n ↑(stalk M.presheaf x),
      ∀ (U : Opens X) (h : x ∈ U) (a : Fin n → M.obj (op U)),
        e ((tensorPower n M).germₛₗ x U h (tprod (R.obj (op U)) a)) =
          tprod (R.stalk x) (fun i => M.germₛₗ x U h (a i)) := by
  let P := tensorPower n M
  obtain ⟨w, hw⟩ := M.exists_multilinear_germ x (ι := Fin n)
    (fun U h => (P.germₛₗ x U h).compMultilinearMap (tprod (R.obj (op U)))) (by
      intro U V f h a
      exact (congrArg (P.germₛₗ x V h) (tensorPower_map_tprod n M f.op a).symm).trans
        (germ_res_apply P.presheaf f x h _))
  refine M.exists_word_stalk_equiv x n P (fun U => tprod (R.obj (op U))) (tprod (R.stalk x))
    (fun _ => span_tprod_eq_top) span_tprod_eq_top (fun f => tensorPower_map_tprod n M f.op)
    (fun U h => TensorPower.mapₛₗ n (M.germₛₗ x U h))
    (fun U h => TensorPower.mapₛₗ_tprod n (M.germₛₗ x U h)) (lift w) ?_
  intro U h a
  rw [lift.tprod]
  exact hw U h a

/-- The stalk of the sectionwise exterior power identifies with the
exterior power of the stalk, carrying germs of wedges to wedges of
germs. Apply `exists_word_stalk_equiv` using `exteriorPower.ιMulti_span`
and the universal property of the exterior power. -/
theorem exists_exteriorStalkEquiv :
    ∃ e : ↑(stalk (extPow n M).presheaf x) ≃ₗ[R.stalk x]
      ⋀[↑(R.stalk x)]^n ↑(stalk M.presheaf x),
      ∀ (U : Opens X) (h : x ∈ U) (a : Fin n → M.obj (op U)),
        e ((extPow n M).germₛₗ x U h (exteriorPower.ιMulti (R.obj (op U)) n a)) =
          exteriorPower.ιMulti (R.stalk x) n (fun i => M.germₛₗ x U h (a i)) := by
  let P := extPow n M
  obtain ⟨w, hw⟩ := M.exists_alternating_germ x (ι := Fin n)
    (fun U h => (P.germₛₗ x U h).compMultilinearMap
      (exteriorPower.ιMulti (R.obj (op U)) n).toMultilinearMap) (by
      intro U V f h a
      exact (congrArg (P.germₛₗ x V h) (extPow_map_ιMulti n M f.op a).symm).trans
        (germ_res_apply P.presheaf f x h _)) (by
      intro U h a i j he hij
      exact (congrArg (P.germₛₗ x U h)
        ((exteriorPower.ιMulti (R.obj (op U)) n).map_eq_zero_of_eq a he hij)).trans
          (map_zero _))
  refine M.exists_word_stalk_equiv x n P
    (fun U => exteriorPower.ιMulti (R.obj (op U)) n) (exteriorPower.ιMulti (R.stalk x) n)
    (fun _ => exteriorPower.ιMulti_span _ _ _) (exteriorPower.ιMulti_span _ _ _)
    (fun f => extPow_map_ιMulti n M f.op)
    (fun U h => ExteriorAlgebra.powMapₛₗ n _ (M.germₛₗ x U h))
    (fun U h => ExteriorAlgebra.powMapₛₗ_ιMulti n _ (M.germₛₗ x U h))
    (exteriorPower.alternatingMapLinearEquiv w) ?_
  intro U h a
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact hw U h a

end PresheafOfModules
