/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Finite tuples of germs

For an Abelian-group-valued presheaf, tuples of germs with finite
index type have representatives on a common neighborhood. A function
of such tuples of sections compatible with restriction therefore
defines a function of tuples of germs.
-/

@[expose] public noncomputable section

namespace TopCat.Presheaf

open CategoryTheory TopologicalSpace Opposite

universe u

variable {X : TopCat.{u}} (P : X.Presheaf Ab.{u}) (x : X) {ι : Type*} [Finite ι]

/-- For a presheaf of abelian groups, a finite family of germs at `x`, and an open neighborhood
`U` of `x`, there exist an open neighborhood `V` of `x` contained in `U` and sections over
`V` representing all the given germs. -/
theorem exists_le_germ_tuple (v : ι → P.stalk x) {U : Opens X} (h : x ∈ U) :
    ∃ V ≤ U, ∃ (k : x ∈ V) (a : ι → P.obj (op V)), ∀ i, P.germ V x k (a i) = v i := by
  choose W hw a ha using fun i => P.exists_germ_eq (v i)
  let V := U ⊓ ⨅ i, W i
  have hV : x ∈ V := by
    refine ⟨h, ?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hw
  let f (i) : V ⟶ W i := homOfLE (inf_le_right.trans (iInf_le W i))
  refine ⟨V, inf_le_left, hV, fun i => P.map (f i).op (a i), fun i => ?_⟩
  exact (P.germ_res_apply (f i) x hV (a i)).trans (ha i)

/-- If two finite tuples of sections have the same germs, they
agree on a common neighborhood. Apply `germ_eq` in each component
and take the finite intersection by `Opens.coe_iInf`. -/
theorem germ_tuple_eq {U V : Opens X} (h : x ∈ U) (k : x ∈ V)
    (a : ι → P.obj (op U)) (b : ι → P.obj (op V))
    (he : ∀ i, P.germ U x h (a i) = P.germ V x k (b i)) :
    ∃ (W : Opens X) (_ : x ∈ W) (f : W ⟶ U) (g : W ⟶ V),
      (fun i => P.map f.op (a i)) = fun i => P.map g.op (b i) := by
  choose T ht p q hp using fun i => P.germ_eq x h k (a i) (b i) (he i)
  let W := (U ⊓ V) ⊓ ⨅ i, T i
  have hW : x ∈ W := by
    refine ⟨⟨h, k⟩, ?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr ht
  let f : W ⟶ U := homOfLE (inf_le_left.trans inf_le_left)
  let g : W ⟶ V := homOfLE (inf_le_left.trans inf_le_right)
  refine ⟨W, hW, f, g, ?_⟩
  funext i
  let l : W ⟶ T i := homOfLE (inf_le_right.trans (iInf_le T i))
  rw [Subsingleton.elim f (l ≫ p i), Subsingleton.elim g (l ≫ q i),
    op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hp]

/-- A family of functions on finite tuples of sections of an abelian
presheaf that is unchanged by restriction around a point descends
to a function on tuples of germs at that point. -/
theorem exists_germ_tuple_lift {B : Type*}
    (t : ∀ U : Opens X, x ∈ U → (ι → P.obj (op U)) → B)
    (ht : ∀ {U V : Opens X} (f : V ⟶ U) (h : x ∈ V) (a : ι → P.obj (op U)),
      t V h (fun i => P.map f.op (a i)) = t U (leOfHom f h) a) :
    ∃ T : (ι → P.stalk x) → B, ∀ (U : Opens X) (h : x ∈ U) (a : ι → P.obj (op U)),
      T (fun i => P.germ U x h (a i)) = t U h a := by
  choose V _ k a ha using fun v : ι → P.stalk x =>
    P.exists_le_germ_tuple x v (Opens.mem_top x)
  refine ⟨fun v => t (V v) (k v) (a v), fun U h b => ?_⟩
  let v := fun i => P.germ U x h (b i)
  obtain ⟨W, w, f, g, he⟩ := P.germ_tuple_eq x (k v) h (a v) b (ha v)
  exact (ht f w (a v)).symm.trans ((congrArg (t W w) he).trans (ht g w b))

end TopCat.Presheaf
