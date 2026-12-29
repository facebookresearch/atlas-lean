/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-!
# A line from Zariski transition functions

The sections are families of regular functions satisfying the transition equations.
On a member of the cover one coordinate determines all the others.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}

/-- A section is a frame on its domain exactly when multiplication by it trivializes
the restriction to that open. -/
theorem Modules.isFrameOn_iff_isIso_smulSectionHom {L : X.Modules} {V : X.Opens}
    (s : Γ(L, V)) : Modules.IsFrameOn s V ↔ IsIso (Modules.smulSectionHom V s) := by
  rw [Modules.Hom.isIso_iff_isIso_app]
  have iff (W : V.toScheme.Opens) :
      IsIso ((Modules.smulSectionHom V s).app W) ↔ Function.Bijective
        (fun a : Γ(X, V.ι ''ᵁ W) => a • L.presheaf.map (homOfLE (V.ι_image_le W)).op s) := by
    have e : ⇑(ConcreteCategory.hom ((Modules.smulSectionHom V s).app W)) =
        (L.restrictAppIso V.ι W).inv ∘
          (fun a : Γ(X, V.ι ''ᵁ W) => a • L.presheaf.map (homOfLE (V.ι_image_le W)).op s) ∘
          (V.ι.appIso W).inv := funext (Modules.smulSectionHom_app_apply V s W)
    rw [ConcreteCategory.isIso_iff_bijective, e,
      Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso _),
      Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso _)]
  refine ⟨fun h W => (iff W).mpr (h (V.ι_image_le W) (V.ι_image_le W)), ?_⟩
  intro h W hw _
  obtain ⟨A, rfl⟩ : ∃ A : V.toScheme.Opens, V.ι ''ᵁ A = W := by
    refine ⟨V.ι ⁻¹ᵁ W, ?_⟩
    apply le_antisymm (V.ι.image_preimage_le W)
    exact fun x hx => ⟨⟨x, hw hx⟩, hx, rfl⟩
  exact (iff _).mp (h _)

/-- A covering family of opens with normalized transition functions on all subopens of
pairwise intersections. The function `change i j` takes coordinates in frame `j` to
coordinates in frame `i`. -/
structure FrameTransitions (U : I → X.Opens) where
  cover : ∀ x : X, ∃ i, x ∈ U i
  change : ∀ (i j : I) {V : X.Opens}, V ≤ U i → V ≤ U j → Γ(X, V)
  res : ∀ (i j : I) {V W : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (h : W ≤ V),
    X.presheaf.map (homOfLE h).op (change i j hi hj) = change i j (h.trans hi) (h.trans hj)
  diag : ∀ (i : I) {V : X.Opens} (hi : V ≤ U i), change i i hi hi = 1
  trans : ∀ (i j k : I) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
    change i j hi hj * change j k hj hk = change i k hi hk

namespace FrameTransitions

variable (t : FrameTransitions U) {V W D : X.Opens}

private abbrev r (h : W ≤ V) := (X.presheaf.map (homOfLE h).op).hom

private lemma rr (h : W ≤ V) (k : D ≤ W) (s : Γ(X, V)) :
    r k (r h s) = r (k.trans h) s := by
  change X.presheaf.map _ (X.presheaf.map _ s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma rid (h : V ≤ V) (s : Γ(X, V)) : r h s = s := by
  change X.presheaf.map (𝟙 _) s = s
  rw [X.presheaf.map_id]
  rfl

private local instance instSectionModule (V W : X.Opens) : Module Γ(X, V) Γ(X, V ⊓ W) :=
  Module.compHom _ (r (inf_le_left : V ⊓ W ≤ V))

private def tuples (V : X.Opens) : Submodule Γ(X, V) (∀ i, Γ(X, V ⊓ U i)) where
  carrier := {s | ∀ (i j : I) (D : X.Opens) (h : D ≤ V) (hi : D ≤ U i) (hj : D ≤ U j),
    r (le_inf h hi) (s i) = t.change i j hi hj * r (le_inf h hj) (s j)}
  zero_mem' := by intro i j D h hi hj; simp
  add_mem' := by
    intro s s' hs hs' i j D h hi hj
    simp only [Pi.add_apply, map_add, hs i j D h hi hj, hs' i j D h hi hj, mul_add]
  smul_mem' := by
    intro a s hs i j D h hi hj
    change r _ (r inf_le_left a * s i) = _ * r _ (r inf_le_left a * s j)
    rw [map_mul, map_mul, rr, rr, hs i j D h hi hj, mul_left_comm]

private def restr (h : W ≤ V) (s : t.tuples V) : t.tuples W :=
  ⟨fun i => r (inf_le_inf_right _ h) (s.val i), by
    intro i j D e hi hj
    rw [rr, rr]
    exact s.property i j D (e.trans h) hi hj⟩

private def pre : X.PresheafOfModules where
  obj V := ModuleCat.of _ (t.tuples V.unop)
  map {V W} f := ModuleCat.ofHom (R := Γ(X, V.unop)) (X := ↥(t.tuples V.unop))
    (Y := (ModuleCat.restrictScalars (r f.unop.le)).obj
      (ModuleCat.of Γ(X, W.unop) (t.tuples W.unop)))
    { toFun := t.restr f.unop.le
      map_add' s s' := by
        apply Subtype.ext
        funext i
        exact map_add (r _) _ _
      map_smul' a s := by
        apply Subtype.ext
        funext i
        change r _ (r inf_le_left a * s.val i) = r inf_le_left (r f.unop.le a) * r _ (s.val i)
        rw [map_mul, rr, rr] }
  map_id V := by
    apply ModuleCat.hom_ext
    ext1 s
    apply Subtype.ext
    funext i
    exact rid _ _
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext1 s
    apply Subtype.ext
    funext i
    exact (rr _ _ _).symm

private lemma glueCoord {J : Type u} (W : J → X.Opens)
    (s : ∀ j, t.tuples (W j))
    (h : ∀ j k, t.restr (inf_le_left : W j ⊓ W k ≤ W j) (s j) =
      t.restr inf_le_right (s k)) (i : I) :
    ∃! x : Γ(X, (⨆ j, W j) ⊓ U i),
      ∀ j, r (inf_le_inf_right _ (le_iSup W j)) x = (s j).val i := by
  refine X.sheaf.existsUnique_gluing' (fun j => W j ⊓ U i) _
    (fun j => homOfLE (inf_le_inf_right _ (le_iSup W j))) (iSup_inf_eq W (U i)).le
    (fun j => (s j).val i) ?_
  intro j k
  let D := W j ⊓ U i ⊓ (W k ⊓ U i)
  have hd : D ≤ (W j ⊓ W k) ⊓ U i :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have e := congrArg (fun v => r hd (v.val i)) (h j k)
  dsimp only [restr] at e
  rw [rr, rr] at e
  exact e

private lemma sheaf : TopCat.Presheaf.IsSheaf
    (X := X) t.pre.presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro J W s h
  change ∀ j k, t.restr (inf_le_left : W j ⊓ W k ≤ W j) (s j) =
    t.restr inf_le_right (s k) at h
  let c := fun i => (t.glueCoord W s h i).choose
  have hc (i : I) := (t.glueCoord W s h i).choose_spec
  have mem : c ∈ t.tuples (iSup W) := by
    intro i j D hd hi hj
    apply X.sheaf.eq_of_locally_eq' (fun k => D ⊓ W k) D (fun _ => homOfLE inf_le_left)
      (by rw [← inf_iSup_eq]; exact le_inf le_rfl hd)
    intro k
    let e : D ⊓ W k ≤ D := inf_le_left
    change r e (r _ (c i)) = r e (t.change i j hi hj * r _ (c j))
    have ec (l : I) (hl : D ≤ U l) :
        r e (r (le_inf hd hl) (c l)) =
          r (le_inf inf_le_right (e.trans hl)) ((s k : t.tuples (W k)).val l) := by
      rw [← (hc l).1 k, rr, rr]
    rw [map_mul, ec i hi, ec j hj, show r e (t.change i j hi hj) = _ from t.res i j hi hj e]
    exact (s k : t.tuples (W k)).property i j _ inf_le_right (e.trans hi) (e.trans hj)
  refine ⟨⟨c, mem⟩, ?_, ?_⟩
  · intro k
    exact Subtype.ext (funext fun i => (hc i).1 k)
  · intro a ha
    apply Subtype.ext
    funext i
    exact (hc i).2 _ fun k =>
      congrArg (fun v : t.tuples (W k) => v.val i) (ha k)

private def bundle : X.Modules := ⟨t.pre, t.sheaf⟩

private def basis (i : I) : Γ(t.bundle, U i) :=
  show ↥(t.tuples (U i)) from
  ⟨fun j => t.change j i inf_le_right inf_le_left, by
    intro j k D h hj hk
    change X.presheaf.map _ (t.change j i _ _) =
      t.change j k hj hk * X.presheaf.map _ (t.change k i _ _)
    rw [t.res, t.res, t.trans]⟩

private lemma coord_basis (i j : I) (hi : V ≤ U i) :
    (t.restr hi (t.basis i)).val j = t.change j i inf_le_right (inf_le_left.trans hi) :=
  t.res j i _ _ _

private lemma isFrame (i : I) : Modules.IsFrameOn (t.basis i) (U i) := by
  intro V hi _
  let get (x : t.tuples V) : Γ(X, V) := r (le_inf le_rfl hi) (x.val i)
  change Function.Bijective (fun a : Γ(X, V) => a • t.restr hi (t.basis i))
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨get, ?_, ?_⟩
  · intro a
    change r _ (r inf_le_left a * (t.restr hi (t.basis i)).val i) = a
    rw [coord_basis, t.diag, mul_one, rr, rid]
  · intro x
    apply Subtype.ext
    funext j
    change r inf_le_left (r (le_inf le_rfl hi) (x.val i)) * (t.restr hi (t.basis i)).val j =
      x.val j
    rw [coord_basis, rr, mul_comm]
    have e := x.property j i (V ⊓ U j) inf_le_left inf_le_right (inf_le_left.trans hi)
    rw [rid] at e
    exact e.symm

private lemma basis_eq (i j : I) (hi : V ≤ U i) (hj : V ≤ U j) :
    t.bundle.presheaf.map (homOfLE hj).op (t.basis j) =
      t.change i j hi hj • t.bundle.presheaf.map (homOfLE hi).op (t.basis i) := by
  apply Subtype.ext
  funext k
  change (t.restr hj (t.basis j)).val k = X.presheaf.map (homOfLE inf_le_left).op
    (t.change i j hi hj) * (t.restr hi (t.basis i)).val k
  rw [coord_basis, coord_basis, t.res, mul_comm, t.trans]

open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- Every normalized system of transition functions on a small open cover gives a line bundle
with a frame on each member. In frame `i`, the coordinate of frame `j` is `change i j`
on each common subopen. -/
theorem exists_line (t : FrameTransitions U) :
    ∃ (L : X.Modules) (_ : IsLineBundle L) (s : ∀ i, Γ(L, U i)),
      (∀ i, Modules.IsFrameOn (s i) (U i)) ∧
      ∀ (i j : I) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
        L.presheaf.map (homOfLE hj).op (s j) =
          t.change i j hi hj • L.presheaf.map (homOfLE hi).op (s i) := by
  refine ⟨t.bundle, ?_, t.basis, t.isFrame, fun i j _ => t.basis_eq i j⟩
  intro x
  obtain ⟨i, hi⟩ := t.cover x
  let f := Modules.smulSectionHom (U i) (t.basis i)
  have : IsIso f := (Modules.isFrameOn_iff_isIso_smulSectionHom _).mp (t.isFrame i)
  exact ⟨U i, hi, ⟨((Modules.restrictFunctorIsoPullback (U i).ι).app _).symm ≪≫
    (asIso f).symm⟩⟩

end FrameTransitions
end AlgebraicGeometry.Scheme
