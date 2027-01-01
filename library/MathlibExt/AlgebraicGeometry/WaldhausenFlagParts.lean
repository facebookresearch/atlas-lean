/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenFlagRows
public import MathlibExt.CategoryTheory.FunctorMix
public import MathlibExt.CategoryTheory.Abelian.ArtinReesExtensionCategory
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.LastPart
public import MathlibExt.AlgebraicTopology.StableInfinityMultiSConstruction

/-!
# Flags over a fixed flag

Let `F` be a functor between abelian categories and `W` an exact flag in its target. The exact flags
in the source with an identification of their image under `F` with a restriction of `W` form a
simplicial set over a standard simplex. The extensions of such a flag by vertices over the last
vertex of `W` map to the nerve of the category of extensions, with fixed image, of the last object
of its first row.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees SSet.OrdinalSum
open MathlibExt.AlgebraicTopology.StableInfinityMultiSConstruction (interval_eq_of_endpoints)

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  (P : ObjectProperty C) {Q : ObjectProperty D} (F : C ⥤ D) {m : ℕ} (W : SLevel Q m)

/-- A flag over the exact flag `W`: a monotone sequence of vertices of `W`, an exact flag in the
source of `F` with objects in `P`, and an isomorphism from its image under `F` to the restriction of
`W` to these vertices. -/
structure FlagPart (k : SimplexCategory) where
  /-- The operator. -/
  vertex : Fin (k.len + 1) →o Fin (m + 1)
  /-- The flag of the source. -/
  flag : SLevel P k.len
  /-- The identification of its image. -/
  iso : flag.obj ⋙ F ≅ restriction vertex W.obj

variable {P F W}

/-- The restriction of a flag over `W` along a simplicial operator. -/
def FlagPart.res {k l : SimplexCategory} (s : FlagPart P F W k) (θ : l ⟶ k) :
    FlagPart P F W l where
  vertex := s.vertex.comp θ.toOrderHom
  flag := (restrictFunctor P θ.toOrderHom).obj s.flag
  iso := Functor.isoWhiskerLeft (orderFunctor θ.toOrderHom).mapArrow s.iso

/-- Two flags over `W` with the same vertices are equal if there is a map between their underlying
diagrams whose components are identities, along equalities of objects, and which is compatible with
the identifications of their images with the restriction of `W`. -/
lemma FlagPart.mk_ext {k : SimplexCategory} (v : Fin (k.len + 1) →o Fin (m + 1))
    {A A' : SLevel P k.len}
    {φ : A.obj ⋙ F ≅ restriction v W.obj}
    {φ' : A'.obj ⋙ F ≅ restriction v W.obj} (e : A.obj ⟶ A'.obj)
    (hobj : ∀ a, A.obj.obj a = A'.obj.obj a) (happ : ∀ a, e.app a = eqToHom (hobj a))
    (h : ∀ a, F.map (e.app a) ≫ φ'.hom.app a = φ.hom.app a) :
    (⟨v, A, φ⟩ : FlagPart P F W k) = ⟨v, A', φ'⟩ := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨A', hA'⟩ := A'
  have hAA : A = A' := by
    refine CategoryTheory.Functor.ext hobj fun a b f => ?_
    have h1 := e.naturality f
    rw [happ, happ] at h1
    rw [← Category.assoc, ← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  subst hAA
  congr 1
  ext a
  have h1 : F.map (e.app a) = 𝟙 _ := (congrArg F.map (happ a)).trans (F.map_id _)
  rw [← h a]
  exact (congrArg (· ≫ φ'.hom.app a) h1).trans (Category.id_comp _)

variable (P F W)

/-- The simplicial set of the flags over the exact flag `W`: the exact flags in the source of `F`
with objects in `P` and an identification of their image under `F` with a restriction of `W`. -/
def flagParts : SSet.{max u v} where
  obj k := FlagPart P F W k.unop
  map θ := ↾fun s => s.res θ.unop
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl
  map_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

/-- The map from the simplicial set of flags over `W` to a standard simplex given by the vertices of
`W`. -/
def flagPartsProj : flagParts P F W ⟶ Δ[m] where
  app _ := ↾fun s => SSet.stdSimplex.objMk s.vertex
  naturality _ _ _ := rfl

/-- The map from the simplicial set of flags over `W` to `Δ[1]` sending the vertices over the last
vertex of `W` to one and the other vertices to zero. -/
def flagCut : flagParts P F W ⟶ Δ[1] :=
  flagPartsProj P F W ≫ SSet.stdSimplex.map (SSet.ExtensionJoin.lastMap m)

variable {P F W}

/-- The map `flagCut` sends a vertex of a flag over `W` to one if and only if this vertex lies over
the last vertex of `W`. -/
lemma vert_flagCut {k : ℕ} (s : (flagParts P F W) _⦋k⦌) (j : Fin (k + 1)) :
    SSet.Connection.vert (flagCut P F W) s j = 1 ↔
      FlagPart.vertex (k := ⦋k⦌) s j = Fin.last m :=
  (SimplexCategory.toMk₁_apply_eq_one_iff _ (FlagPart.vertex (k := ⦋k⦌) s j)).trans
    (Fin.castSucc_le_castSucc_iff.trans Fin.last_le_iff)

/-- The first row of the exact flag underlying a flag over `W`. -/
def FlagPart.row {k : SimplexCategory} (s : FlagPart P F W k) : Fin (k.len + 1) ⥤ C :=
  rowInc k.len ⋙ s.flag.obj

/-- The diagram underlying a flag over `W` is an exact flag with objects in `P`. This is a corollary
of `CategoryTheory.ObjectProperty.FullSubcategory.property`. -/
lemma FlagPart.isSFlag {k : SimplexCategory} (s : FlagPart P F W k) :
    IsSFlag P k.len s.flag.obj := s.flag.property

variable {n : ℕ} (x : FlagPart P F W ⦋n⦌)

/-- The object of `W` on the interval from the first vertex of `x` to the last vertex of `W`. -/
abbrev lastObj : D := W.obj.obj (interval (x.vertex 0) (Fin.last m) (Fin.le_last _))

/-- The map from the image under `F` of the last object of the first row of `x` to the object of `W`
on the interval from the first vertex of `x` to the last vertex of `W`. -/
def lastMapHom : F.obj (x.row.obj (Fin.last n)) ⟶ lastObj x :=
  x.iso.hom.app ((rowInc n).obj (Fin.last n)) ≫
    W.obj.map (Arrow.homMk (𝟙 _) (homOfLE (Fin.le_last _)))

/-- The map `lastMapHom x` is a monomorphism. -/
instance mono_lastMapHom : Mono (lastMapHom x) := by
  have h := (W.property.2.2 (x.vertex 0) (x.vertex (Fin.last n)) (Fin.last m)
    (x.vertex.monotone (Fin.zero_le _)) (Fin.le_last _)).choose_spec.mono_f
  have h' : Mono (x.iso.hom.app ((rowInc n).obj (Fin.last n))) := inferInstance
  exact mono_comp' h' h

/-- There is at most one map between two intervals of a finite ordinal. -/
instance subsingleton_arrow_hom (a b : Arrow (Fin (n + 1))) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by ext <;> exact Subsingleton.elim _ _⟩

/-- Maps of a functor on intervals between equal intervals. -/
private lemma map_eq_eqToHom {E : Type u} [Category.{v} E] (A : Arrow (Fin (n + 1)) ⥤ E)
    {a b : Arrow (Fin (n + 1))} (h : a = b) (f : a ⟶ b) : A.map f = eqToHom (congrArg A.obj h) := by
  subst h
  rw [Subsingleton.elim f (𝟙 a), A.map_id, eqToHom_refl]

/-- The simplicial set of the extensions of a flag `x` over `W` by vertices over the last vertex of
`W`. -/
abbrev flagExtensions : SSet.{max u v} := SSet.extensions (flagCut P F W) (n := n) x

section Total

variable {x} {k : ℕ} (z : (flagExtensions x) _⦋k⦌)

/-- The flag over `W` underlying an extension of the flag `x`. -/
abbrev extFlag : FlagPart P F W ⦋n + 1 + k⦌ := z.1

/-- An extension of `x` restricts to `x` on the first `n + 1` vertices. -/
lemma ext_front : (extFlag z).res (inl n k) = x := z.2.1

/-- The first `n + 1` vertices of an extension of `x` are the vertices of `x`. -/
lemma ext_vertex_inl (i : Fin (n + 1)) : (extFlag z).vertex (inl n k i) = x.vertex i :=
  congrArg (fun s => s.vertex i) (ext_front z)

/-- The vertices added to `x` by an extension of `x` lie over the last vertex of `W`. -/
lemma ext_vertex_inr (j : Fin (k + 1)) : (extFlag z).vertex (inr n k j) = Fin.last m :=
  (vert_flagCut _ _).mp (z.2.2 j)

/-- At a vertex of `x`, the first rows of `x` and of an extension of `x` have the same object. -/
lemma ext_row_inl (i : Fin (n + 1)) : x.row.obj i = (extFlag z).row.obj (inl n k i) :=
  (congrArg (fun s => s.row.obj i) (ext_front z)).symm

/-- The map, in a finite ordinal of the form `[n + 1 + k]`, from the last of the first `n + 1`
elements to one of the last `k + 1` elements. -/
def toBack (n : ℕ) {k : ℕ} (b : Fin (k + 1)) :
    (inl n k (Fin.last n) : Fin (n + 1 + k + 1)) ⟶ inr n k b :=
  homOfLE (inl_lt_inr _ _).le

/-- Between two vertices of `x`, the first rows of `x` and of an extension of `x` have the same map,
along the equalities of objects given by `ext_row_inl`. -/
lemma ext_row_map {i i' : Fin (n + 1)} (f : i ⟶ i')
    (f' : (inl n k i : Fin (n + 1 + k + 1)) ⟶ inl n k i') :
    x.row.map f ≫ eqToHom (ext_row_inl z i') = eqToHom (ext_row_inl z i) ≫
      (extFlag z).row.map f' := by
  obtain ⟨z, hz, hz'⟩ := z
  subst hz
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- For a vertex of `x`, the intervals of `W` from the first vertex to this vertex given by `x` and
by an extension of `x` are equal. -/
lemma ext_interval_inl (i : Fin (n + 1)) :
    (orderFunctor x.vertex).mapArrow.obj ((rowInc n).obj i) =
      (orderFunctor (extFlag z).vertex).mapArrow.obj ((rowInc _).obj (inl n k i)) :=
  interval_eq_of_endpoints _ _ (ext_vertex_inl z 0).symm (ext_vertex_inl z i).symm

/-- At a vertex of `x`, the isomorphisms from the image of the first row to the restriction of `W`
given by `x` and by an extension of `x` agree, along the equalities of objects given by
`ext_row_inl` and `ext_interval_inl`. -/
lemma ext_iso (i : Fin (n + 1)) :
    F.map (eqToHom (ext_row_inl z i)) ≫
      (extFlag z).iso.hom.app ((rowInc _).obj (inl n k i)) =
    x.iso.hom.app ((rowInc n).obj i) ≫ W.obj.map (eqToHom (ext_interval_inl z i)) := by
  obtain ⟨z, hz, hz'⟩ := z
  subst hz
  have h1 : F.map (𝟙 (z.flag.obj.obj ((rowInc _).obj (inl n k i)))) = 𝟙 _ := F.map_id _
  exact (congrArg (· ≫ _) h1).trans ((Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (W.obj.map_id _).symm)))

/-- For a vertex added by an extension of `x`, the interval of `W` from the first vertex to this
vertex given by the extension is the interval from the first vertex of `x` to the last vertex of
`W`. -/
lemma ext_interval_inr (b : Fin (k + 1)) :
    (orderFunctor (extFlag z).vertex).mapArrow.obj ((rowInc _).obj (inr n k b)) =
      interval (x.vertex 0) (Fin.last m) (Fin.le_last _) :=
  interval_eq_of_endpoints _ _ (ext_vertex_inl z 0) (ext_vertex_inr z b)

/-- The isomorphism, given by the identification of the image of an extension of `x`, from the image
under `F` of the object of its first row at an added vertex to the object of `W` on the interval
from the first vertex of `x` to the last vertex of `W`. -/
def backIso (b : Fin (k + 1)) : F.obj ((extFlag z).row.obj (inr n k b)) ≅ lastObj x :=
  (extFlag z).iso.app ((rowInc _).obj (inr n k b)) ≪≫
    W.obj.mapIso (eqToIso (ext_interval_inr z b))

/-- The isomorphism from the image of a flag over `W` to the restriction of `W` is natural for the
maps of the first row. This is a corollary of `CategoryTheory.NatTrans.naturality`. -/
lemma row_map_iso {N : ℕ} (s : FlagPart P F W ⦋N⦌) {i j : Fin (N + 1)} (f : i ⟶ j) :
    F.map (s.row.map f) ≫ s.iso.hom.app ((rowInc N).obj j) =
      s.iso.hom.app ((rowInc N).obj i) ≫
        W.obj.map ((orderFunctor s.vertex).mapArrow.map ((rowInc N).map f)) :=
  s.iso.hom.naturality ((rowInc N).map f)

private lemma row_map_backIso {b b' : Fin (k + 1)}
    (f : (inr n k b : Fin (n + 1 + k + 1)) ⟶ inr n k b') :
    F.map ((extFlag z).row.map f) ≫ (backIso z b').hom = (backIso z b).hom := by
  change _ ≫ (extFlag z).iso.hom.app _ ≫ W.obj.map _ = (extFlag z).iso.hom.app _ ≫ W.obj.map _
  rw [← Category.assoc, row_map_iso, Category.assoc, ← W.obj.map_comp]
  exact congrArg (_ ≫ W.obj.map ·) (Subsingleton.elim _ _)

/-- The image under `F` of the map from the last object of the first row of `x` to the object of the
first row of an extension of `x` at an added vertex, followed by the isomorphism `backIso`, is
`lastMapHom x`. -/
lemma toBack_backIso (b : Fin (k + 1)) :
    F.map (eqToHom (ext_row_inl z (Fin.last n)) ≫ (extFlag z).row.map (toBack n b)) ≫
      (backIso z b).hom = lastMapHom x := by
  change _ ≫ (extFlag z).iso.hom.app _ ≫ W.obj.map _ = _ ≫ W.obj.map _
  rw [F.map_comp, Category.assoc, ← Category.assoc (F.map ((extFlag z).row.map _)), row_map_iso,
    Category.assoc, ← W.obj.map_comp, ← Category.assoc, ext_iso, Category.assoc, ← W.obj.map_comp]
  exact congrArg (_ ≫ W.obj.map ·) (Subsingleton.elim _ _)

/-- The object of the first row of an extension of `x` at an added vertex, as an extension with
fixed image of the last object of the first row of `x`. -/
def totalObj (b : Fin (k + 1)) : ObjectExtension P F (lastMapHom x) where
  obj := (extFlag z).row.obj (inr n k b)
  prop := (extFlag z).isSFlag.1 _
  inc := eqToHom (ext_row_inl z _) ≫ (extFlag z).row.map (toBack n b)
  mono_inc := by
    have : Mono ((extFlag z).row.map (toBack n b)) := mono_row (extFlag z).isSFlag _
    infer_instance
  iso := backIso z b
  fac := toBack_backIso z b

/-- The chain of extensions of the last object of the first row of `x` given by the objects of the
first row of an extension of `x` at the added vertices. -/
def total : Fin (k + 1) ⥤ ObjectExtension P F (lastMapHom x) where
  obj := totalObj z
  map {b b'} f :=
    { hom := (extFlag z).row.map (homOfLE ((inr n k).toOrderHom.monotone f.le))
      mono_hom := mono_row (extFlag z).isSFlag _
      inc_hom := by
        change (_ ≫ (extFlag z).row.map _) ≫ (extFlag z).row.map _ = _ ≫ (extFlag z).row.map _
        rw [Category.assoc, ← (extFlag z).row.map_comp]
        rfl
      map_hom := by exact row_map_backIso z _ }
  map_id b := ObjectExtension.hom_ext ((extFlag z).row.map_id _)
  map_comp f g := ObjectExtension.hom_ext ((extFlag z).row.map_comp
    (homOfLE ((inr n k).toOrderHom.monotone f.le))
      (homOfLE ((inr n k).toOrderHom.monotone g.le)))

private lemma res_row_obj {N N' : ℕ} (s : FlagPart P F W ⦋N⦌) (φ : ⦋N'⦌ ⟶ ⦋N⦌) (h0 : φ 0 = 0)
    {i : Fin (N' + 1)} {i' : Fin (N + 1)} (hi : φ i = i') :
    (s.res φ).row.obj i = s.row.obj i' :=
  congrArg s.flag.obj.obj (interval_eq_of_endpoints _ _ h0 hi)

private lemma res_row_map {N N' : ℕ} (s : FlagPart P F W ⦋N⦌) (φ : ⦋N'⦌ ⟶ ⦋N⦌) (h0 : φ 0 = 0)
    {i j : Fin (N' + 1)} {i' j' : Fin (N + 1)} (hi : φ i = i') (hj : φ j = j') (f : i ⟶ j)
    (f' : i' ⟶ j') : (s.res φ).row.map f ≫ eqToHom (res_row_obj s φ h0 hj) =
      eqToHom (res_row_obj s φ h0 hi) ≫ s.row.map f' := by
  rw [← map_eq_eqToHom s.flag.obj (interval_eq_of_endpoints _ _ h0 hj)
      (eqToHom (interval_eq_of_endpoints _ _ h0 hj)),
    ← map_eq_eqToHom s.flag.obj (interval_eq_of_endpoints _ _ h0 hi)
      (eqToHom (interval_eq_of_endpoints _ _ h0 hi))]
  refine (s.flag.obj.map_comp _ _).symm.trans (Eq.trans ?_ (s.flag.obj.map_comp _ _))
  exact congrArg s.flag.obj.map (Subsingleton.elim _ _)

private lemma res_row_iso {N N' : ℕ} (s : FlagPart P F W ⦋N⦌) (φ : ⦋N'⦌ ⟶ ⦋N⦌) (h0 : φ 0 = 0)
    {i : Fin (N' + 1)} {i' : Fin (N + 1)} (hi : φ i = i') {X : D}
    (g : (restriction s.vertex W.obj).obj ((rowInc N).obj i') ⟶ X)
    (g' : (restriction s.vertex W.obj).obj
      ((orderFunctor φ.toOrderHom).mapArrow.obj ((rowInc N').obj i)) ⟶ X)
    (hg : eqToHom (congrArg (restriction s.vertex W.obj).obj (interval_eq_of_endpoints
      (φ.toOrderHom.monotone (Fin.zero_le _)) (Fin.zero_le _) h0 hi)) ≫ g = g') :
    F.map (eqToHom (res_row_obj s φ h0 hi)) ≫ s.iso.hom.app ((rowInc N).obj i') ≫ g =
      (s.res φ).iso.hom.app ((rowInc N').obj i) ≫ g' := by
  subst hg
  have h1 : interval (φ 0) (φ i) (φ.toOrderHom.monotone (Fin.zero_le _)) =
    interval 0 i' (Fin.zero_le _) := interval_eq_of_endpoints _ _ h0 hi
  rw [← map_eq_eqToHom s.flag.obj h1 (eqToHom h1),
    ← map_eq_eqToHom (restriction s.vertex W.obj) h1 (eqToHom h1), ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ g) (s.iso.hom.naturality (eqToHom h1))

end Total

section TotalMap

variable {k l : ℕ} (z : (flagExtensions x) _⦋k⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌)

/-- The operator `shift n θ` sends the first vertex to the first vertex. -/
lemma shift_zero : shift n θ 0 = 0 := shift_inl n θ 0

private lemma totalObj_map (b : Fin (l + 1)) :
    totalObj ((flagExtensions x).map θ.op z) b = totalObj z (θ b) := by
  have h0 := shift_zero (n := n) θ
  have hb := shift_inr n θ b
  have hl := shift_inl n θ (Fin.last n)
  refine ObjectExtension.ext_of_eq (res_row_obj (extFlag z) (shift n θ) h0 hb) ?_ ?_
  · change (_ ≫ ((extFlag z).res (shift n θ)).row.map _) ≫ _ = _ ≫ (extFlag z).row.map _
    rw [Category.assoc, res_row_map (extFlag z) (shift n θ) h0 hl hb (toBack n b)
      (toBack n (θ b)), eqToHom_trans_assoc]
  · refine res_row_iso (extFlag z) (shift n θ) h0 hb _ _ ?_
    rw [← map_eq_eqToHom (restriction (extFlag z).vertex W.obj) (interval_eq_of_endpoints _ _ h0 hb)
      (eqToHom (interval_eq_of_endpoints _ _ h0 hb))]
    refine (W.obj.map_comp _ _).symm.trans ?_
    exact congrArg W.obj.map (Subsingleton.elim _ _)

/-- The map from the simplicial set of extensions of `x` to the nerve of the category of extensions,
with fixed image, of the last object of the first row of `x`, sending an extension to the objects of
its first row at the added vertices. -/
def totalMap : flagExtensions x ⟶ nerve (ObjectExtension P F (lastMapHom x)) where
  app k := ↾fun z => total (k := k.unop.len) z
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine ObjectExtension.functor_ext (fun b => totalObj_map x z θ.unop b) fun {b b'} f => ?_
    exact res_row_map (extFlag (k := k) z) (shift n θ.unop) (shift_zero θ.unop)
      (shift_inr n θ.unop b) (shift_inr n θ.unop b') _ _

end TotalMap

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
