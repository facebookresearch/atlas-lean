/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenFlagContraction

/-!
# The simplicial set of exact flags, and flags over the vertices of a flag

Let `F` be an exact functor between abelian categories which sends the objects of `P` to objects of
`Q` and satisfies `IsArtinReesLocalization P Q F`, and let `W` be an exact flag with objects in `Q`.
For every vertex of `W`, the exact flags of objects killed by `F` include in the flags over `W` by a
map which realizes to a homotopy equivalence.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees SSet.OrdinalSum MonoidalCategory CartesianMonoidalCategory

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]

/-- The simplicial set of exact flags with objects in `P`: its `k`-simplices are the exact flags on
the intervals of `[k]`, and simplicial operators act by restriction. -/
def flagObjects (P : ObjectProperty C) : SSet.{max u v} where
  obj k := SLevel P k.unop.len
  map θ := ↾fun A => (restrictFunctor P θ.unop.toOrderHom).obj A
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl
  map_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

variable {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} {m : ℕ} {W : SLevel Q m}

/-- An additive functor `F` sends the objects of an exact flag with objects in `killed P F` to zero
objects. -/
lemma isZero_killedFlag [F.Additive] {k : ℕ} (A : SLevel (killed P F) k)
    (a : Arrow (Fin (k + 1))) : IsZero (F.obj (A.obj.obj a)) :=
  (A.property.1 a).elim (fun h => F.map_isZero h) And.right

/-- The objects of the restriction of an exact flag along a constant map are zero. -/
lemma isZero_restriction_const {k : ℕ} (i : Fin (m + 1)) (a : Arrow (Fin (k + 1))) :
    IsZero ((restriction (OrderHom.const _ i) W.obj).obj a) := W.property.2.1 i

/-- Flags over a vertex of `W` are determined by the vertex and the flag. -/
private lemma FlagPart.eq_of_isZero {k : SimplexCategory} {s t : FlagPart P F W k}
    (hv : s.vertex = t.vertex) (hf : s.flag = t.flag)
    (hz : ∀ a, IsZero ((restriction t.vertex W.obj).obj a)) : s = t := by
  obtain ⟨v, A, φ⟩ := s
  obtain ⟨v', A', φ'⟩ := t
  dsimp only at hv hf
  subst hv hf
  exact FlagPart.mk_ext v (𝟙 _) (fun _ => rfl) (fun _ => rfl) fun a => (hz a).eq_of_tgt _ _

variable [F.Additive] (hz : ∀ X, IsZero X → P X)

omit [Abelian C] [Abelian D] [F.Additive] in
include hz in
/-- If `P` holds for all zero objects, then `P` holds for the objects in `killed P F`. -/
lemma killed_le (X : C) (h : killed P F X) : P X := h.elim (hz X) And.left

variable (W) in
/-- The map from the simplicial set of exact flags of objects killed by `F` to the simplicial set of
flags over `W`, for which all vertices lie over the vertex `i` of `W`. -/
def vertexInc (i : Fin (m + 1)) : flagObjects (killed P F) ⟶ flagParts P F W where
  app k := ↾fun (A : SLevel (killed P F) k.unop.len) =>
    { vertex := OrderHom.const _ i
      flag := ⟨A.obj, fun a => killed_le hz _ (A.property.1 a), A.property.2⟩
      iso := IsZero.iso (Functor.isZero _ (isZero_killedFlag A))
        (Functor.isZero _ (isZero_restriction_const i)) }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun A => ?_
    exact FlagPart.eq_of_isZero rfl rfl (isZero_restriction_const i)

section Last

omit [Abelian D] [F.Additive] in
/-- Flags over a vertex consist of killed objects. -/
private lemma isSFlag_killed {k : ℕ} {A : Arrow (Fin (k + 1)) ⥤ C} (hA : IsSFlag P k A)
    (h : ∀ a, IsZero (F.obj (A.obj a))) : IsSFlag (killed P F) k A :=
  ⟨fun a => .inr ⟨hA.1 a, h a⟩, hA.2⟩

/-- The flags of killed objects are the flags over the last vertex. -/
private def toLastPart : flagObjects (killed P F) ⟶ SSet.lastPart (flagCut P F W) :=
  SSet.Subcomplex.lift (vertexInc W hz (Fin.last m)) (by
    rintro ⟨⟨k⟩⟩ _ ⟨A, rfl⟩ j
    exact (vert_flagCut (P := P) (F := F) (W := W) _ j).mpr rfl)

private instance isIso_toLastPart : IsIso (toLastPart (W := W) (F := F) hz) := by
  have : ∀ k, IsIso ((toLastPart (W := W) (F := F) hz).app k) := by
    rintro ⟨⟨k⟩⟩
    rw [isIso_iff_bijective]
    constructor
    · intro A A' h
      have h1 := congrArg (fun s : (SSet.lastPart (flagCut P F W) : SSet) _⦋k⦌ =>
        (FlagPart.flag (k := ⦋k⦌) s.1).obj) h
      exact ObjectProperty.FullSubcategory.ext h1
    · rintro ⟨s, hs⟩
      have hv : FlagPart.vertex (k := ⦋k⦌) s = OrderHom.const _ (Fin.last m) :=
        OrderHom.ext _ _ (funext fun j => (vert_flagCut s j).mp (hs j))
      have h0 (a) : IsZero ((restriction (FlagPart.vertex (k := ⦋k⦌) s) W.obj).obj a) := by
        rw [hv]; exact isZero_restriction_const _ a
      refine ⟨⟨(FlagPart.flag (k := ⦋k⦌) s).obj, isSFlag_killed (FlagPart.isSFlag (k := ⦋k⦌) s)
        fun a => (h0 a).of_iso ((FlagPart.iso (k := ⦋k⦌) s).app a)⟩, Subtype.ext ?_⟩
      exact FlagPart.eq_of_isZero (k := ⦋k⦌) (t := s) hv.symm rfl h0
  exact NatIso.isIso_of_isIso_app _

/-- **The last vertex.** The flags of killed objects include by an equivalence at the last vertex of
a flag. -/
private theorem realizationEquiv_vertexInc_last [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    (hF : ∀ X, P X → Q (F.obj X)) (h : IsArtinReesLocalization P Q F) :
    SSet.RealizationEquiv (vertexInc (F := F) W hz (Fin.last m)) := by
  have h1 := SSet.realizationEquiv_lastPart (flagCut P F W)
    fun n x _ => contractibleSpace_flagExtensions hF h x
  exact (SSet.RealizationEquiv.of_isIso (toLastPart (W := W) (F := F) hz)).comp h1

end Last

section PartsMap

variable (P F W)

omit [F.Additive] in
/-- Flags over a restriction of `W` map to flags over `W`. -/
private def partsMap {m' : ℕ} (e : Fin (m' + 1) →o Fin (m + 1)) :
    flagParts P F ((restrictFunctor Q e).obj W) ⟶ flagParts P F W where
  app k := ↾fun (s : FlagPart P F ((restrictFunctor Q e).obj W) k.unop) =>
    { vertex := e.comp s.vertex
      flag := s.flag
      iso := s.iso }
  naturality _ _ _ := rfl

variable {F} in
private lemma vertexInc_partsMap {m' : ℕ} (e : Fin (m' + 1) →o Fin (m + 1)) (i : Fin (m' + 1)) :
    vertexInc (F := F) ((restrictFunctor Q e).obj W) hz i ≫ partsMap P F W e =
      vertexInc W hz (e i) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun A => ?_)
  exact FlagPart.eq_of_isZero rfl rfl (isZero_restriction_const (e i))

end PartsMap

section Sum

variable {𝓙 : Type*} [Category 𝓙]

/-- The pointwise direct sum of two diagrams. -/
@[simps] private def sumFunctor (A B : 𝓙 ⥤ C) : 𝓙 ⥤ C where
  obj j := A.obj j ⊞ B.obj j
  map f := biprod.map (A.map f) (B.map f)
  map_id j := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The first projection of a pointwise direct sum. -/
@[simps] private def sumFst (A B : 𝓙 ⥤ C) : sumFunctor A B ⟶ A where
  app j := biprod.fst

/-- The second projection of a pointwise direct sum. -/
@[simps] private def sumSnd (A B : 𝓙 ⥤ C) : sumFunctor A B ⟶ B where
  app j := biprod.snd

private lemma shortExact_biprod {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (w : biprod.map S.f T.f ≫ biprod.map S.g T.g = 0) :
    (ShortComplex.mk (biprod.map S.f T.f) (biprod.map S.g T.g) w).ShortExact := by
  have := hS.mono_f
  have := hT.mono_f
  have := hS.epi_g
  have := hT.epi_g
  refine .mk' (ShortComplex.exact_of_f_is_kernel _ ?_) inferInstance inferInstance
  refine KernelFork.IsLimit.ofι' _ _ fun {A} k hk => ?_
  have h1 : (k ≫ biprod.fst) ≫ S.g = 0 := by simpa using congr($hk ≫ biprod.fst)
  have h2 : (k ≫ biprod.snd) ≫ T.g = 0 := by simpa using congr($hk ≫ biprod.snd)
  exact ⟨biprod.lift (hS.exact.lift _ h1) (hT.exact.lift _ h2), by ext <;> simp⟩

private lemma isSFlag_sum (hb : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) {k : ℕ}
    {A B : Arrow (Fin (k + 1)) ⥤ C} (hA : IsSFlag P k A) (hB : IsSFlag P k B) :
    IsSFlag P k (sumFunctor A B) := by
  refine ⟨fun a => hb (hA.1 a) (hB.1 a), fun i => ?_, fun i j l h h' => ?_⟩
  · exact (biprod_isZero_iff _ _).mpr ⟨hA.2.1 i, hB.2.1 i⟩
  · obtain ⟨w, hw⟩ := hA.2.2 i j l h h'
    obtain ⟨w', hw'⟩ := hB.2.2 i j l h h'
    have h0 : biprod.map (A.map (first h h')) (B.map (first h h')) ≫
      biprod.map (A.map (second h h')) (B.map (second h h')) = 0 := by ext <;> simp [w, w']
    exact ⟨h0, shortExact_biprod hw hw' h0⟩

omit [Abelian C] [Abelian D] [F.Additive] in
/-- If `P` is stable under isomorphisms, then so is `killed P F`. -/
lemma killed_iso (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) {X Y : C} (e : X ≅ Y)
    (h : killed P F X) : killed P F Y :=
  h.imp (fun h => h.of_iso e.symm) fun h => ⟨hiso e h.1, h.2.of_iso (F.mapIso e).symm⟩

private lemma isZero_map_biprod {X Y : C} (hX : IsZero (F.obj X)) (hY : IsZero (F.obj Y)) :
    IsZero (F.obj (X ⊞ Y)) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hX.eq_of_src (F.map biprod.inl) 0, hY.eq_of_src (F.map biprod.inr) 0, comp_zero, comp_zero,
    add_zero]

include hz in
private lemma killed_biprod (hb : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) {X Y : C} (hX : killed P F X)
    (hY : killed P F Y) : killed P F (X ⊞ Y) :=
  .inr ⟨hb (killed_le hz X hX) (killed_le hz Y hY), isZero_map_biprod
    (hX.elim (fun h => F.map_isZero h) And.right) (hY.elim (fun h => F.map_isZero h) And.right)⟩

private lemma isIso_map_snd {X Y : C} (hX : IsZero (F.obj X)) :
    IsIso (F.map (biprod.snd : X ⊞ Y ⟶ Y)) := by
  refine ⟨F.map biprod.inr, ?_, by rw [← F.map_comp, biprod.inr_snd, F.map_id]⟩
  rw [← F.map_comp, ← F.map_id, ← biprod.total, F.map_add, F.map_comp biprod.fst,
    hX.eq_of_tgt (F.map biprod.fst) 0, zero_comp, zero_add]

omit [F.Additive] in
private lemma isIso_biprod_fst {X Y : C} (hY : IsZero Y) : IsIso (biprod.fst : X ⊞ Y ⟶ X) := by
  refine ⟨biprod.inl, ?_, biprod.inl_fst⟩
  rw [← biprod.total, hY.eq_of_tgt (biprod.snd : X ⊞ Y ⟶ Y) 0, zero_comp, add_zero]

end Sum

section First

variable (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) (hb : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y))
  (B : SLevel P 1)

omit [Abelian D] [F.Additive] in
private lemma isSFlag_restriction_const (c : Fin 2) (k : ℕ) :
    IsSFlag (killed P F) k (restriction (OrderHom.const _ c) B.obj) :=
  ⟨fun _ => .inl (B.property.2.1 c),
    (restriction_isSFlag P (OrderHom.const _ c) B.obj B.property).2⟩

/-- Adding the zero object of a flag at a vertex. -/
private def addVertex (c : Fin 2) : flagObjects (killed P F) ⟶ flagObjects (killed P F) where
  app k := ↾fun (A : SLevel (killed P F) k.unop.len) =>
    ⟨sumFunctor A.obj (restriction (OrderHom.const _ c) B.obj),
      isSFlag_sum (killed_biprod hz hb) A.property (isSFlag_restriction_const B c _)⟩
  naturality _ _ _ := rfl

/-- The homotopy between adding a zero object and the identity. -/
private def addVertexHomotopy (c : Fin 2) :
    flagObjects (killed P F) ⊗ Δ[1] ⟶ flagObjects (killed P F) where
  app k := ↾fun (x : SLevel (killed P F) k.unop.len × (Δ[1] : SSet).obj k) =>
    ⟨mix (sumFst x.1.obj (restriction (OrderHom.const _ c) B.obj))
      (fun a => (SSet.stdSimplex.objEquiv x.2).toOrderHom a.right)
      (fun f => (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f.right)), by
      have := isIso_fromSource (sumFst x.1.obj (restriction (OrderHom.const _ c) B.obj))
        (fun a => (SSet.stdSimplex.objEquiv x.2).toOrderHom a.right)
        (fun f => (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f.right))
        fun a _ => isIso_biprod_fst (B.property.2.1 c)
      exact (isSFlag_sum (killed_biprod hz hb) x.1.property
        (isSFlag_restriction_const B c _)).of_iso
        (killed_iso hiso) (asIso (fromSource _ _ _))⟩
  naturality _ _ _ := rfl

include hiso in
private lemma realizationEquiv_addVertex (c : Fin 2) :
    SSet.RealizationEquiv (addVertex (F := F) hz hb B c) := by
  have h0 : SSet.ι₀ ≫ addVertexHomotopy (F := F) hz hiso hb B c = addVertex hz hb B c := rfl
  have h1 : SSet.ι₁ ≫ addVertexHomotopy (F := F) hz hiso hb B c = 𝟙 _ := rfl
  rw [← h0, SSet.RealizationEquiv.end_iff, h1]
  exact .of_isIso _

variable {W : SLevel Q 1} (β : B.obj ⋙ F ≅ W.obj)

/-- Adding the restrictions of a flag over `W` to the flags of killed objects. -/
private def addFlag : flagObjects (killed P F) ⊗ Δ[1] ⟶ flagParts P F W where
  app k := ↾fun (x : SLevel (killed P F) k.unop.len × (Δ[1] : SSet).obj k) =>
    { vertex := (SSet.stdSimplex.objEquiv x.2).toOrderHom
      flag := ⟨sumFunctor x.1.obj (restriction (SSet.stdSimplex.objEquiv x.2).toOrderHom B.obj),
        isSFlag_sum hb ⟨fun a => killed_le hz _ (x.1.property.1 a), x.1.property.2⟩
          (restriction_isSFlag P _ B.obj B.property)⟩
      iso :=
        have h1 (a) : IsIso ((Functor.whiskerRight (sumSnd x.1.obj
            (restriction (SSet.stdSimplex.objEquiv x.2).toOrderHom B.obj)) F).app a) :=
          isIso_map_snd (isZero_killedFlag x.1 a)
        have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (sumSnd x.1.obj
            (restriction (SSet.stdSimplex.objEquiv x.2).toOrderHom B.obj)) F)
        asIso (Functor.whiskerRight (sumSnd x.1.obj
            (restriction (SSet.stdSimplex.objEquiv x.2).toOrderHom B.obj)) F) ≪≫
          Functor.isoWhiskerLeft
            (orderFunctor (SSet.stdSimplex.objEquiv x.2).toOrderHom).mapArrow β }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine FlagPart.mk_ext _ (𝟙 _) (fun _ => rfl) (fun _ => rfl) fun a => ?_
    exact (congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)

private lemma ends_addFlag (c : Fin 2) : ![SSet.ι₀, SSet.ι₁] c ≫ addFlag (F := F) hz hb B β =
    addVertex hz hb B c ≫ vertexInc W hz c := by
  rw [SSet.ends_eq]
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun A => ?_)
  exact FlagPart.eq_of_isZero rfl rfl (isZero_restriction_const c)

include hiso hb β in
private lemma realizationEquiv_vertexInc_first_iff :
    SSet.RealizationEquiv (vertexInc (F := F) W hz 0) ↔
      SSet.RealizationEquiv (vertexInc (F := F) W hz 1) := by
  have h (c : Fin 2) : SSet.RealizationEquiv (vertexInc (F := F) W hz c) ↔
      SSet.RealizationEquiv (![SSet.ι₀, SSet.ι₁] c ≫ addFlag (F := F) hz hb B β) := by
    rw [ends_addFlag]
    have h1 := realizationEquiv_addVertex (F := F) hz hiso hb B c
    exact ⟨h1.comp, h1.of_comp_left⟩
  rw [h 0, h 1]
  exact SSet.RealizationEquiv.end_iff _

end First

section Vertices

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F] (hF : ∀ X, P X → Q (F.obj X))
  (h : IsArtinReesLocalization P Q F)

include hF h

/-- Flags with one step lift. -/
private lemma exists_lift_flag (W : SLevel Q 1) : ∃ B : SLevel P 1, Nonempty
    (B.obj ⋙ F ≅ W.obj) := by
  obtain ⟨x, hx⟩ : ∃ x : FlagPart P F W ⦋0⦌, x.vertex 0 = 0 :=
    ⟨(vertexInc W h.zero 0).app (op ⦋0⦌) (zeroFlag (killed P F) (.inl (isZero_zero _)) 0), rfl⟩
  have : IsCofiltered (ObjectExtension P F (lastMapHom x)) :=
    ObjectExtension.isCofiltered h (x.isSFlag.1 _) (W.property.1 _)
  obtain ⟨E⟩ : Nonempty (ObjectExtension P F (lastMapHom x)) := IsCofiltered.nonempty
  obtain ⟨z, -⟩ := exists_lift hF x h.iso h.cokernel (r := 0) ((Functor.const _).obj E)
  have hv : (extFlag z).vertex = (OrderHom.id : Fin 2 →o Fin 2) := by
    refine OrderHom.ext _ _ (funext fun j => ?_)
    rcases sum_cases (n := 0) (k := 0) j with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · refine (ext_vertex_inl z i).trans ?_
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hx
    · refine (ext_vertex_inr z b).trans ?_
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  have e : restriction (OrderHom.id : Fin 2 →o Fin 2) W.obj = W.obj := rfl
  exact ⟨(extFlag z).flag,
    ⟨(extFlag z).iso ≪≫ eqToIso ((congrArg (restriction · W.obj) hv).trans e)⟩⟩

/-- **Flags over a vertex.** Let `F` be an exact functor between abelian categories which sends the
objects of `P` to objects of `Q` and satisfies `IsArtinReesLocalization P Q F`, and let `W` be an
exact flag with objects in `Q`. For every vertex of `W`, the map from the simplicial set of exact
flags of objects killed by `F` to the flags over `W` at this vertex realizes to a homotopy
equivalence. -/
theorem realizationEquiv_vertexInc (W : SLevel Q m) (i : Fin (m + 1)) :
    SSet.RealizationEquiv (vertexInc (F := F) W h.zero i) := by
  let e : Fin 2 →o Fin (m + 1) := ⟨![i, Fin.last m], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact Fin.le_last _
    · exact absurd hab (by decide)
    · exact le_rfl⟩
  have h1 : SSet.RealizationEquiv (vertexInc (F := F) ((restrictFunctor Q e).obj W) h.zero 1) :=
    realizationEquiv_vertexInc_last (m := 1) h.zero hF h
  have h2 : SSet.RealizationEquiv (partsMap P F W e) := by
    refine h1.of_comp_left ?_
    rw [vertexInc_partsMap]
    exact realizationEquiv_vertexInc_last h.zero hF h
  obtain ⟨B, ⟨β⟩⟩ := exists_lift_flag hF h ((restrictFunctor Q e).obj W)
  have h3 := (realizationEquiv_vertexInc_first_iff h.zero h.iso h.biprod B β).mpr h1
  have h4 := h3.comp h2
  rw [vertexInc_partsMap] at h4
  exact h4

end Vertices

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
