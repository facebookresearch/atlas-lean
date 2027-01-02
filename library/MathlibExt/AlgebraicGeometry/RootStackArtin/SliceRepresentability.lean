/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Zariski-local representability on schemes over a base

A Zariski sheaf on schemes over `S` is representable by a scheme over `S` if its restriction to
each member of an open cover of `S` is representable.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace SliceRepresentability
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
variable {C : Type u} [Category.{v} C] {S : C} (F : (Over S)ᵒᵖ ⥤ Type v)

/-- Absolute points pair a base morphism with a point over that morphism. -/
abbrev Points (V : C) := Σ a : V ⟶ S, F.obj (op (Over.mk a))

/-- Restriction of an absolute point by precomposition. -/
def restrict {V W : C} (g : W ⟶ V) (x : Points F V) : Points F W :=
  ⟨g ≫ x.1, F.map (Over.homMk (U := Over.mk (g ≫ x.1)) (V := Over.mk x.1) g rfl).op x.2⟩

/-- Compute restriction using any equal representative of the composite base map. -/
lemma restrict_mk {W V : C} {b : V ⟶ S} (x : F.obj (op (Over.mk b)))
    (g : W ⟶ V) {a : W ⟶ S} (h : g ≫ b = a) :
    restrict F g ⟨b, x⟩ = ⟨a, F.map (Over.homMk (U := Over.mk a) (V := Over.mk b) g h).op x⟩ := by
  subst a
  rfl

/-- The presheaf of absolute points of the slice presheaf. -/
def total : Cᵒᵖ ⥤ Type v where
  obj V := Points F V.unop
  map f := ↾(restrict F f.unop)
  map_id V := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    exact (restrict_mk F x (𝟙 _) (Category.id_comp a)).trans
      (congrArg (Sigma.mk a) (ConcreteCategory.congr_hom (F.map_id (op (Over.mk a))) x))
  map_comp {V W Z} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    refine (restrict_mk F x (g.unop ≫ f.unop) (Category.assoc _ _ _)).trans ?_
    apply congrArg (Sigma.mk _)
    let p : Over.mk (f.unop ≫ a) ⟶ Over.mk a := Over.homMk f.unop rfl
    let q : Over.mk (g.unop ≫ f.unop ≫ a) ⟶ Over.mk (f.unop ≫ a) := Over.homMk g.unop rfl
    exact F.map_comp_apply p.op q.op x

/-- Forget the relative point, keeping its base morphism. -/
def toBase : total F ⟶ yoneda.obj S where
  app _ := ↾Sigma.fst

/-- Include a relative point into the absolute functor of points. -/
def pack (V : Over S) (x : F.obj (op V)) : (total F).obj (op V.left) := ⟨V.hom, x⟩

/-- Packing points over a fixed scheme map is injective. -/
lemma pack_injective (V : Over S) : Function.Injective (pack F V) :=
  fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2

/-- Packing commutes with restriction in the slice. -/
lemma pack_map {V W : Over S} (g : W ⟶ V) (x : F.obj (op V)) :
    (total F).map g.left.op (pack F V x) = pack F W (F.map g.op x) :=
  restrict_mk F x g.left (Over.w g)

/-- An absolute point with the prescribed base map comes from a relative point. -/
lemma exists_pack (V : Over S) (x : (total F).obj (op V.left))
    (h : x.1 = V.hom) : ∃ t, pack F V t = x := by
  obtain ⟨a, t⟩ := x
  change a = _ at h
  subst a
  exact ⟨t, rfl⟩

/-- A sheaf on a slice has a sheaf of absolute points when the base is a sheaf. -/
lemma isSheaf_total (J : GrothendieckTopology C) [J.Subcanonical]
    (hF : Presheaf.IsSheaf (J.over S) F) : Presheaf.IsSheaf J (total F) := by
  rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  intro V A hA x hx
  have hy := (isSheaf_iff_isSheaf_of_type J (yoneda.obj S)).1 ((J.yoneda.obj S).property)
  obtain ⟨a, ha, uniq⟩ := hy A hA (x.map (toBase F)) (hx.map (toBase F))
  let V' := Over.mk a
  let A' := (Sieve.overEquiv V').symm A
  have hpack {W : Over S} (f : W ⟶ V') (hf : A' f) :
      ∃ t, pack F W t = x f.left hf := by
    apply exists_pack
    exact (ha f.left hf).symm.trans (Over.w f)
  choose t ht using @hpack
  let y : Presieve.FamilyOfElements F A'.arrows := fun {_} f hf ↦ t f hf
  have hres {W : Over S} (f : W ⟶ V') (hf : A' f) : pack F W (y f hf) = x f.left hf := ht f hf
  have hcomp : y.Compatible := by
    intro W₁ W₂ Z g k f f' hf hf' he
    apply pack_injective F Z
    rw [← pack_map, ← pack_map, hres, hres]
    exact hx g.left k.left hf hf' (congrArg Over.Hom.left he)
  obtain ⟨z, hz, zu⟩ := hF A' (J.overEquiv_symm_mem_over _ _ hA) y hcomp
  refine ⟨pack F V' z, ?_, ?_⟩
  · intro W f hf
    let φ : Over.mk (f ≫ a) ⟶ V' := Over.homMk f rfl
    have hφ : A' φ := hf
    exact (pack_map F φ z).trans ((congrArg (pack F _) (hz φ hφ)).trans (hres φ hφ))
  · intro z' hz'
    obtain ⟨w, rfl⟩ := exists_pack F V' z' (uniq _ (hz'.map (toBase F)))
    congr 1
    apply zu
    intro W f hf
    apply pack_injective F W
    rw [← pack_map, hres]
    exact hz' f.left hf

/-- A representing object for the total space represents the original slice presheaf over its
canonical structure map. -/
def repOfTotal {Y : C} (r : (total F).RepresentableBy Y) :
    F.RepresentableBy (Over.mk (r.homEquiv (𝟙 Y)).1) := by
  let p : Y ⟶ S := (r.homEquiv (𝟙 Y)).1
  have base {V : C} (f : V ⟶ Y) : (r.homEquiv f).1 = f ≫ p := by
    have h := r.homEquiv_comp f (𝟙 Y)
    rw [Category.comp_id] at h
    exact congrArg (fun z : Points F V ↦ z.1) h
  let lift {V : Over S} (x : F.obj (op V)) : V ⟶ Over.mk p :=
    Over.homMk (r.homEquiv.symm (pack F V x)) (by
      change _ ≫ p = V.hom
      rw [← base, Equiv.apply_symm_apply]
      rfl)
  have eqn {V : Over S} (x : F.obj (op V)) : r.homEquiv (lift x).left = pack F V x :=
    r.homEquiv.apply_symm_apply _
  have bij (V : Over S) : Function.Bijective (lift (V := V)) := by
    constructor
    · intro x y h
      apply pack_injective F V
      rw [← eqn, ← eqn, h]
    · intro f
      obtain ⟨x, h⟩ := exists_pack F V (r.homEquiv f.left) ((base f.left).trans (Over.w f))
      exact ⟨x, Over.OverMorphism.ext (r.homEquiv.injective ((eqn x).trans h))⟩
  let E (V : Over S) := Equiv.ofBijective lift (bij V)
  refine ⟨fun {V} ↦ (E V).symm, ?_⟩
  intro V W f g
  apply pack_injective F V
  rw [← pack_map]
  have val {W : Over S} (k : W ⟶ Over.mk p) : pack F W ((E W).symm k) = r.homEquiv k.left := by
    rw [← eqn]; exact congrArg (fun l ↦ r.homEquiv (Over.Hom.left l)) ((E W).apply_symm_apply k)
  rw [val, val]
  exact r.homEquiv_comp f.left g.left

section Chart

variable {U : C} (i : U ⟶ S) {P : Over U} (r : ((Over.map i).op ⋙ F).RepresentableBy P)

/-- Embed the local representing chart in the total presheaf. -/
def chartMap : yoneda.obj P.left ⟶ total F :=
  yonedaEquiv.symm (pack F ((Over.map i).obj P) (r.homEquiv (𝟙 P)))

/-- Evaluate a local chart on a parameter morphism using its representing equivalence. -/
lemma chartMap_apply {W : Over U} (k : W ⟶ P) :
    (chartMap F i r).app (op W.left) k.left = pack F ((Over.map i).obj W) (r.homEquiv k) := by
  change (total F).map k.left.op _ = _
  rw [← Category.comp_id k, r.homEquiv_comp]
  exact pack_map F ((Over.map i).map (k ≫ 𝟙 P)) _ |>.trans (by simp)

/-- Local charts are exactly the pullbacks of the base charts on absolute presheaves. -/
lemma chartPullback : IsPullback (chartMap F i r) (yoneda.map P.hom) (toBase F) (yoneda.map i) := by
  apply IsPullback.of_forall_isPullback_app
  intro W
  apply (Types.isPullback_iff ..).2
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro k
    exact (Category.assoc k P.hom i).symm
  · intro k l h
    have hbase : k ≫ P.hom = l ≫ P.hom := h.2
    let V := Over.mk (k ≫ P.hom)
    let f : V ⟶ P := Over.homMk k rfl
    let g : V ⟶ P := Over.homMk l hbase.symm
    have he : pack F _ (r.homEquiv f) = pack F _ (r.homEquiv g) :=
      (chartMap_apply F i r f).symm.trans (h.1.trans (chartMap_apply F i r g))
    exact congrArg Over.Hom.left (r.homEquiv.injective (pack_injective F _ he))
  · intro x b h
    let V := Over.mk b
    obtain ⟨z, hz⟩ := exists_pack F ((Over.map i).obj V) x h
    let k : V ⟶ P := r.homEquiv.symm z
    refine ⟨k.left, (chartMap_apply F i r k).trans ?_, Over.w k⟩
    rw [show r.homEquiv k = z from r.homEquiv.apply_symm_apply _, hz]

end Chart

section Geometry
open _root_.AlgebraicGeometry

/-- A sheaf on schemes over `S`, represented over each member of an open cover of `S`,
is represented by a scheme over `S`. -/
theorem representable_of_openCover {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    (hs : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F) (B : S.OpenCover.{u})
    (hl : ∀ i, ((Over.map (B.f i)).op ⋙ F).IsRepresentable) : F.IsRepresentable := by
  choose P rp using fun i ↦ (hl i).has_representation
  let r i := (rp i).some
  let m i := chartMap F (B.f i) (r i)
  let A : Sheaf Scheme.zariskiTopology (Type u) := ⟨total F, isSheaf_total F _ hs⟩
  have opn (i) : IsOpenImmersion.presheaf (m i) := by
    have stable := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (@IsOpenImmersion)
    exact MorphismProperty.of_isPullback (chartPullback F (B.f i) (r i)).flip
      (MorphismProperty.relative_map (P := @IsOpenImmersion) (F := yoneda) (B.map_prop i))
  have covers : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc m) := by
    constructor
    intro W x
    apply Scheme.zariskiTopology.superset_covering _
      (Scheme.zariskiTopology.pullback_stable x.1 B.mem_grothendieckTopology)
    rintro V g ⟨_, b, _, ⟨i⟩, h⟩
    let Z := Over.mk b
    let x' := (total F).map g.op x
    obtain ⟨z, hz⟩ := exists_pack F ((Over.map (B.f i)).obj Z) x' h.symm
    let k : Z ⟶ P i := (r i).homEquiv.symm z
    refine ⟨(Sigma.ι (fun j ↦ yoneda.obj (P j).left) i).app (op V) k.left, ?_⟩
    have hι := ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_comp_desc m i) (op V)) k.left
    exact hι.trans ((chartMap_apply F (B.f i) (r i) k).trans
      ((congrArg (pack F _) ((r i).homEquiv.apply_symm_apply z)).trans hz))
  obtain ⟨Y, ⟨rep⟩⟩ := Scheme.LocalRepresentability.isRepresentable (F := A) opn
  exact ⟨_, ⟨repOfTotal F rep⟩⟩

end Geometry

end SliceRepresentability
end AlgebraicGeometry.RootStackArtin
