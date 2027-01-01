/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePointSections
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Section coordinates on test schemes

A scheme representing the affine tests over a stack point also represents compatible
families on arbitrary tests. The proof only glues maps of schemes.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

namespace Sections

variable {M : FPModule X} {t u v : Total X}

@[expose] public section

/-- For an `FPModule` on a stack over a small scheme, a scheme representing sections
over a point, with coordinate bijections natural for all total arrows into that point. -/
structure Representation (M : FPModule X) (t : Total X) where
  space : Scheme.{0}
  proj : space ⟶ t.base.left
  coord : ∀ {u : Total X}, (u ⟶ t) → Sections M u → (u.base.left ⟶ space)
  over : ∀ {u : Total X} (f : u ⟶ t) (s), coord f s ≫ proj = f.base.left
  natural : ∀ {u v : Total X} (k : v ⟶ u) (f : u ⟶ t) (s),
    k.base.left ≫ coord f s = coord (k ≫ f) (res k s)
  inj : ∀ {u : Total X} (f : u ⟶ t), Function.Injective (coord f)
  surj : ∀ {u : Total X} (f : u ⟶ t) (g : u.base.left ⟶ space),
    g ≫ proj = f.base.left → ∃ s, coord f s = g

/-- For an `FPModule` on a stack over a small scheme, a scheme representing the original
module over a point on affine tests alone, naturally in the affine test. -/
structure AffineRepresentation (M : FPModule X) (t : Total X) where
  space : Scheme.{0}
  proj : space ⟶ t.base.left
  coord : ∀ (a : AffinePoint X), (a.obj ⟶ t) → M.presheaf.obj (op a) →
    (a.obj.base.left ⟶ space)
  over : ∀ a (f : a.obj ⟶ t) (s), coord a f s ≫ proj = f.base.left
  natural : ∀ {a b : AffinePoint X} (k : a ⟶ b) (f : b.obj ⟶ t) (s),
    k.hom.base.left ≫ coord b f s = coord a (k.hom ≫ f) (M.presheaf.restrictₛₗ k.op s)
  inj : ∀ a (f : a.obj ⟶ t), Function.Injective (coord a f)
  surj : ∀ a (f : a.obj ⟶ t) (g : a.obj.base.left ⟶ space),
    g ≫ proj = f.base.left → ∃ s, coord a f s = g

end

private theorem glue {Z : Scheme.{0}} (l : ∀ a : AffinePoint X,
    (a.obj ⟶ u) → (a.obj.base.left ⟶ Z))
    (h : ∀ {a b : AffinePoint X} (k : a ⟶ b) (f : b.obj ⟶ u),
      k.hom.base.left ≫ l b f = l a (k.hom ≫ f)) :
    ∃ m : u.base.left ⟶ Z, ∀ a (f : a.obj ⟶ u), f.base.left ≫ m = l a f := by
  have compat (a b : AffinePoint X) (f : a.obj ⟶ u) (g : b.obj ⟶ u)
      {V : Scheme.{0}} (x : V ⟶ a.obj.base.left) (y : V ⟶ b.obj.base.left)
      (w : x ≫ f.base.left = y ≫ g.base.left) : x ≫ l a f = y ≫ l b g := by
    apply V.affineCover.hom_ext
    intro i
    let r := V.affineCover.f i
    let z := r ≫ x ≫ f.base.left
    let c : AffinePoint X := ⟨test u z, inferInstanceAs (IsAffine (V.affineCover.X i))⟩
    obtain ⟨p, ⟨hp, ep⟩, _⟩ := factor (arrow u z) f (r ≫ x) (Category.assoc ..)
    obtain ⟨q, ⟨hq, eq⟩, _⟩ := factor (arrow u z) g (r ≫ y) (by
      change _ = z
      rw [Category.assoc, ← w])
    have H (d : AffinePoint X) (e : d.obj ⟶ u) (k : c.obj ⟶ d.obj)
        (he : k ≫ e = arrow u z) : k.base.left ≫ l d e = l c (arrow u z) := by
      rw [← he]
      exact h (ObjectProperty.homMk k) e
    change r ≫ x ≫ _ = r ≫ y ≫ _
    rw [← Category.assoc, ← Category.assoc, ← hp, ← hq, H a f p ep, H b g q eq]
  let C := u.base.left.affineCover
  let a : C.I₀ → AffinePoint X := fun i =>
    ⟨test u (C.f i), inferInstanceAs (IsAffine (u.base.left.affineCover.X i))⟩
  let m (i : C.I₀) : C.X i ⟶ Z := l (a i) (arrow u (C.f i))
  have w (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ m i =
      pullback.snd (C.f i) (C.f j) ≫ m j :=
    compat (a i) (a j) (arrow u _) (arrow u _) _ _ pullback.condition
  refine ⟨C.glueMorphisms m w, fun b g => ?_⟩
  apply Scheme.Cover.hom_ext (C.pullback₁ g.base.left)
  intro i
  change pullback.fst g.base.left (C.f i) ≫ g.base.left ≫ _ =
    pullback.fst g.base.left (C.f i) ≫ _
  rw [pullback.condition_assoc, C.ι_glueMorphisms]
  exact compat (a i) b (arrow u _) g _ _ pullback.condition.symm

namespace AffineRepresentation

variable (A : AffineRepresentation M t)

private theorem exists_coord (f : u ⟶ t) (s : Sections M u) :
    ∃ m : u.base.left ⟶ A.space, ∀ a (g : a.obj ⟶ u),
      g.base.left ≫ m = A.coord a (g ≫ f) (s.val a g) := by
  apply glue (fun a g => A.coord a (g ≫ f) (s.val a g))
  intro a b k g
  rw [A.natural, s.natural, Category.assoc]

private def global (f : u ⟶ t) (s : Sections M u) :=
  (A.exists_coord f s).choose

private theorem spec (f : u ⟶ t) (s : Sections M u) (a : AffinePoint X) (g : a.obj ⟶ u) :
    g.base.left ≫ A.global f s = A.coord a (g ≫ f) (s.val a g) :=
  (A.exists_coord f s).choose_spec a g

private theorem hom_ext {Z : Scheme.{0}} {f g : u.base.left ⟶ Z}
    (h : ∀ (a : AffinePoint X) (k : a.obj ⟶ u), k.base.left ≫ f = k.base.left ≫ g) :
    f = g := by
  apply u.base.left.affineCover.hom_ext
  intro i
  let m := u.base.left.affineCover.f i
  exact h ⟨test u m, inferInstanceAs (IsAffine (u.base.left.affineCover.X i))⟩ (arrow u m)

/-- For an `FPModule` on a stack over a small scheme, a representation over one point
on affine tests extends to compatible families on every test over that point. -/
public def extend : Representation M t where
  space := A.space
  proj := A.proj
  coord := A.global
  over {u} f s := by
    apply hom_ext (u := u)
    intro a k
    rw [← Category.assoc, A.spec, A.over]
    rfl
  natural {u v} k f s := by
    apply hom_ext (u := v)
    intro a g
    rw [← Category.assoc, A.spec]
    change (g ≫ k).base.left ≫ A.global f s = _
    rw [A.spec, Category.assoc]
    rfl
  inj f s s' w := by
    ext a g
    apply A.inj a (g ≫ f)
    rw [← A.spec, ← A.spec, w]
  surj {u} f g w := by
    choose v hv using fun (a : AffinePoint X) (k : a.obj ⟶ u) =>
      A.surj a (k ≫ f) (k.base.left ≫ g) (by rw [Category.assoc, w]; rfl)
    have hn {a b : AffinePoint X} (l : a ⟶ b) (k : b.obj ⟶ u) :
        M.presheaf.restrictₛₗ l.op (v b k) = v a (l.hom ≫ k) := by
      apply A.inj a ((l.hom ≫ k) ≫ f)
      rw [hv, Category.assoc, ← A.natural, hv, ← Category.assoc]
      rfl
    refine ⟨⟨v, hn⟩, hom_ext (u := u) fun a k => ?_⟩
    rw [A.spec]
    exact hv a k

end AffineRepresentation

namespace Representation

variable (A : Representation M u) (B : Representation M t)

private def universal : Sections M (test u A.proj) :=
  (A.surj (arrow u A.proj) (𝟙 _) (Category.id_comp _)).choose

private theorem universal_spec :
    A.coord (arrow u A.proj) A.universal = 𝟙 A.space :=
  (A.surj (arrow u A.proj) (𝟙 _) (Category.id_comp _)).choose_spec

/-- On a stack over a small scheme, a total arrow between points with representations
of the same `FPModule` induces a map of their representing schemes. -/
public def map (f : u ⟶ t) : A.space ⟶ B.space :=
  B.coord (arrow u A.proj ≫ f) A.universal

/-- For representations of one `FPModule` at two points of a stack over a
small scheme, the map induced by a total arrow lies over its base map by `Representation.over`. -/
public theorem map_proj (f : u ⟶ t) : A.map B f ≫ B.proj = A.proj ≫ f.base.left :=
  B.over _ _

public theorem coord_map (f : u ⟶ t) (g : v ⟶ u) (s : Sections M v) :
    A.coord g s ≫ A.map B f = B.coord (g ≫ f) s := by
  obtain ⟨k, ⟨hk, he⟩, _⟩ := factor g (arrow u A.proj) (A.coord g s) (A.over g s)
  have hs : res k A.universal = s := by
    apply A.inj g
    have h := A.natural k (arrow u A.proj) A.universal
    erw [A.universal_spec, Category.comp_id, he, hk] at h
    exact h.symm
  rw [← hk, map, B.natural, ← Category.assoc, he, hs]

public theorem map_ext {Y : Scheme.{0}} {m n : A.space ⟶ Y}
    (h : ∀ {v : Total X} (g : v ⟶ u) (s : Sections M v),
      A.coord g s ≫ m = A.coord g s ≫ n) : m = n := by
  have e := h (arrow u A.proj) A.universal
  erw [A.universal_spec, Category.id_comp, Category.id_comp] at e
  exact e

/-- On a stack over a small scheme, representations of one `FPModule` over two points
form a pullback square along any total arrow between them. -/
public theorem isPullback (f : u ⟶ t) :
    IsPullback (A.map B f) A.proj B.proj f.base.left := by
  have lift (c : PullbackCone B.proj f.base.left) :
      ∃! l : c.pt ⟶ A.space, l ≫ A.map B f = c.fst ∧ l ≫ A.proj = c.snd := by
    let g := arrow u c.snd
    obtain ⟨s, hs⟩ := B.surj (g ≫ f) c.fst c.condition
    refine ⟨A.coord g s, ⟨(A.coord_map B f g s).trans hs, A.over _ _⟩, ?_⟩
    rintro l ⟨hl, hp⟩
    obtain ⟨r, rfl⟩ := A.surj g l hp
    rw [A.coord_map] at hl
    rw [B.inj (g ≫ f) (hl.trans hs.symm)]
  exact ⟨⟨A.map_proj B f⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => (lift c).choose)
    (fun c => (lift c).choose_spec.1.1) (fun c => (lift c).choose_spec.1.2)
    (fun c l h k => (lift c).choose_spec.2 l ⟨h,k⟩)⟩⟩

end Representation
end Sections
end AlgebraicGeometry.StackVectorBundles
