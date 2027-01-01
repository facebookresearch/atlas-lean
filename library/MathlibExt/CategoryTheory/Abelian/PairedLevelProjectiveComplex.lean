/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import MathlibExt.CategoryTheory.Abelian.FreeAbelianRepresentable
public import MathlibExt.CategoryTheory.Abelian.PairedLevelComplexDiagram

/-!
# The paired-level complex of free representables

In degree `n`, the complex is the direct sum of the free abelian
representables of the two points at level `n`. Both generators at the next
level map to the difference of the two lower generators. Thinness of the
paired-level category makes the two-step composites equal, so this is an
actual complex of projective diagrams with a constant augmentation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CategoryTheory.PairedLevelProjectiveComplex

open CategoryTheory Limits Opposite Topology.PairedLevel CategoryTheory.Preadditive

abbrev PL := Topology.PairedLevel

/-- The generators of the two free representables at a point. -/
abbrev Basis (n : ℕ) (x : PL) := Σ b : Bool, (⟨n, b⟩ : PL) ⟶ x

/-- The two representable sets, with their actual postcomposition maps. -/
def basisFunctor (n : ℕ) : PL ⥤ Type where
  obj := Basis n
  map f := ↾fun a => ⟨a.1, a.2 ≫ f⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, f⟩
    change (⟨b, f ≫ 𝟙 x⟩ : Basis n x) = ⟨b, f⟩
    rw [Category.comp_id]
  map_comp {x y z} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, h⟩
    change (⟨b, h ≫ (f ≫ g)⟩ : Basis n z) = ⟨b, (h ≫ f) ≫ g⟩
    rw [Category.assoc]

/-- The free abelian diagram on the two points at a level. -/
def obj (n : ℕ) : PL ⥤ AddCommGrpCat :=
  basisFunctor n ⋙ AddCommGrpCat.free

/-- The first free representable is included by its own generators. -/
def inl (n : ℕ) : FreeAbelianRepresentable.obj (main n) ⟶ obj n where
  app x := AddCommGrpCat.ofHom (FreeAbelianGroup.map fun f => ⟨false, f⟩)
  naturality x y f := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro g
    rfl

/-- The second free representable is included by its own generators. -/
def inr (n : ℕ) : FreeAbelianRepresentable.obj (other n) ⟶ obj n where
  app x := AddCommGrpCat.ofHom (FreeAbelianGroup.map fun f => ⟨true, f⟩)
  naturality x y f := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro g
    rfl

@[simp]
theorem inl_of (n : ℕ) (x : PL) (f : main n ⟶ x) :
    (inl n).app x (FreeAbelianGroup.of f) = FreeAbelianGroup.of ⟨false, f⟩ :=
  rfl

@[simp]
theorem inr_of (n : ℕ) (x : PL) (f : other n ⟶ x) :
    (inr n).app x (FreeAbelianGroup.of f) = FreeAbelianGroup.of ⟨true, f⟩ :=
  rfl

/-- The map specified independently on the two actual representable summands. -/
def desc {F : PL ⥤ AddCommGrpCat} (n : ℕ)
    (f : FreeAbelianRepresentable.obj (main n) ⟶ F)
    (g : FreeAbelianRepresentable.obj (other n) ⟶ F) : obj n ⟶ F where
  app x := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun a =>
    match a with
    | ⟨false, h⟩ => f.app x (FreeAbelianGroup.of h)
    | ⟨true, h⟩ => g.app x (FreeAbelianGroup.of h))
  naturality x y u := by
    let values (z : PL) (a : Basis n z) : F.obj z :=
      match a with
      | ⟨false, h⟩ => f.app z (FreeAbelianGroup.of h)
      | ⟨true, h⟩ => g.app z (FreeAbelianGroup.of h)
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    rintro ⟨b, h⟩
    change FreeAbelianGroup.lift (values y)
        (FreeAbelianGroup.map (fun a : Basis n x => ⟨a.1, a.2 ≫ u⟩)
          (FreeAbelianGroup.of ⟨b, h⟩)) =
      F.map u (FreeAbelianGroup.lift (values x) (FreeAbelianGroup.of ⟨b, h⟩))
    simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
    cases b
    · exact ConcreteCategory.congr_hom (f.naturality u) (FreeAbelianGroup.of h)
    · exact ConcreteCategory.congr_hom (g.naturality u) (FreeAbelianGroup.of h)

private theorem desc_apply_of {F : PL ⥤ AddCommGrpCat} (n : ℕ)
    (f : FreeAbelianRepresentable.obj (main n) ⟶ F)
    (g : FreeAbelianRepresentable.obj (other n) ⟶ F) (x : PL) (a : Basis n x) :
    (desc n f g).app x (FreeAbelianGroup.of a) =
      (match a with
      | ⟨false, h⟩ => f.app x (FreeAbelianGroup.of h)
      | ⟨true, h⟩ => g.app x (FreeAbelianGroup.of h)) := by
  let values (b : Basis n x) : F.obj x :=
    match b with
    | ⟨false, h⟩ => f.app x (FreeAbelianGroup.of h)
    | ⟨true, h⟩ => g.app x (FreeAbelianGroup.of h)
  change FreeAbelianGroup.lift values (FreeAbelianGroup.of a) = values a
  exact FreeAbelianGroup.lift_apply_of values a

@[reassoc (attr := simp)]
theorem inl_desc {F : PL ⥤ AddCommGrpCat} (n : ℕ)
    (f : FreeAbelianRepresentable.obj (main n) ⟶ F)
    (g : FreeAbelianRepresentable.obj (other n) ⟶ F) : inl n ≫ desc n f g = f := by
  apply NatTrans.ext
  funext x
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  intro h
  change (desc n f g).app x ((inl n).app x (FreeAbelianGroup.of h)) =
    f.app x (FreeAbelianGroup.of h)
  exact Eq.trans
    (congrArg (fun a : FreeAbelianGroup (Basis n x) => (desc n f g).app x a) (inl_of n x h))
    (desc_apply_of n f g x ⟨false, h⟩)

@[reassoc (attr := simp)]
theorem inr_desc {F : PL ⥤ AddCommGrpCat} (n : ℕ)
    (f : FreeAbelianRepresentable.obj (main n) ⟶ F)
    (g : FreeAbelianRepresentable.obj (other n) ⟶ F) : inr n ≫ desc n f g = g := by
  apply NatTrans.ext
  funext x
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  intro h
  change (desc n f g).app x ((inr n).app x (FreeAbelianGroup.of h)) =
    g.app x (FreeAbelianGroup.of h)
  exact Eq.trans
    (congrArg (fun a : FreeAbelianGroup (Basis n x) => (desc n f g).app x a) (inr_of n x h))
    (desc_apply_of n f g x ⟨true, h⟩)

/-- The two summand inclusions determine a map from the free diagram. -/
theorem hom_ext {n : ℕ} {F : PL ⥤ AddCommGrpCat} {f g : obj n ⟶ F}
    (hl : inl n ≫ f = inl n ≫ g) (hr : inr n ≫ f = inr n ≫ g) : f = g := by
  apply NatTrans.ext
  funext x
  apply AddCommGrpCat.hom_ext
  refine FreeAbelianGroup.lift_ext (f.app x).hom (g.app x).hom ?_
  rintro ⟨b, h⟩
  cases b
  · have hx : (inl n).app x ≫ f.app x = (inl n).app x ≫ g.app x := NatTrans.congr_app hl x
    exact ConcreteCategory.congr_hom hx (FreeAbelianGroup.of h)
  · have hx : (inr n).app x ≫ f.app x = (inr n).app x ≫ g.app x := NatTrans.congr_app hr x
    exact ConcreteCategory.congr_hom hx (FreeAbelianGroup.of h)

/-- The explicit free diagram is the native biproduct of its two representables. -/
def biprodIso (n : ℕ) : obj n ≅
    FreeAbelianRepresentable.obj (main n) ⊞ FreeAbelianRepresentable.obj (other n) where
  hom := biprod.lift (desc n (𝟙 _) 0) (desc n 0 (𝟙 _))
  inv := biprod.desc (inl n) (inr n)
  hom_inv_id := by
    apply hom_ext <;> simp
  inv_hom_id := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.id_comp]
      apply biprod.hom_ext'
      · rw [← Category.assoc, biprod.inl_desc, inl_desc, biprod.inl_fst]
      · rw [← Category.assoc, biprod.inr_desc, inr_desc, biprod.inr_fst]
    · rw [Category.assoc, biprod.lift_snd, Category.id_comp]
      apply biprod.hom_ext'
      · rw [← Category.assoc, biprod.inl_desc, inl_desc, biprod.inl_snd]
      · rw [← Category.assoc, biprod.inr_desc, inr_desc, biprod.inr_snd]

/-- Every degree is projective by the earned native biproduct identification. -/
instance projective (n : ℕ) : Projective (obj n) :=
  Projective.of_iso (biprodIso n).symm inferInstance

/-- The first lower point maps to either next-level point. -/
def mainArrow (n : ℕ) (b : Bool) : main n ⟶ (⟨n + 1, b⟩ : PL) :=
  homOfLE (le_of_level_lt (by
    change n < n + 1
    exact Nat.lt_succ_self n))

/-- The second lower point maps to either next-level point. -/
def otherArrow (n : ℕ) (b : Bool) : other n ⟶ (⟨n + 1, b⟩ : PL) :=
  homOfLE (le_of_level_lt (by
    change n < n + 1
    exact Nat.lt_succ_self n))

/-- Each next-level summand maps to the same signed lower pair. -/
def branchDifferential (n : ℕ) (b : Bool) :
    FreeAbelianRepresentable.obj (⟨n + 1, b⟩ : PL) ⟶ obj n :=
  FreeAbelianRepresentable.map (mainArrow n b) ≫ inl n -
    FreeAbelianRepresentable.map (otherArrow n b) ≫ inr n

/-- The actual differential sends both generators to the lower difference. -/
def d (n : ℕ) : obj (n + 1) ⟶ obj n :=
  desc (n + 1) (branchDifferential n false) (branchDifferential n true)

/-- The two intermediate paths have identical images in the lower signed pair. -/
theorem branch_path (n : ℕ) (b : Bool) :
    FreeAbelianRepresentable.map (mainArrow (n + 1) b) ≫ branchDifferential n false =
      FreeAbelianRepresentable.map (otherArrow (n + 1) b) ≫
        branchDifferential n true := by
  let mainToMain : main n ⟶ main (n + 1) := mainArrow n false
  let mainToOther : main n ⟶ other (n + 1) := mainArrow n true
  let otherToMain : other n ⟶ main (n + 1) := otherArrow n false
  let otherToOther : other n ⟶ other (n + 1) := otherArrow n true
  let fromMain := mainArrow (n + 1) b
  let fromOther := otherArrow (n + 1) b
  have hm : mainToMain ≫ fromMain = mainToOther ≫ fromOther := Subsingleton.elim _ _
  have ho : otherToMain ≫ fromMain = otherToOther ≫ fromOther := Subsingleton.elim _ _
  have hl : FreeAbelianRepresentable.map fromMain ≫
        (FreeAbelianRepresentable.map mainToMain ≫ inl n) =
      FreeAbelianRepresentable.map fromOther ≫
        (FreeAbelianRepresentable.map mainToOther ≫ inl n) := by
    refine Eq.trans (FreeAbelianRepresentable.map_comp_assoc mainToMain fromMain (inl n)) ?_
    refine Eq.trans ?_
      (FreeAbelianRepresentable.map_comp_assoc mainToOther fromOther (inl n)).symm
    exact congrArg (fun f : main n ⟶ (⟨n + 1 + 1, b⟩ : PL) =>
      FreeAbelianRepresentable.map f ≫ inl n) hm
  have hr : FreeAbelianRepresentable.map fromMain ≫
        (FreeAbelianRepresentable.map otherToMain ≫ inr n) =
      FreeAbelianRepresentable.map fromOther ≫
        (FreeAbelianRepresentable.map otherToOther ≫ inr n) := by
    refine Eq.trans (FreeAbelianRepresentable.map_comp_assoc otherToMain fromMain (inr n)) ?_
    refine Eq.trans ?_
      (FreeAbelianRepresentable.map_comp_assoc otherToOther fromOther (inr n)).symm
    exact congrArg (fun f : other n ⟶ (⟨n + 1 + 1, b⟩ : PL) =>
      FreeAbelianRepresentable.map f ≫ inr n) ho
  change FreeAbelianRepresentable.map fromMain ≫
      (FreeAbelianRepresentable.map mainToMain ≫ inl n -
        FreeAbelianRepresentable.map otherToMain ≫ inr n) =
    FreeAbelianRepresentable.map fromOther ≫
      (FreeAbelianRepresentable.map mainToOther ≫ inl n -
        FreeAbelianRepresentable.map otherToOther ≫ inr n)
  refine Eq.trans (Preadditive.comp_sub _ _ _) ?_
  refine Eq.trans (congrArg₂ (· - ·) hl hr) ?_
  exact (Preadditive.comp_sub _ _ _).symm

/-- The signed branch composite vanishes by cancellation of those two paths. -/
theorem branch_d (n : ℕ) (b : Bool) : branchDifferential (n + 1) b ≫ d n = 0 := by
  change (FreeAbelianRepresentable.map (mainArrow (n + 1) b) ≫ inl (n + 1) -
    FreeAbelianRepresentable.map (otherArrow (n + 1) b) ≫ inr (n + 1)) ≫ d n = 0
  have hl : inl (n + 1) ≫ d n = branchDifferential n false :=
    inl_desc (n + 1) (branchDifferential n false) (branchDifferential n true)
  have hr : inr (n + 1) ≫ d n = branchDifferential n true :=
    inr_desc (n + 1) (branchDifferential n false) (branchDifferential n true)
  rw [Preadditive.sub_comp]
  apply sub_eq_zero.mpr
  rw [Category.assoc, Category.assoc, hl, hr]
  exact branch_path n b

@[reassoc (attr := simp)]
theorem d_comp_d (n : ℕ) : d (n + 1) ≫ d n = 0 := by
  apply hom_ext
  · have hl : inl (n + 1 + 1) ≫ d (n + 1) = branchDifferential (n + 1) false :=
      inl_desc (n + 1 + 1) (branchDifferential (n + 1) false)
        (branchDifferential (n + 1) true)
    rw [← Category.assoc, hl, comp_zero]
    exact branch_d n false
  · have hr : inr (n + 1 + 1) ≫ d (n + 1) = branchDifferential (n + 1) true :=
      inr_desc (n + 1 + 1) (branchDifferential (n + 1) false)
        (branchDifferential (n + 1) true)
    rw [← Category.assoc, hr, comp_zero]
    exact branch_d n true

/-- The actual augmented chain complex of projective diagrams. -/
def complex : ChainComplex (PL ⥤ AddCommGrpCat) ℕ :=
  ChainComplex.of obj d d_comp_d

@[simp]
theorem d_of (n : ℕ) (x : PL) (b : Bool) (f : (⟨n + 1, b⟩ : PL) ⟶ x) :
    (d n).app x (FreeAbelianGroup.of ⟨b, f⟩) =
      FreeAbelianGroup.of ⟨false, mainArrow n b ≫ f⟩ -
        FreeAbelianGroup.of ⟨true, otherArrow n b ≫ f⟩ := by
  have branch_of (c : Bool) (h : (⟨n + 1, c⟩ : PL) ⟶ x) :
      (branchDifferential n c).app x (FreeAbelianGroup.of h) =
        FreeAbelianGroup.of ⟨false, mainArrow n c ≫ h⟩ -
          FreeAbelianGroup.of ⟨true, otherArrow n c ≫ h⟩ := by
    change (inl n).app x
          ((FreeAbelianRepresentable.map (mainArrow n c)).app x (FreeAbelianGroup.of h)) -
        (inr n).app x
          ((FreeAbelianRepresentable.map (otherArrow n c)).app x (FreeAbelianGroup.of h)) = _
    simp only [FreeAbelianRepresentable.map_of]
    have hl : (inl n).app x (FreeAbelianGroup.of (mainArrow n c ≫ h)) =
        (FreeAbelianGroup.of ⟨false, mainArrow n c ≫ h⟩ : (obj n).obj x) :=
      inl_of n x (mainArrow n c ≫ h)
    have hr : (inr n).app x (FreeAbelianGroup.of (otherArrow n c ≫ h)) =
        (FreeAbelianGroup.of ⟨true, otherArrow n c ≫ h⟩ : (obj n).obj x) :=
      inr_of n x (otherArrow n c ≫ h)
    exact congrArg₂ (fun a b : (obj n).obj x => a - b) hl hr
  cases b
  · exact Eq.trans
      (desc_apply_of (n + 1) (branchDifferential n false) (branchDifferential n true) x ⟨false, f⟩)
      (branch_of false f)
  · exact Eq.trans
      (desc_apply_of (n + 1) (branchDifferential n false) (branchDifferential n true) x ⟨true, f⟩)
      (branch_of true f)

/-- The constant target of the augmentation. -/
def constant : PL ⥤ AddCommGrpCat :=
  (Functor.const PL).obj (AddCommGrpCat.of ℤ)

/-- Every generator of either degree-zero summand augments to one. -/
def augmentation : obj 0 ⟶ constant :=
  desc 0 (FreeAbelianRepresentable.desc constant (main 0) (1 : ℤ))
    (FreeAbelianRepresentable.desc constant (other 0) (1 : ℤ))

@[simp]
theorem augmentation_of (x : PL) (b : Bool) (f : (⟨0, b⟩ : PL) ⟶ x) :
    augmentation.app x (FreeAbelianGroup.of ⟨b, f⟩) = (1 : ℤ) := by
  have one_of (y : PL) (h : y ⟶ x) :
      (FreeAbelianRepresentable.desc constant y (1 : ℤ)).app x (FreeAbelianGroup.of h) =
        (1 : ℤ) :=
    Eq.trans (FreeAbelianRepresentable.desc_of constant y x (1 : ℤ) h)
      (AddCommGrpCat.id_apply (AddCommGrpCat.of ℤ) (1 : ℤ))
  let left := FreeAbelianRepresentable.desc constant (main 0) (1 : ℤ)
  let right := FreeAbelianRepresentable.desc constant (other 0) (1 : ℤ)
  cases b
  · exact Eq.trans (desc_apply_of 0 left right x ⟨false, f⟩) (one_of (main 0) f)
  · exact Eq.trans (desc_apply_of 0 left right x ⟨true, f⟩) (one_of (other 0) f)

@[reassoc (attr := simp)]
theorem d_augmentation : d 0 ≫ augmentation = 0 := by
  apply NatTrans.ext
  funext x
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  rintro ⟨b, f⟩
  let aug : FreeAbelianGroup (Basis 0 x) →+ ℤ := (augmentation.app x).hom
  change aug ((d 0).app x (FreeAbelianGroup.of ⟨b, f⟩)) = (0 : ℤ)
  refine Eq.trans (congrArg (fun a : FreeAbelianGroup (Basis 0 x) => aug a) (d_of 0 x b f)) ?_
  refine Eq.trans (map_sub aug _ _) ?_
  exact Eq.trans
    (congrArg₂ (fun a b : ℤ => a - b)
      (augmentation_of x false (mainArrow 0 b ≫ f))
      (augmentation_of x true (otherArrow 0 b ≫ f)))
    (sub_self (1 : ℤ))

end CategoryTheory.PairedLevelProjectiveComplex
