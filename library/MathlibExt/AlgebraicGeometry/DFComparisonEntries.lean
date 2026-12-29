/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DenominatorRootFamilies
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.EtaleLineComparisonSheaf
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.Algebra.Category.MonCat.Limits

/-!
# The sheaf of comparisons of two Deligne–Faltings structures

An entry records two labels and an isomorphism preserving the two sections. Keeping the
labels independent makes multiplication and restriction componentwise on labels. A monoidal
cartesian comparison along a map of monoids is a lift of its graph to this sheaf.
-/

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves DenominatorRootFamilies ModuleTensorPullbackSections

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace MathlibExt.AlgebraicGeometry.DFComparison

section Tensor

-- Naturality before specializing the sheafification adjunction.
variable {P Q : Type*} [Category P] [MonoidalCategory P] [Category Q]
  {S : P ⥤ Q} {G : Q ⥤ P} (adj : S ⊣ G)

private lemma unit_naturality {A B : Q} (a : A ⟶ B) :
    S.map (𝟙 (𝟙_ P) ⊗ₘ G.map a) ≫ S.map (λ_ (G.obj B)).hom ≫ adj.counit.app B =
    (S.map (λ_ (G.obj A)).hom ≫ adj.counit.app A) ≫ a := by
  rw [Category.assoc, ← Category.assoc, ← S.map_comp, id_tensorHom,
    leftUnitor_naturality, S.map_comp, Category.assoc]
  exact congrArg (S.map (λ_ (G.obj A)).hom ≫ ·) (adj.counit.naturality a)

private lemma left_naturality {A B C D E F : P} (a : A ⟶ B) (c : C ⟶ D) (e : E ⟶ F) :
    S.map ((adj.unit.app (A ⊗ C)) ▷ E) ≫ S.map (G.map (S.map (a ⊗ₘ c)) ⊗ₘ e) =
      S.map ((a ⊗ₘ c) ⊗ₘ e) ≫ S.map ((adj.unit.app (B ⊗ D)) ▷ F) := by
  rw [← S.map_comp, ← S.map_comp, whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight]
  exact congrArg (fun k => S.map (k ⊗ₘ e)) (adj.unit.naturality (a ⊗ₘ c)).symm

private lemma right_naturality {A B C D E F : P} (a : A ⟶ B) (c : C ⟶ D) (e : E ⟶ F) :
    S.map ((α_ A C E).hom ≫ A ◁ adj.unit.app (C ⊗ E)) ≫ S.map (a ⊗ₘ G.map (S.map (c ⊗ₘ e))) =
      S.map ((a ⊗ₘ c) ⊗ₘ e) ≫ S.map ((α_ B D F).hom ≫ B ◁ adj.unit.app (D ⊗ F)) := by
  rw [← S.map_comp, ← S.map_comp, Category.assoc, whiskerLeft_comp_tensorHom,
    ← Category.assoc _ (α_ B D F).hom, associator_naturality, Category.assoc,
    tensorHom_comp_whiskerLeft]
  exact congrArg (fun k => S.map ((α_ A C E).hom ≫ (a ⊗ₘ k))) (adj.unit.naturality (c ⊗ₘ e)).symm

variable {X : Scheme.{u}} {A B C D E F : X.Modules} (a : A ⟶ B) (c : C ⟶ D) (e : E ⟶ F)

private lemma unit_map : tensorMap (𝟙 (structureModule X)) a ≫ (tensorLeftUnit X B).hom =
    (tensorLeftUnit X A).hom ≫ a := by
  rw [tensorMap_eq, (forgetModules X).map_id]
  exact unit_naturality (moduleAdjunction X) a

private lemma swap_map :
    tensorMap a c ≫ (tensorSwap X B D).hom = (tensorSwap X A C).hom ≫ tensorMap c a := by
  rw [tensorMap_eq, tensorMap_eq, tensorSwap, tensorSwap, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Functor.map_comp, ← Functor.map_comp, BraidedCategory.braiding_naturality]

private def tripleMap : tripleTensor X A C E ⟶ tripleTensor X B D F :=
  (sheafifyModules X).map (((forgetModules X).map a ⊗ₘ (forgetModules X).map c) ⊗ₘ
    (forgetModules X).map e)

private lemma left_map :
    tripleLeft X A C E ≫ tensorMap (tensorMap a c) e = tripleMap a c e ≫ tripleLeft X B D F := by
  rw [tensorMap_eq, tensorMap_eq]
  exact left_naturality (moduleAdjunction X) ((forgetModules X).map a)
    ((forgetModules X).map c) ((forgetModules X).map e)

private lemma right_map :
    tripleRight X A C E ≫ tensorMap a (tensorMap c e) = tripleMap a c e ≫ tripleRight X B D F := by
  rw [tensorMap_eq, tensorMap_eq]
  exact right_naturality (moduleAdjunction X) ((forgetModules X).map a)
    ((forgetModules X).map c) ((forgetModules X).map e)

end Tensor

variable {X : Scheme.{u}} {A B : CommMonCat.{u}}
  {D : DeligneFaltingsChart X A} {E : DeligneFaltingsChart X B}

/-- A pair of labels whose lines are identified compatibly with their sections. -/
public structure Entry (D : DeligneFaltingsChart X A) (E : DeligneFaltingsChart X B) where
  fst : A
  snd : B
  iso : D.module fst ≅ E.module snd
  section_eq : D.sectionMap fst ≫ iso.hom = E.sectionMap snd

namespace Entry

/-- Two entries for the same charts are equal if their respective labels agree
and their line isomorphisms agree after transport along both label equalities. -/
public theorem ext {x y : Entry D E} (p : x.fst = y.fst) (q : x.snd = y.snd)
    (h : x.iso.hom ≫ eqToHom (congrArg E.module q) =
      eqToHom (congrArg D.module p) ≫ y.iso.hom) : x = y := by
  rcases x with ⟨a,b,e,s⟩
  rcases y with ⟨c,d,i,t⟩
  change a = c at p
  change b = d at q
  subst c d
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  cases Iso.ext (show e.hom = i.hom from h)
  rfl

/-- For equal entries, the square of their line isomorphisms and the maps induced
by the two label equalities commutes. -/
public lemma square {x y : Entry D E} (h : x = y) :
    x.iso.hom ≫ eqToHom (congrArg E.module (congrArg snd h)) =
      eqToHom (congrArg D.module (congrArg fst h)) ≫ y.iso.hom := by
  subst y
  simp

/-- The unit entry has both labels equal to `1`. Its isomorphism goes through the
structure module via the unit of `D` and the inverse unit of `E`. -/
public instance instOne : One (Entry D E) where
  one := ⟨1, 1, D.unit ≪≫ E.unit.symm, by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, D.unit_section, Category.id_comp,
      ← cancel_mono E.unit.hom, Iso.inv_hom_id, E.unit_section]⟩

/-- Multiply the labels componentwise and tensor the line isomorphisms, using the
inverse multiplication of `D` before the tensor product and the multiplication of `E` after it. -/
public instance instMul : Mul (Entry D E) where
  mul x y := ⟨x.fst * y.fst, x.snd * y.snd,
    (D.multiplication x.fst y.fst).symm ≪≫ tensorIso x.iso y.iso ≪≫
      E.multiplication x.snd y.snd, by
    rw [← D.multiplication_section, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.trans_hom]
    change tensorSection (D.sectionMap x.fst) (D.sectionMap y.fst) ≫
      tensorMap x.iso.hom y.iso.hom ≫ (E.multiplication _ _).hom = _
    rw [tensorSection, Category.assoc, ← Category.assoc (tensorMap _ _), ← tensorMap_comp,
      x.section_eq, y.section_eq, ← Category.assoc]
    exact E.multiplication_section x.snd y.snd⟩

private lemma one_iso : (1 : Entry D E).iso.hom = D.unit.hom ≫ E.unit.inv := rfl

/-- Multiplication in `D` followed by the product entry's isomorphism equals the
tensor product of the two entry maps followed by multiplication in `E`. -/
public lemma mul_iso (x y : Entry D E) :
    (D.multiplication x.fst y.fst).hom ≫ (x * y).iso.hom =
      tensorMap x.iso.hom y.iso.hom ≫ (E.multiplication x.snd y.snd).hom := by
  change _ ≫ (D.multiplication _ _).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  rfl

private lemma one_mul_entry (x : Entry D E) : 1 * x = x := by
  apply ext (one_mul x.fst) (one_mul x.snd)
  rw [← cancel_epi (D.multiplication (1 : Entry D E).fst x.fst).hom, ← Category.assoc,
    mul_iso 1 x, Category.assoc, one_iso]
  change tensorMap (D.unit.hom ≫ E.unit.inv) x.iso.hom ≫ (E.multiplication 1 x.snd).hom ≫
    eqToHom (congrArg E.module (one_mul x.snd)) = (D.multiplication 1 x.fst).hom ≫
      eqToHom (congrArg D.module (one_mul x.fst)) ≫ x.iso.hom
  rw [E.left_unit, ← Category.assoc, ← tensorMap_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.comp_id, ← Category.assoc (D.multiplication 1 x.fst).hom,
    D.left_unit, Category.assoc, ← unit_map, ← Category.assoc (tensorMap D.unit.hom _),
    ← tensorMap_comp, Category.comp_id, Category.id_comp]

private lemma mul_comm_entry (x y : Entry D E) : x * y = y * x := by
  apply ext (mul_comm x.fst y.fst) (mul_comm x.snd y.snd)
  rw [← cancel_epi (D.multiplication x.fst y.fst).hom, ← Category.assoc, mul_iso,
    Category.assoc, ← Category.assoc (D.multiplication _ _).hom, D.symmetry x.fst y.fst,
    Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, mul_iso, ← Category.assoc (tensorSwap X _ _).hom, ← swap_map,
    Category.assoc, E.symmetry x.snd y.snd]
  simp

private lemma left_product (x y z : Entry D E) :
    (tripleLeft X _ _ _ ≫ tensorMap (D.multiplication x.fst y.fst).hom (𝟙 (D.module z.fst)) ≫
      (D.multiplication (x.fst*y.fst) z.fst).hom) ≫ (x*y*z).iso.hom =
    tripleMap x.iso.hom y.iso.hom z.iso.hom ≫ tripleLeft X _ _ _ ≫
      tensorMap (E.multiplication x.snd y.snd).hom (𝟙 (E.module z.snd)) ≫
      (E.multiplication (x.snd*y.snd) z.snd).hom := by
  rw [Category.assoc, Category.assoc]
  erw [mul_iso (x*y) z]
  rw [← Category.assoc (tensorMap _ _),
    ← tensorMap_comp, mul_iso, Category.id_comp, ← Category.assoc (tripleMap _ _ _),
    ← left_map, Category.assoc, ← Category.assoc (tensorMap (tensorMap _ _) _),
    ← tensorMap_comp, Category.comp_id]
  rfl

private lemma right_product (x y z : Entry D E) :
    (tripleRight X _ _ _ ≫ tensorMap (𝟙 (D.module x.fst)) (D.multiplication y.fst z.fst).hom ≫
      (D.multiplication x.fst (y.fst*z.fst)).hom) ≫ (x*(y*z)).iso.hom =
    tripleMap x.iso.hom y.iso.hom z.iso.hom ≫ tripleRight X _ _ _ ≫
      tensorMap (𝟙 (E.module x.snd)) (E.multiplication y.snd z.snd).hom ≫
      (E.multiplication x.snd (y.snd*z.snd)).hom := by
  rw [Category.assoc, Category.assoc]
  erw [mul_iso x (y*z)]
  rw [← Category.assoc (tensorMap _ _),
    ← tensorMap_comp, mul_iso, Category.id_comp, ← Category.assoc (tripleMap _ _ _),
    ← right_map, Category.assoc, ← Category.assoc (tensorMap _ (tensorMap _ _)),
    ← tensorMap_comp, Category.comp_id]
  rfl

private lemma mul_assoc_entry (x y z : Entry D E) : x*y*z = x*(y*z) := by
  apply ext (mul_assoc x.fst y.fst z.fst) (mul_assoc x.snd y.snd z.snd)
  have p := left_product x y z
  have q := right_product x y z
  rw [D.associativity, E.associativity] at p
  have q' := congrArg (fun k => k ≫ eqToHom
    (congrArg E.module (mul_assoc x.snd y.snd z.snd).symm)) q
  simp only [Category.assoc] at p q'
  rw [← q'] at p
  have := (cancel_epi (tripleRight X (D.module x.fst) (D.module y.fst) (D.module z.fst))).mp p
  have := (cancel_epi (tensorIso (Iso.refl (D.module x.fst))
    (D.multiplication y.fst z.fst)).hom).mp this
  have := (cancel_epi (D.multiplication x.fst (y.fst*z.fst)).hom).mp this
  rw [← cancel_epi (eqToHom (congrArg D.module (mul_assoc x.fst y.fst z.fst).symm)),
    ← Category.assoc, this]
  simp

/-- The section-preserving comparisons between two Deligne–Faltings charts form a
commutative monoid under componentwise label multiplication and tensor product of comparisons. -/
public instance instCommMonoid : CommMonoid (Entry D E) where
  one_mul := by exact one_mul_entry
  mul_one x := by exact (mul_comm_entry x 1).trans (one_mul_entry x)
  mul_comm := by exact mul_comm_entry
  mul_assoc := by exact mul_assoc_entry

/-- Transport the comparison `x.iso` along `x.fst = a` and `x.snd = b` to obtain an
isomorphism from `D.module a` to `E.module b`. -/
@[expose] public def atLabels (x : Entry D E) {a : A} {b : B} (p : x.fst = a) (q : x.snd = b) :
    D.module a ≅ E.module b :=
  eqToIso (congrArg D.module p.symm) ≪≫ x.iso ≪≫ eqToIso (congrArg E.module q)

private lemma atLabels_section (x : Entry D E) {a : A} {b : B} (p : x.fst = a) (q : x.snd = b) :
    D.sectionMap a ≫ (x.atLabels p q).hom = E.sectionMap b := by
  subst a b
  simpa [atLabels] using x.section_eq

private lemma mk_atLabels (x : Entry D E) {a : A} {b : B} (p : x.fst = a) (q : x.snd = b) :
    (⟨a, b, x.atLabels p q, x.atLabels_section p q⟩ : Entry D E) = x := by
  subst a b
  apply Entry.ext rfl rfl
  simp [atLabels]

end Entry

open AlgebraicGeometry.Scheme.Modules GeometricHiggsFamilies

private lemma tensor_comparison_eq {Y : Scheme.{u}} {f : Y ⟶ X} (t t' : PullbackTensorData f)
    (L M : X.Modules) : (t.comparison L M).hom = (t'.comparison L M).hom := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply ((moduleAdjunction X).homEquiv
    ((forgetModules X).obj L ⊗ (forgetModules X).obj M) _).injective
  ext1 O
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  have e := (t.local_normalization L M O.unop (f ⁻¹ᵁ O.unop) le_rfl x y).trans
    (t'.local_normalization L M O.unop (f ⁻¹ᵁ O.unop) le_rfl x y).symm
  simp only [localPullbackOn, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply] at e
  exact e

/-- A comparison of charts along a scheme map and a map of labels, compatible with the
sections, unit and multiplication. Both reindexing and the comparisons on generators have
this form. -/
public structure Transport {Y : Scheme.{u}} (f : Y ⟶ X) {C : CommMonCat.{u}} (l : A →* C)
    (D : DeligneFaltingsChart X A) (D' : DeligneFaltingsChart Y C) where
  tensor : PullbackTensorData f
  cmp : ∀ a, (pullback f).obj (D.module a) ≅ D'.module (l a)
  section_eq : ∀ a, pullbackSection f (D.sectionMap a) ≫ (cmp a).hom = D'.sectionMap (l a)
  unit : (cmp 1).hom ≫ eqToHom (congrArg D'.module (map_one l)) ≫ D'.unit.hom =
    (pullback f).map D.unit.hom ≫ (pullbackStructureModuleIso f).hom
  mul : ∀ a b, (pullback f).map (D.multiplication a b).hom ≫ (cmp (a*b)).hom =
    (tensor.comparison (D.module a) (D.module b)).hom ≫ tensorMap (cmp a).hom (cmp b).hom ≫
      (D'.multiplication (l a) (l b)).hom ≫ eqToHom (congrArg D'.module (map_mul l a b).symm)

namespace Transport

variable {Y : Scheme.{u}} {f : Y ⟶ X} {C F : CommMonCat.{u}} {l : A →* C} {r : B →* F}
  {D' : DeligneFaltingsChart Y C} {E' : DeligneFaltingsChart Y F}
  (p : Transport f l D D') (q : Transport f r E E')

/-- Pull the isomorphism back, conjugating it by the two chart comparisons. -/
@[expose] public def apply (x : Entry D E) : Entry D' E' where
  fst := l x.fst
  snd := r x.snd
  iso := (p.cmp x.fst).symm ≪≫ (pullback f).mapIso x.iso ≪≫ q.cmp x.snd
  section_eq := by
    rw [← p.section_eq, ← q.section_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.trans_hom, Functor.mapIso_hom]
    simp only [pullbackSection, Category.assoc, ← Functor.map_comp_assoc, x.section_eq]

/-- For two chart transports along the same scheme map, the transported entry's
isomorphism intertwines the two chart comparisons with the pullback of the original isomorphism. -/
public lemma square (x : Entry D E) :
    (p.cmp x.fst).hom ≫ (p.apply q x).iso.hom = (pullback f).map x.iso.hom ≫ (q.cmp x.snd).hom := by
  simp [apply]

private lemma apply_one : p.apply q 1 = 1 := by
  apply Entry.ext (map_one l) (map_one r)
  rw [← cancel_mono E'.unit.hom, Category.assoc, Category.assoc, Entry.one_iso,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (p.cmp (1 : Entry D E).fst).hom, ← Category.assoc, square, Category.assoc]
  change (pullback f).map (D.unit.hom ≫ E.unit.inv) ≫ (q.cmp 1).hom ≫
    eqToHom (congrArg E'.module (map_one r)) ≫ E'.unit.hom = (p.cmp 1).hom ≫
      eqToHom (congrArg D'.module (map_one l)) ≫ D'.unit.hom
  rw [p.unit, q.unit, ← Category.assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private lemma apply_mul (x y : Entry D E) : p.apply q (x*y) = p.apply q x * p.apply q y := by
  apply Entry.ext (map_mul l x.fst y.fst) (map_mul r x.snd y.snd)
  rw [← cancel_epi (p.cmp (x*y).fst).hom, ← Category.assoc, square,
    ← cancel_epi ((pullback f).map (D.multiplication x.fst y.fst).hom),
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, Entry.mul_iso, Functor.map_comp]
  let a := p.apply q x
  let b := p.apply q y
  change ((pullback f).map (tensorMap x.iso.hom y.iso.hom) ≫
    (pullback f).map (E.multiplication x.snd y.snd).hom) ≫ (q.cmp (x.snd*y.snd)).hom ≫
      eqToHom (congrArg E'.module (map_mul r x.snd y.snd)) =
    (pullback f).map (D.multiplication x.fst y.fst).hom ≫ (p.cmp (x.fst*y.fst)).hom ≫
      eqToHom (congrArg D'.module (map_mul l x.fst y.fst)) ≫ (a*b).iso.hom
  rw [Category.assoc, ← Category.assoc ((pullback f).map (E.multiplication _ _).hom),
    q.mul, ← Category.assoc ((pullback f).map (D.multiplication _ _).hom), p.mul]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  rw [← Category.assoc, tensor_comparison_eq q.tensor p.tensor, p.tensor.naturality,
    Category.assoc, ← Category.assoc (tensorMap _ _), ← tensorMap_comp, ← square, ← square,
    tensorMap_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Entry.mul_iso a b).symm)

/-- Transport on entries is multiplicative. -/
@[expose] public def map : Entry D E →* Entry D' E' where
  toFun := p.apply q
  map_one' := by exact apply_one p q
  map_mul' := by exact apply_mul p q

end Transport

section Site

variable {M N : MonoidSheaf X} (P : Structure M) (Q : Structure N) {U V W : X.Etale}

/-- The transport on the charts of one structure along a small étale morphism. -/
@[expose] public def reindex (f : V ⟶ U) :
    Transport f.left (M.obj.map f.op).hom (P.chart U) (P.chart V) where
  tensor := P.tensorPullback f
  cmp := P.reindex f
  section_eq := P.reindex_section f
  unit := P.reindex_unit f
  mul := P.reindex_multiplication f

/-- The two-label entries over one object of the site. -/
public abbrev At (U : X.Etale) := Entry (P.chart U) (Q.chart U)

/-- Restriction of an entry uses the specified cartesian identifications. -/
public abbrev res (f : V ⟶ U) : At P Q U →* At P Q V :=
  (reindex P f).map (reindex Q f)

/-- For a morphism `f` in the small étale site, reindexing by `P` and then applying
the restricted entry's isomorphism agrees with pulling back the original isomorphism along
`f.left` and then reindexing by `Q`. -/
public lemma res_iso (f : V ⟶ U) (x : At P Q U) :
    (P.reindex f x.fst).hom ≫ (res P Q f x).iso.hom =
      (pullback f.left).map x.iso.hom ≫ (Q.reindex f x.snd).hom :=
  Transport.square (reindex P f) (reindex Q f) x

private lemma res_id (x : At P Q U) : res P Q (𝟙 U) x = x := by
  apply Entry.ext (ConcreteCategory.congr_hom (M.obj.map_id (op U)) x.fst)
    (ConcreteCategory.congr_hom (N.obj.map_id (op U)) x.snd)
  rw [← cancel_epi (P.reindex (𝟙 U) x.fst).hom, ← Category.assoc, res_iso, Category.assoc,
    Q.identity, ← Category.assoc, P.identity]
  exact (pullbackId U.left).hom.naturality x.iso.hom

private lemma res_comp (f : V ⟶ U) (g : W ⟶ V) (x : At P Q U) :
    res P Q (g ≫ f) x = res P Q g (res P Q f x) := by
  apply Entry.ext (mapComposition M f g x.fst) (mapComposition N f g x.snd)
  rw [← cancel_epi (P.reindex (g ≫ f) x.fst).hom, ← Category.assoc, res_iso, Category.assoc,
    P.composition, Q.composition]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  have h := (pullbackComp g.left f.left).inv.naturality x.iso.hom
  change (pullback (g.left ≫ f.left)).map x.iso.hom ≫ _ =
    _ ≫ (pullback g.left).map ((pullback f.left).map x.iso.hom) at h
  erw [← Category.assoc, h, Category.assoc]
  have e := res_iso P Q g (res P Q f x)
  erw [e]
  rw [← Category.assoc ((pullback g.left).map _), ← Functor.map_comp, ← res_iso,
    Functor.map_comp, Category.assoc]
  rfl

/-- The presheaf of section-preserving line isomorphisms, with both labels. -/
@[expose] public def presheaf : X.Etaleᵒᵖ ⥤ CommMonCat.{u} where
  obj U := CommMonCat.of (At P Q U.unop)
  map f := CommMonCat.ofHom (res P Q f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    exact fun x => res_id P Q x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun x => res_comp P Q f.unop g.unop x

private lemma elements (M : MonoidSheaf X) :
    Presieve.IsSheaf X.smallEtaleTopology (M.obj ⋙ forget CommMonCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (Presheaf.isSheaf_comp_of_isSheaf _ _ _ M.property)

private abbrev Fiber (a : M.obj.obj (op U)) (b : N.obj.obj (op U)) (f : V ⟶ U) :=
  (P.chart V).module (M.obj.map f.op a) ≅ (Q.chart V).module (N.obj.map f.op b)

private def conjugate (a : M.obj.obj (op U)) (b : N.obj.obj (op U))
    (f : V ⟶ U) (e : Fiber P Q a b f) :=
  P.reindex f a ≪≫ e ≪≫ (Q.reindex f b).symm

private lemma conjugate_sq (a : M.obj.obj (op U)) (b : N.obj.obj (op U))
    (f : V ⟶ U) (e : Fiber P Q a b f) :
    (conjugate P Q a b f e).hom ≫ (Q.reindex f b).hom = (P.reindex f a).hom ≫ e.hom := by
  simp [conjugate]

private lemma conjugate_comp (a : M.obj.obj (op U)) (b : N.obj.obj (op U))
    (f : V ⟶ U) (g : W ⟶ V) (e : Fiber P Q a b f) (d : Fiber P Q a b (g ≫ f))
    (he : (P.chart V).sectionMap (M.obj.map f.op a) ≫ e.hom =
      (Q.chart V).sectionMap (N.obj.map f.op b))
    (hd : (P.chart W).sectionMap (M.obj.map (g ≫ f).op a) ≫ d.hom =
      (Q.chart W).sectionMap (N.obj.map (g ≫ f).op b))
    (h : (⟨_, _, d, hd⟩ : At P Q W) = res P Q g ⟨_, _, e, he⟩) :
    (conjugate P Q a b (g ≫ f) d).hom ≫
      (pullbackComp g.left f.left).inv.app ((Q.chart U).module b) =
      (pullbackComp g.left f.left).inv.app ((P.chart U).module a) ≫
        (pullback g.left).map (conjugate P Q a b f e).hom := by
  let y : At P Q V := ⟨_, _, e, he⟩
  have sq : d.hom ≫ eqToHom (congrArg (Q.chart W).module (mapComposition N f g b)) =
      eqToHom (congrArg (P.chart W).module (mapComposition M f g a)) ≫ (res P Q g y).iso.hom :=
    Entry.square h
  rw [← cancel_mono ((pullback g.left).map (Q.reindex f b).hom ≫
    (Q.reindex g (N.obj.map f.op b)).hom), Category.assoc, Category.assoc,
    ← Category.assoc ((pullback g.left).map _), ← Functor.map_comp, conjugate_sq, Functor.map_comp,
    Category.assoc]
  have hc (R : MonoidSheaf X) (T : Structure R) (c : R.obj.obj (op U)) :
      (pullbackComp g.left f.left).inv.app ((T.chart U).module c) ≫
        (pullback g.left).map (T.reindex f c).hom ≫ (T.reindex g (R.obj.map f.op c)).hom =
      (T.reindex (g ≫ f) c).hom ≫
        eqToHom (congrArg (T.chart W).module (mapComposition R f g c)) := by
    rw [T.composition]
    simp
  rw [hc N Q b, ← Category.assoc, conjugate_sq, Category.assoc, sq,
    ← Category.assoc, ← hc M P a, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (res_iso P Q g y))

variable {S : Sieve U}

private lemma glue_fixed (hS : S ∈ X.smallEtaleTopology U)
    (a : M.obj.obj (op U)) (b : N.obj.obj (op U))
    (e : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → Fiber P Q a b f)
    (he : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f),
      (P.chart V).sectionMap (M.obj.map f.op a) ≫ (e f hf).hom =
        (Q.chart V).sectionMap (N.obj.map f.op b))
    (hc : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      (⟨_, _, e (g ≫ f) (S.downward_closed hf g), he _ _⟩ : At P Q W) =
        res P Q g ⟨_, _, e f hf, he f hf⟩) :
    ∃ x : At P Q U, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f),
      res P Q f x = ⟨_, _, e f hf, he f hf⟩ := by
  obtain ⟨i, hi⟩ := EtaleLineComparison.exists_iso hS ((P.chart U).line a) ((Q.chart U).line b)
    (fun _ f hf => conjugate P Q a b f (e f hf))
    (fun _ _ f g hf => conjugate_comp P Q a b f g _ _ (he f hf) (he _ _) (hc f g hf))
  have sq {V : X.Etale} (f : V ⟶ U) (hf : S f) :
      (pullback f.left).map i.hom ≫ (Q.reindex f b).hom = (P.reindex f a).hom ≫ (e f hf).hom := by
    rw [hi f hf, conjugate_sq]
  have sec : (P.chart U).sectionMap a ≫ i.hom = (Q.chart U).sectionMap b := by
    apply EtaleLineComparison.hom_ext hS ((Q.chart U).line b)
    intro V f hf
    rw [← cancel_epi (pullbackStructureModuleIso f.left).inv, Functor.map_comp, ← Category.assoc]
    change pullbackSection f.left ((P.chart U).sectionMap a) ≫ (pullback f.left).map i.hom =
      pullbackSection f.left ((Q.chart U).sectionMap b)
    rw [← cancel_mono (Q.reindex f b).hom, Category.assoc, sq f hf, ← Category.assoc,
      P.reindex_section, Q.reindex_section, he f hf]
  refine ⟨⟨a, b, i, sec⟩, fun V f hf => ?_⟩
  refine Entry.ext (x := res P Q f ⟨a,b,i,sec⟩) (y := ⟨_, _, e f hf, he f hf⟩) rfl rfl ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (cancel_epi (P.reindex f a).hom).mp ((res_iso P Q f ⟨a, b, i, sec⟩).trans (sq f hf))

private lemma separated (hS : S ∈ X.smallEtaleTopology U) {x y : At P Q U}
    (h : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → res P Q f x = res P Q f y) : x = y := by
  have h₁ : x.fst = y.fst := (elements M S hS).isSeparatedFor.ext
    (fun _ f hf => congrArg Entry.fst (h f hf))
  have h₂ : x.snd = y.snd := (elements N S hS).isSeparatedFor.ext
    (fun _ f hf => congrArg Entry.snd (h f hf))
  rcases x with ⟨a,b,i,s⟩
  rcases y with ⟨c,d,j,t⟩
  change a = c at h₁
  change b = d at h₂
  subst c d
  have ij : i.hom = j.hom := by
    apply EtaleLineComparison.hom_ext hS ((Q.chart U).line b)
    intro V f hf
    have w := Entry.square (h f hf)
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at w
    apply (cancel_mono (Q.reindex f b).hom).mp
    exact (res_iso P Q f ⟨a,b,i,s⟩).symm.trans
      ((congrArg ((P.reindex f a).hom ≫ ·) w).trans (res_iso P Q f ⟨a,b,j,t⟩))
  cases Iso.ext ij
  rfl

private lemma isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (presheaf P Q) := by
  -- Reflect first through monoids: this forgetful functor creates even large limits.
  refine Presheaf.isSheaf_of_isSheaf_comp _ (presheaf P Q)
    (forget₂ CommMonCat.{u} MonCat.{u} ⋙ forget MonCat.{u})
    ((isSheaf_iff_isSheaf_of_type _ _).mpr ?_)
  intro U S hS t ht
  have h := ht.to_sieveCompatible
  let x : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → At P Q V := fun _ f hf => t f hf
  let l : Presieve.FamilyOfElements (M.obj ⋙ forget CommMonCat) S.arrows :=
    fun _ f hf => (x f hf).fst
  let r : Presieve.FamilyOfElements (N.obj ⋙ forget CommMonCat) S.arrows :=
    fun _ f hf => (x f hf).snd
  obtain ⟨a, ha, -⟩ := elements M S hS l ((Presieve.compatible_iff_sieveCompatible l).mpr
    (fun _ _ f g hf => congrArg Entry.fst (h f g hf)))
  obtain ⟨b, hb, -⟩ := elements N S hS r ((Presieve.compatible_iff_sieveCompatible r).mpr
    (fun _ _ f g hf => congrArg Entry.snd (h f g hf)))
  have mk {V : X.Etale} (f : V ⟶ U) (hf : S f) :=
    (x f hf).mk_atLabels (ha f hf).symm (hb f hf).symm
  obtain ⟨y, hy⟩ := glue_fixed P Q hS a b
    (fun _ f hf => (x f hf).atLabels (ha f hf).symm (hb f hf).symm)
    (fun _ f hf => (x f hf).atLabels_section (ha f hf).symm (hb f hf).symm)
    (fun _ _ f g hf => (mk _ _).trans ((h f g hf).trans (congrArg (res P Q g) (mk f hf).symm)))
  have m : t.IsAmalgamation y := fun _ f hf => (hy f hf).trans (mk f hf)
  exact ⟨y, m, fun z hz => separated P Q hS (fun _ f hf => (hz f hf).trans (m f hf).symm)⟩

/-- Pairs of labels with an isomorphism of their lines preserving sections form an étale
sheaf of commutative monoids. -/
@[expose] public def sheaf : MonoidSheaf X := ⟨presheaf P Q, by exact isSheaf P Q⟩

/-- Projection to the label of the source line. -/
@[expose] public def fst : sheaf P Q ⟶ M where
  hom := {
    app := fun U => CommMonCat.ofHom (show At P Q U.unop →* M.obj.obj U from
      { toFun := Entry.fst, map_one' := rfl, map_mul' := fun _ _ => rfl })
    naturality := by intros; apply ConcreteCategory.hom_ext; intro; rfl }

/-- Projection to the label of the target line. -/
@[expose] public def snd : sheaf P Q ⟶ N where
  hom := {
    app := fun U => CommMonCat.ofHom (show At P Q U.unop →* N.obj.obj U from
      { toFun := Entry.snd, map_one' := rfl, map_mul' := fun _ _ => rfl })
    naturality := by intros; apply ConcreteCategory.hom_ext; intro; rfl }

end Site

section Graph

variable {M N : MonoidSheaf X} {P : Structure M} {Q : Structure N} {k : M ⟶ N}
  (h : ComparisonAlong k P Q)

/-- The entry associated to a comparison at a given label. -/
@[expose] public def entry (U : X.Etale) (a : M.obj.obj (op U)) : At P Q U :=
  ⟨a, k.hom.app (op U) a, h.comparison U a, h.section_eq U a⟩

private lemma entry_one (U : X.Etale) : entry h U 1 = 1 := by
  refine Entry.ext (x := entry h U 1) (y := 1) rfl (map_one (k.hom.app (op U)).hom) ?_
  rw [eqToHom_refl, Category.id_comp, Entry.one_iso, ← cancel_mono (Q.chart U).unit.hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.unit U

private lemma entry_mul (U : X.Etale) (a b : M.obj.obj (op U)) :
    entry h U (a*b) = entry h U a * entry h U b := by
  refine Entry.ext (x := entry h U (a*b)) (y := entry h U a * entry h U b) rfl
    (map_mul (k.hom.app (op U)).hom a b) ?_
  rw [eqToHom_refl, Category.id_comp, ← cancel_epi ((P.chart U).multiplication a b).hom,
    ← Category.assoc]
  change (((P.chart U).multiplication a b).hom ≫ (h.comparison U (a*b)).hom) ≫ _ = _
  rw [← h.multiplication, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  exact (Entry.mul_iso (entry h U a) (entry h U b)).symm

private lemma entry_res {U V : X.Etale} (f : V ⟶ U) (a : M.obj.obj (op U)) :
    res P Q f (entry h U a) = entry h V (M.obj.map f.op a) := by
  refine Entry.ext (x := res P Q f (entry h U a)) (y := entry h V _) rfl
    (sheafMapNaturality k f a) ?_
  rw [eqToHom_refl, Category.id_comp, ← cancel_epi (P.reindex f (entry h U a).fst).hom,
    ← Category.assoc, res_iso, Category.assoc]
  exact h.reindexing f a

/-- The graph of a monoidal cartesian comparison as a morphism of sheaves of monoids. -/
@[expose] public def graph : M ⟶ sheaf P Q where
  hom := {
    app := fun U => CommMonCat.ofHom (show M.obj.obj U →* At P Q U.unop from
      { toFun := entry h U.unop
        map_one' := by exact entry_one h U.unop
        map_mul' := by exact entry_mul h U.unop })
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      exact fun a => (entry_res h f.unop a).symm }

variable (k) (s : M ⟶ sheaf P Q) (hs : s ≫ fst P Q = 𝟙 M) (ht : s ≫ snd P Q = k)

private abbrev get (U : X.Etale) (a : M.obj.obj (op U)) : At P Q U := s.hom.app (op U) a

include hs in
private lemma get_fst (U : X.Etale) (a : M.obj.obj (op U)) : (get s U a).fst = a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) hs) (op U)) a

include ht in
private lemma get_snd (U : X.Etale) (a : M.obj.obj (op U)) :
    (get s U a).snd = k.hom.app (op U) a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) ht) (op U)) a

include hs ht in
/-- A lift of the graph of `k` through the two projections gives a comparison along `k`,
whose entries recover the lift at every local label. -/
public theorem exists_comparison : ∃ c : ComparisonAlong k P Q, ∀ U a,
    entry c U a = (s.hom.app (op U) a : At P Q U) := by
  let e (U : X.Etale) (a : M.obj.obj (op U)) :=
    (get s U a).atLabels (get_fst s hs U a) (get_snd k s ht U a)
  have he (U : X.Etale) (a : M.obj.obj (op U)) :
      (P.chart U).sectionMap a ≫ (e U a).hom = (Q.chart U).sectionMap (k.hom.app (op U) a) :=
    (get s U a).atLabels_section _ _
  let v (U : X.Etale) (a : M.obj.obj (op U)) : At P Q U := ⟨_, _, e U a, he U a⟩
  have hv (U : X.Etale) (a : M.obj.obj (op U)) : v U a = get s U a :=
    (get s U a).mk_atLabels _ _
  refine ⟨⟨e, he, ?_, ?_, ?_⟩, hv⟩
  · intro U
    have h : v U 1 = 1 := (hv U 1).trans (map_one (s.hom.app (op U)).hom)
    have w := Entry.square h
    rw [eqToHom_refl, Category.id_comp, Entry.one_iso] at w
    have w' := congrArg (· ≫ (Q.chart U).unit.hom) w
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at w'
    exact w'
  · intro U a b
    have h : v U a * v U b = v U (a*b) := by
      rw [hv, hv, hv]
      exact (map_mul (s.hom.app (op U)).hom a b).symm
    have w := Entry.square h
    rw [eqToHom_refl, Category.id_comp] at w
    have w' := congrArg (((P.chart U).multiplication (v U a).fst (v U b).fst).hom ≫ ·) w
    rw [← Category.assoc, Entry.mul_iso, Category.assoc] at w'
    exact w'
  · intro U V f a
    have h : res P Q f (v U a) = v V (M.obj.map f.op a) := by
      rw [hv, hv]
      exact sheafMapNaturality s f a
    have w := Entry.square h
    rw [eqToHom_refl, Category.id_comp] at w
    have w' := congrArg ((P.reindex f (v U a).fst).hom ≫ ·) w
    rw [← Category.assoc, res_iso, Category.assoc] at w'
    exact w'

end Graph

end MathlibExt.AlgebraicGeometry.DFComparison
