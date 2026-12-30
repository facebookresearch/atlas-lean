/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimodulePushforwardModels

/-!
# The bar restriction map of a DG functor

A DG functor `f : A ⟶ B` induces a morphism of right DG modules over the enveloping category of
`A`, from the bar resolution of the diagonal of `A` to the restriction, along the enveloping
functor of `f`, of the bar resolution of the diagonal of `B`. On the summand of each bar path it
applies `f` to every Hom factor.

Source: `MathlibExt.CategoryTheory.DGBimodulePushforwardModels`, structure
`BarRestrictionMapModel` (the specification). The construction is derived here.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.MonoidalTensorWordModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open CochainComplex.HomComplex

universe u

/-! ### Transport along equalities of tensor factors -/

section Cast

variable {V : Type*} [Category V] [MonoidalCategory V]

private theorem tensor_cast_right {X P Q : V} (F : V) (g : X ⟶ P) (h : P = Q) :
    (𝟙 F ⊗ₘ g) ≫ eqToHom (congrArg (F ⊗ ·) h) = 𝟙 F ⊗ₘ (g ≫ eqToHom h) := by
  subst h
  simp

private theorem tensor_cast_left {X P Q Y D : V} (g : X ⟶ P) (g' : Y ⟶ D) (h : P = Q) :
    (g ⊗ₘ g') ≫ eqToHom (congrArg (· ⊗ D) h) = (g ≫ eqToHom h) ⊗ₘ g' := by
  subst h
  simp

private theorem associator_cast {L U P Q : V} (d W : V) (r : L ⟶ U) (t : W ⊗ U ⟶ P) (h : P = Q) :
    (𝟙 (d ⊗ W) ⊗ₘ r) ≫ ((α_ d W U).hom ≫ (𝟙 d ⊗ₘ t)) ≫ eqToHom (congrArg (d ⊗ ·) h) =
      (α_ d W L).hom ≫ (𝟙 d ⊗ₘ ((𝟙 W ⊗ₘ r) ≫ t ≫ eqToHom h)) := by
  subst h
  simp

private theorem contractHead_naturality {a b c a' b' c' : V} {m : a ⊗ b ⟶ c} {m' : a' ⊗ b' ⟶ c'}
    {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} (h : m ≫ r = (p ⊗ₘ q) ≫ m') {xs ys : List V}
    (t : word xs ⟶ word ys) :
    contractHead m xs ≫ (r ⊗ₘ t) = (p ⊗ₘ (q ⊗ₘ t)) ≫ contractHead m' ys := by
  simp only [contractHead, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, h]
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, Category.comp_id]

end Cast

/-! ### Families of chain maps commuting with the module actions -/

section Equivariant

variable {k : Type u} [CommRing k] {C D : DGCat k}

/-- A family of chain maps between the values of two right DG modules which commutes with the
action of every homogeneous arrow. -/
private def Equivariant {M N : RightModule k C}
    (φ : ∀ X : Cᵒᵖ, M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X) : Prop :=
  ∀ ⦃X Y : Cᵒᵖ⦄ ⦃p r s : ℤ⦄ (h : r + p = s) (a : DGHom k p X Y),
    (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ (φ Y).f s =
      (φ X).f r ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h

private theorem Equivariant.natural {M N : RightModule k C}
    {φ : ∀ X : Cᵒᵖ, M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X}
    (hφ : Equivariant φ) {X Y : Cᵒᵖ} (p : ℤ) (a : DGHom k p X Y) :
    dgComp k (M.toEnrichedFunctor.dgMap p a) (Cochain.ofHom (φ Y) : DGHom k 0 _ _) (add_zero p) =
      dgComp k (Cochain.ofHom (φ X) : DGHom k 0 _ _) (N.toEnrichedFunctor.dgMap p a)
        (zero_add p) := by
  refine Cochain.ext _ _ fun r s h => ?_
  rw [dgComp_v k _ _ (add_zero p) r s s h (add_zero s),
    dgComp_v k _ _ (zero_add p) r r s (add_zero r) h, Cochain.ofHom_v, Cochain.ofHom_v,
    mul_zero, zero_mul]
  exact congrArg _ (hφ h a)

private theorem ofHom_mem_dgCycles {K L : Cochains k} (g : K ⟶ L) :
    (Cochain.ofHom g : DGHom k 0 K L) ∈ dgCycles k K L := by
  rw [mem_dgCycles, dgDifferential_linearHomComplex]
  exact δ_ofHom g

/-- The module morphism with the components of an equivariant family. -/
private noncomputable def moduleHom {M N : RightModule k C}
    (φ : ∀ X : Cᵒᵖ, M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X)
    (hφ : Equivariant φ) : M ⟶ N :=
  DGNatTrans.ofDGApp (fun X => (Cochain.ofHom (φ X) :
      DGHom k 0 (M.toEnrichedFunctor.obj X) (N.toEnrichedFunctor.obj X)))
    (fun X => ofHom_mem_dgCycles (φ X)) hφ.natural

private theorem moduleComponent_moduleHom {M N : RightModule k C}
    (φ : ∀ X : Cᵒᵖ, M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X)
    (hφ : Equivariant φ) (X : Cᵒᵖ) : moduleComponent (moduleHom φ hφ) X = φ X := by
  ext1 i
  exact (congrArg (fun z : Cochain _ _ 0 => z.v i i (add_zero i))
    (DGNatTrans.dgApp_ofDGApp _ _ hφ.natural X)).trans (Cochain.ofHom_v _ i)

private theorem moduleComponent_comp_eqToHom {M N N' : RightModule k C} (g : M ⟶ N) (h : N = N')
    (X : Cᵒᵖ) : moduleComponent (g ≫ eqToHom h) X = moduleComponent g X ≫
      eqToHom (congrArg (fun W : RightModule k C => W.toEnrichedFunctor.obj X) h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]

private theorem restrict_action (G : C ⟶ D) (N : RightModule k D) {X Y : Cᵒᵖ} {p : ℤ}
    (a : DGHom k p X Y) :
    (restrictModule G N).toEnrichedFunctor.dgMap p a =
      N.toEnrichedFunctor.dgMap p (X := op (G.obj X.unop)) (Y := op (G.obj Y.unop))
        (G.dgMap p a) :=
  (EnrichedFunctor.comp_dgMap _ _ a).trans
    (congrArg (N.toEnrichedFunctor.dgMap p) (EnrichedFunctor.op_dgMap G p a))

private theorem tensorElement_ext {K L : Cochains k} {r : ℤ} {N : ModuleCat.{u} k}
    {g g' : (K ⊗ L).X r ⟶ N}
    (h : ∀ (i j : ℤ) (hij : i + j = r) (c : K.X i) (w : L.X j),
      g (tensorElement K L hij c w) = g' (tensorElement K L hij c w)) : g = g' :=
  HomologicalComplex.mapBifunctor.hom_ext fun i j hij =>
    ModuleCat.MonoidalCategory.tensor_ext fun c w => h i j hij c w

private theorem tensorHom_tensorElement {K K' L L' : Cochains k} (m : K ⟶ K') (t : L ⟶ L')
    {i j r : ℤ} (h : i + j = r) (c : K.X i) (w : L.X j) :
    (m ⊗ₘ t).f r (tensorElement K L h c w) = tensorElement K' L' h (m.f i c) (t.f j w) :=
  HomologicalComplex.ι_tensorHom_apply m t i j r h c w

/-- Tensoring a chain map of coefficients with an equivariant family is equivariant for the
scalar tensor modules: both actions carry the sign of the same coefficient degree. -/
private theorem scalar_equivariant (G : C ⟶ D) {K K' : Cochains k} {R : RightModule k C}
    {R' : RightModule k D} (M : ScalarTensorModuleModel K R) (M' : ScalarTensorModuleModel K' R')
    (m : K ⟶ K')
    (t : ∀ X : Cᵒᵖ, R.toEnrichedFunctor.obj X ⟶ (restrictModule G R').toEnrichedFunctor.obj X)
    (ht : Equivariant t) :
    Equivariant (M := M.module) (N := restrictModule G M'.module) fun X =>
      (M.valueIso X).hom ≫ (m ⊗ₘ t X) ≫ (M'.valueIso (op (G.obj X.unop))).inv := by
  intro X Y p r s h a
  let e := (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) r).mapIso (M.valueIso X)
  let e' := (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) s).mapIso
    (M'.valueIso (op (G.obj Y.unop)))
  apply (cancel_epi e.inv).1
  apply (cancel_mono e'.hom).1
  refine tensorElement_ext fun i j hij c w => ?_
  have h₁ := M.action X Y p i j r s hij h a c w
  have h₂ := M'.action (op (G.obj X.unop)) (op (G.obj Y.unop)) p i j r s hij h (G.dgMap p a)
    (m.f i c) ((t X).f j w)
  have h₃ : (t Y).f (j + p) ((R.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v j (j + p) rfl w) =
      (R'.toEnrichedFunctor.dgMap p (X := op (G.obj X.unop)) (Y := op (G.obj Y.unop))
        (G.dgMap p a) : Cochain _ _ p).v j (j + p) rfl ((t X).f j w) := by
    rw [← restrict_action]
    exact congrArg (fun g => g w) (ht (rfl : j + p = j + p) a)
  change (e'.inv ≫ e'.hom) ((m ⊗ₘ t Y).f s ((M.valueIso Y).hom.f s
      ((M.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h
        ((M.valueIso X).inv.f r (tensorElement K _ hij c w))))) =
    (M'.valueIso (op (G.obj Y.unop))).hom.f s
      (((restrictModule G M'.module).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h
        ((M'.valueIso (op (G.obj X.unop))).inv.f r ((m ⊗ₘ t X).f r
          ((e.inv ≫ e.hom) (tensorElement K _ hij c w)))))
  rw [Iso.inv_hom_id, Iso.inv_hom_id, h₁, ModuleCat.id_apply, ModuleCat.id_apply, restrict_action,
    tensorHom_tensorElement]
  refine Eq.trans ?_ h₂.symm
  rw [← h₃]
  exact (map_zsmul_unit _ _ _).trans
    (congrArg ((p * i).negOnePow • ·) (tensorHom_tensorElement m (t Y) _ c _))

/-- The map on representable modules induced by a DG functor, for a prescribed name of the image
of the representing object. -/
private noncomputable def representableMap (G : C ⟶ D) {X : C} {X' : D} (hX : G.obj X = X')
    (Y : C) : dgHomComplex k Y X ⟶ dgHomComplex k (G.obj Y) X' :=
  G.map Y X ≫ eqToHom (by rw [hX])

private theorem yoneda_action (X : C) {Y Z : C} {p r s : ℤ} (h : r + p = s) (a : DGHom k p Z Y)
    (w : DGHom k r Y X) :
    (((dgYoneda k).obj X).toEnrichedFunctor.dgMap p (X := op Y) (Y := op Z) a :
      Cochain _ _ p).v r s h w = dgComp k a w (by omega) :=
  (congrArg (fun c : Cochain (dgHomComplex k Y X) (dgHomComplex k Z X) p => (c.v r s h).hom w)
    (dgRepresentable_dgMap k X a)).trans (dgPrecomp_v k X a r s h w)

private theorem representable_equivariant (G : C ⟶ D) {X : C} {X' : D} (hX : G.obj X = X') :
    Equivariant (M := (dgYoneda k).obj X) (N := restrictModule G ((dgYoneda k).obj X'))
      fun Y => representableMap G hX Y.unop := by
  subst hX
  intro Y Z p r s h a
  refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
  rw [restrict_action]
  simp only [representableMap, eqToHom_refl, Category.comp_id]
  change (G.map Z.unop X).f s ((((dgYoneda k).obj X).toEnrichedFunctor.dgMap p a :
      Cochain _ _ p).v r s h w) =
    (((dgYoneda k).obj (G.obj X)).toEnrichedFunctor.dgMap p (X := op (G.obj Y.unop))
      (Y := op (G.obj Z.unop)) (G.dgMap p a) : Cochain _ _ p).v r s h ((G.map Y.unop X).f r w)
  rw [yoneda_action, yoneda_action, ← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]
  exact G.dgMap_dgComp a w _

end Equivariant

/-! ### Paths and their images under a DG functor -/

section Path

variable {k : Type u} [CommRing k] {A B : DGCat k} (f : A ⟶ B)

private theorem contractFirst_map (a y b : A) (xs : List A) :
    contractFirst A a y xs b ≫ mapPathTensor f a xs b =
      mapPathTensor f a (y :: xs) b ≫
        contractFirst B (f.obj a) (f.obj y) (xs.map f.obj) (f.obj b) := by
  cases xs <;> exact contractHead_naturality (f.map_comp _ _ _) _

private theorem contractVertex_map (a b : A) (xs : List A) (i : Fin xs.length)
    (j : Fin (xs.map f.obj).length) (hj : j.val = i.val) :
    contractVertex A a xs i b ≫ mapPathTensor f a (xs.eraseIdx i) b ≫
        eqToHom (congrArg (fun ys => pathTensor B (f.obj a) ys (f.obj b))
          (by rw [hj, List.eraseIdx_map])) =
      mapPathTensor f a xs b ≫ contractVertex B (f.obj a) (xs.map f.obj) j (f.obj b) := by
  induction xs generalizing a with
  | nil => exact i.elim0
  | cons z zs ih =>
    cases i using Fin.cases with
    | zero =>
      obtain rfl : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj
      rw [eqToHom_refl, Category.comp_id]
      exact contractFirst_map f a z b zs
    | succ i =>
      obtain ⟨j, rfl⟩ : ∃ l : Fin (zs.map f.obj).length, j = l.succ :=
        ⟨⟨i.val, by simp⟩, Fin.ext hj⟩
      have hz : pathTensor B (f.obj z) ((zs.eraseIdx i).map f.obj) (f.obj b) =
          pathTensor B (f.obj z) ((zs.map f.obj).eraseIdx j) (f.obj b) := by
        rw [Nat.succ_injective hj, List.eraseIdx_map]
      change (𝟙 _ ⊗ₘ contractVertex A z zs i b) ≫
          (f.map a z ⊗ₘ mapPathTensor f z (zs.eraseIdx i) b) ≫ eqToHom _ =
        (f.map a z ⊗ₘ mapPathTensor f z zs b) ≫
          (𝟙 _ ⊗ₘ contractVertex B (f.obj z) (zs.map f.obj) j (f.obj b))
      rw [← whiskerLeft_eqToHom _ hz, ← id_tensorHom]
      simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      exact congrArg (f.map a z ⊗ₘ ·) (ih z i j (Nat.succ_injective hj))

/-- The functor's Hom maps on the intermediate factors of a path. -/
private noncomputable def middleMap (a : A) : (xs : List A) →
    (word (middleFactors A a xs) ⟶ word (middleFactors B (f.obj a) (xs.map f.obj)))
  | [] => 𝟙 _
  | z :: zs => f.map a z ⊗ₘ middleMap z zs

private theorem endObject_map (a : A) (xs : List A) :
    f.obj (endObject A a xs) = endObject B (f.obj a) (xs.map f.obj) := by
  induction xs generalizing a with
  | nil => rfl
  | cons z zs ih => exact ih z

/-- Append the last factor of a path to its intermediate word. -/
private noncomputable def closeWord (C : DGCat k) (b : C) : (a : C) → (xs : List C) →
    (word (middleFactors C a xs) ⊗ dgHomComplex k (endObject C a xs) b ⟶ pathTensor C a xs b)
  | _, [] => (λ_ _).hom ≫ (ρ_ _).inv
  | _, z :: zs => (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ closeWord C b z zs)

private theorem closeWord_eq (C : DGCat k) (a b : C) (xs : List C) :
    (𝟙 _ ⊗ₘ (ρ_ _).inv) ≫
        (appendIso (middleFactors C a xs) [dgHomComplex k (endObject C a xs) b]).inv ≫
        eqToHom (congrArg word (pathFactors_eq_middle C a b xs).symm) =
      closeWord C b a xs := by
  induction xs generalizing a with
  | nil =>
    change (𝟙 _ ⊗ₘ (ρ_ _).inv) ≫ (λ_ _).hom ≫ 𝟙 _ = (λ_ _).hom ≫ (ρ_ _).inv
    rw [Category.comp_id, id_tensorHom, leftUnitor_naturality]
  | cons z zs ih =>
    exact (associator_cast _ _ _ _ (congrArg word (pathFactors_eq_middle C z b zs).symm)).trans
      (congrArg (fun g => (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ g)) (ih z))

private theorem closeWord_map (a b : A) (xs : List A) :
    closeWord A b a xs ≫ mapPathTensor f a xs b =
      (middleMap f a xs ⊗ₘ (f.map (endObject A a xs) b ≫
          eqToHom (by rw [endObject_map]))) ≫
        closeWord B (f.obj b) (f.obj a) (xs.map f.obj) := by
  induction xs generalizing a with
  | nil =>
    change ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (f.map a b ⊗ₘ 𝟙 _) =
      (𝟙 _ ⊗ₘ (f.map a b ≫ 𝟙 _)) ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [Category.comp_id, id_tensorHom, tensorHom_id, leftUnitor_naturality_assoc, Category.assoc,
      rightUnitor_inv_naturality]
  | cons z zs ih =>
    change ((α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ closeWord A b z zs)) ≫ (f.map a z ⊗ₘ mapPathTensor f z zs b) =
      ((f.map a z ⊗ₘ middleMap f z zs) ⊗ₘ _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ closeWord B _ _ _)
    rw [Category.assoc, tensorHom_comp_tensorHom, ih z, associator_naturality_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rfl

private theorem freePathTensorIso_cons (C : DGCat k) {n : ℕ} (z : C) (zs : List C)
    (hv : (z :: zs).length = n + 1) (x : C) (y : Cᵒᵖ) :
    (freePathTensorIso (⟨z :: zs, hv⟩ : PathVertices C n) x y).hom =
      (α_ (word (middleFactors C z zs)) (dgHomComplex k (endObject C z zs) x)
          (dgHomComplex k y.unop z)).inv ≫
        (β_ (word (middleFactors C z zs) ⊗ dgHomComplex k (endObject C z zs) x)
          (dgHomComplex k y.unop z)).hom ≫
        (𝟙 _ ⊗ₘ closeWord C x z zs) := by
  rw [← closeWord_eq]
  simp only [freePathTensorIso, Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom]
  refine (Category.id_comp _).trans (congrArg (fun g =>
    (α_ (word (middleFactors C z zs)) (dgHomComplex k (endObject C z zs) x)
        (dgHomComplex k y.unop z)).inv ≫
      (β_ (word (middleFactors C z zs) ⊗ dgHomComplex k (endObject C z zs) x)
        (dgHomComplex k y.unop z)).hom ≫ g) ?_)
  exact (tensor_cast_right _ _ (congrArg word (pathFactors_eq_middle C z x zs).symm)).trans
    (congrArg (𝟙 _ ⊗ₘ ·) (Category.assoc _ _ _))

private theorem differential_include (C : DGCat k) (x : C) (y : Cᵒᵖ) (r : ℤ) (n : ℕ)
    (z : (diagonalBarTerm C n x y).X (r + (n : ℤ))) :
    diagonalDifferential C x y r (includeDiagonal C x y r n z) =
      (-1 : ℤ) ^ n • diagonalInternalBlock C x y r n z + diagonalFaceBlock C x y r n z :=
  DirectSum.toModule_lof _ _ _

/-- For cochain complexes over a commutative ring, a cochain map commutes with
transport of an element along an equality of integer degrees. -/
public theorem MathlibExt.Algebra.Homology.DGCyclicMixedModels.degreeCast_map
    {K L : Cochains k} (φ : K ⟶ L) {i j : ℤ} (h : i = j) (z : K.X i) :
    φ.f j (degreeCast K h z) = degreeCast L h (φ.f i z) := by
  subst h
  rfl

/-- Morphisms out of the bar total agree if they agree on every free path module. -/
private theorem diagonalValues_ext {C : DGCat k} (F : FreeDiagonalSystem C) {x : C} {y : Cᵒᵖ}
    {r : ℤ} {N : ModuleCat.{u} k} {g g' : ModuleCat.of k (DiagonalValues C x y r) ⟶ N}
    (h : ∀ (n : ℕ) (v : PathVertices C n), ModuleCat.ofHom (includeFreeDiagonal F n v x y r) ≫ g =
      ModuleCat.ofHom (includeFreeDiagonal F n v x y r) ≫ g') : g = g' := by
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun n => ?_)
  suffices hn : ModuleCat.ofHom (includeDiagonal C x y r n) ≫ g =
      ModuleCat.ofHom (includeDiagonal C x y r n) ≫ g' from congrArg ModuleCat.Hom.hom hn
  refine Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit
    (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (r + (n : ℤ))) _) _ _ fun v => ?_
  exact (cancel_epi ((freeToPathIso F n v x y).hom.f (r + (n : ℤ)))).1 (h n v)

end Path

variable {k : Type u} [Field k] {A B : DGCat k} (f : A ⟶ B)

/-! ### The map of total bar complexes -/

/-- The functor-induced map of one two-sided bar term. -/
private noncomputable def barTermMap (n : ℕ) (x : A) (y : Aᵒᵖ) :
    diagonalBarTerm A n x y ⟶ diagonalBarTerm B n (f.obj x) (op (f.obj y.unop)) :=
  Sigma.desc fun v => mapPathTensor f y.unop v.val x ≫
    Sigma.ι (fun w : PathVertices B n => pathTensor B (f.obj y.unop) w.val (f.obj x))
      (mappedPath f v)

private theorem barTermMap_ι {n : ℕ} (v : PathVertices A n) (x : A) (y : Aᵒᵖ) (i : ℤ)
    (z : (pathTensor A y.unop v.val x).X i) :
    (barTermMap f n x y).f i
        ((Sigma.ι (fun w : PathVertices A n => pathTensor A y.unop w.val x) v).f i z) =
      (Sigma.ι (fun w : PathVertices B n => pathTensor B (f.obj y.unop) w.val (f.obj x))
        (mappedPath f v)).f i ((mapPathTensor f y.unop v.val x).f i z) := by
  have h : Sigma.ι (fun w : PathVertices A n => pathTensor A y.unop w.val x) v ≫
      barTermMap f n x y = mapPathTensor f y.unop v.val x ≫
        Sigma.ι (fun w : PathVertices B n => pathTensor B (f.obj y.unop) w.val (f.obj x))
          (mappedPath f v) := Sigma.ι_comp_desc _ _
  exact congrArg (fun g => g.f i z) h

private theorem face_barTermMap (n : ℕ) (x : A) (y : Aᵒᵖ) (i : Fin (n + 2)) :
    diagonalBarFace A n x y i ≫ barTermMap f n x y =
      barTermMap f (n + 1) x y ≫ diagonalBarFace B n (f.obj x) (op (f.obj y.unop)) i := by
  refine Sigma.hom_ext _ _ fun v => ?_
  have hv : mappedPath f (deletedVertices A n v i) = deletedVertices B n (mappedPath f v) i :=
    Subtype.ext (List.eraseIdx_map f.obj v.val i).symm
  have h := congrArg (· ≫ Sigma.ι (fun w : PathVertices B n =>
      pathTensor B (f.obj y.unop) w.val (f.obj x)) (deletedVertices B n (mappedPath f v) i))
    (contractVertex_map f y.unop x v.val (Fin.cast v.property.symm i)
      (Fin.cast (mappedPath f v).property.symm i) rfl)
  simp only [Category.assoc] at h
  simp only [diagonalBarFace, barTermMap, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
    Category.assoc]
  rw [← Sigma.eqToHom_comp_ι _ hv.symm]
  exact h

/-- The functor-induced map of the two-sided bar total in one degree. -/
private noncomputable def totalMap (x : A) (y : Aᵒᵖ) (r : ℤ) :
    DiagonalValues A x y r →ₗ[k] DiagonalValues B (f.obj x) (op (f.obj y.unop)) r :=
  DirectSum.lmap fun n => ((barTermMap f n x y).f (r + (n : ℤ))).hom

private theorem totalMap_include (x : A) (y : Aᵒᵖ) (r : ℤ) (n : ℕ)
    (z : (diagonalBarTerm A n x y).X (r + (n : ℤ))) :
    totalMap f x y r (includeDiagonal A x y r n z) =
      includeDiagonal B (f.obj x) (op (f.obj y.unop)) r n
        ((barTermMap f n x y).f (r + (n : ℤ)) z) :=
  DirectSum.lmap_lof _ _ _

private theorem totalMap_differential (x : A) (y : Aᵒᵖ) (r : ℤ) :
    (totalMap f x y (r + 1)).comp (diagonalDifferential A x y r) =
      (diagonalDifferential B (f.obj x) (op (f.obj y.unop)) r).comp (totalMap f x y r) := by
  refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun z => ?_
  change totalMap f x y (r + 1) (diagonalDifferential A x y r (includeDiagonal A x y r n z)) =
    diagonalDifferential B (f.obj x) (op (f.obj y.unop)) r
      (totalMap f x y r (includeDiagonal A x y r n z))
  rw [totalMap_include, differential_include, differential_include, map_add, map_zsmul]
  congr 1
  · congr 1
    change totalMap f x y (r + 1) (includeDiagonal A x y (r + 1) n
        (degreeCast _ _ ((diagonalBarTerm A n x y).d _ _ z))) =
      includeDiagonal B _ _ (r + 1) n (degreeCast _ _ ((diagonalBarTerm B n _ _).d _ _
        ((barTermMap f n x y).f _ z)))
    rw [totalMap_include, degreeCast_map, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm]
  · cases n with
    | zero => exact map_zero _
    | succ n =>
      change totalMap f x y (r + 1) (includeDiagonal A x y (r + 1) n (degreeCast _ _
        ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ((diagonalBarFace A n x y i).f (r + ((n + 1 : ℕ) : ℤ))).hom) z))) =
        includeDiagonal B _ _ (r + 1) n (degreeCast _ _
          ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ((diagonalBarFace B n (f.obj x) (op (f.obj y.unop)) i).f (r + ((n + 1 : ℕ) : ℤ))).hom)
            ((barTermMap f (n + 1) x y).f _ z)))
      rw [totalMap_include, degreeCast_map]
      congr 2
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact congrArg (fun g => g.f (r + ((n + 1 : ℕ) : ℤ)) z) (face_barTermMap f n x y i)

/-! ### The enveloping functor -/

/-- The image of a pair of objects under the enveloping functor. -/
private abbrev envObj (X : enveloping A A) : enveloping B B := (op (f.obj X.1.unop), f.obj X.2)

/-- The enveloping Hom map: the functor's Hom map in each tensor factor. -/
private noncomputable abbrev envMap (X Y : enveloping A A) :
    dgHomComplex k X Y ⟶ dgHomComplex k (envObj f X) (envObj f Y) :=
  f.map Y.1.unop X.1.unop ⊗ₘ f.map X.2 Y.2

private theorem envMap_laws (T : EnvelopingMap f) :
    (∀ X, eId (Cochains k) X ≫ envMap f X X = eId (Cochains k) (envObj f X)) ∧
    (∀ X Y Z, eComp (Cochains k) X Y Z ≫ envMap f X Z =
      (envMap f X Y ⊗ₘ envMap f Y Z) ≫
        eComp (Cochains k) (envObj f X) (envObj f Y) (envObj f Z)) := by
  obtain ⟨⟨o, m, hi, hc⟩, ho, hm⟩ := T
  obtain rfl : o = envObj f := funext ho
  obtain rfl : m = envMap f := by
    funext X Y
    simpa using hm X Y
  exact ⟨hi, hc⟩

/-- The given enveloping functor, with its prescribed objects and Hom maps by definition. -/
private noncomputable def envFunctor (T : EnvelopingMap f) : enveloping A A ⟶ enveloping B B where
  obj := envObj f
  map := envMap f
  map_id := (envMap_laws f T).1
  map_comp := (envMap_laws f T).2

private theorem envFunctor_eq (T : EnvelopingMap f) : T.functor = envFunctor f T :=
  EnrichedFunctor.ext _ T.object_eq T.map_eq

/-! ### Free path modules -/

private theorem envFunctor_obj_end (T : EnvelopingMap f) (z : A) (zs : List A) :
    (envFunctor f T).obj (op (endObject A z zs), z) =
      (op (endObject B (f.obj z) (zs.map f.obj)), f.obj z) :=
  congrArg (fun e => (op e, f.obj z)) (endObject_map f z zs)

private theorem freePathTensorIso_map (T : EnvelopingMap f) {n : ℕ} (z : A) (zs : List A)
    (hv : (z :: zs).length = n + 1) (x : A) (y : Aᵒᵖ) :
    (freePathTensorIso (⟨z :: zs, hv⟩ : PathVertices A n) x y).hom ≫
        mapPathTensor f y.unop (z :: zs) x =
      (middleMap f z zs ⊗ₘ
          representableMap (envFunctor f T) (envFunctor_obj_end f T z zs) (op x, y.unop)) ≫
        (freePathTensorIso (mappedPath f (⟨z :: zs, hv⟩ : PathVertices A n)) (f.obj x)
          (op (f.obj y.unop))).hom := by
  have he := congrArg (fun e => dgHomComplex k e (f.obj x)) (endObject_map f z zs)
  have hr : representableMap (envFunctor f T) (envFunctor_obj_end f T z zs) (op x, y.unop) =
      (f.map (endObject A z zs) x ≫ eqToHom he) ⊗ₘ f.map y.unop z :=
    tensor_cast_left (f.map (endObject A z zs) x) (f.map y.unop z) he
  rw [hr, freePathTensorIso_cons]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (freePathTensorIso_cons B (f.obj z) (zs.map f.obj)
    (mappedPath f (⟨z :: zs, hv⟩ : PathVertices A n)).property (f.obj x)
    (op (f.obj y.unop))).symm)
  change (_ ≫ _ ≫ (𝟙 _ ⊗ₘ closeWord A x z zs)) ≫ (f.map y.unop z ⊗ₘ mapPathTensor f z zs x) = _
  rw [associator_inv_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, Category.comp_id, ← closeWord_map]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

/-- The path map, read between the values of the two free path modules. -/
private noncomputable def freeMap (T : EnvelopingMap f) (FA : FreeDiagonalSystem A)
    (FB : FreeDiagonalSystem B) {n : ℕ} (v : PathVertices A n) (X : (enveloping A A)ᵒᵖ) :
    (FA.free n v).module.toEnrichedFunctor.obj X ⟶
      (restrictModule (envFunctor f T) (FB.free n (mappedPath f v)).module).toEnrichedFunctor.obj
        X :=
  (freeToPathIso FA n v X.unop.1.unop (op X.unop.2)).hom ≫
    mapPathTensor f X.unop.2 v.val X.unop.1.unop ≫
      (freeToPathIso FB n (mappedPath f v) (f.obj X.unop.1.unop) (op (f.obj X.unop.2))).inv

private theorem freeMap_equivariant (T : EnvelopingMap f) (FA : FreeDiagonalSystem A)
    (FB : FreeDiagonalSystem B) {n : ℕ} (v : PathVertices A n) :
    Equivariant (freeMap f T FA FB v) := by
  obtain ⟨_ | ⟨z, zs⟩, hv⟩ := v
  · simp at hv
  suffices e : freeMap f T FA FB ⟨z :: zs, hv⟩ = _ from
    e ▸ scalar_equivariant (envFunctor f T) (FA.free n ⟨z :: zs, hv⟩)
      (FB.free n (mappedPath f ⟨z :: zs, hv⟩)) (middleMap f z zs) _
      (representable_equivariant (envFunctor f T) (envFunctor_obj_end f T z zs))
  funext X
  have h := congrArg (((FA.free n ⟨z :: zs, hv⟩).valueIso X).hom ≫ · ≫
    (freePathTensorIso (mappedPath f ⟨z :: zs, hv⟩) (f.obj X.unop.1.unop)
      (op (f.obj X.unop.2))).inv ≫ ((FB.free n (mappedPath f ⟨z :: zs, hv⟩)).valueIso
        (op ((envFunctor f T).obj X.unop))).inv)
    (freePathTensorIso_map f T z zs hv X.unop.1.unop (op X.unop.2))
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
  simp only [freeMap, freeToPathIso, Iso.trans_hom, Iso.trans_inv, Category.assoc]
  exact h

/-! ### The map of bar modules -/

private theorem totalMap_includeFree (T : EnvelopingMap f) (FA : FreeDiagonalSystem A)
    (FB : FreeDiagonalSystem B) {n : ℕ} (v : PathVertices A n) (x : A) (y : Aᵒᵖ) (r : ℤ)
    (z : ((FA.free n v).module.toEnrichedFunctor.obj (moduleIndex A A x y)).X (r + (n : ℤ))) :
    totalMap f x y r (includeFreeDiagonal FA n v x y r z) =
      includeFreeDiagonal FB n (mappedPath f v) (f.obj x) (op (f.obj y.unop)) r
        ((freeMap f T FA FB v (moduleIndex A A x y)).f (r + (n : ℤ)) z) := by
  refine (totalMap_include f x y r n _).trans (congrArg (includeDiagonal B _ _ r n)
    ((barTermMap_ι f v x y _ _).trans (congrArg _ ?_)))
  exact (Iso.inv_hom_id_apply ((HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) _).mapIso
    (freeToPathIso FB n (mappedPath f v) (f.obj x) (op (f.obj y.unop)))) _).symm

variable {DA : EnvelopingModuleModel (diagonal A)} {DB : EnvelopingModuleModel (diagonal B)}
  {FA : FreeDiagonalSystem A} {FB : FreeDiagonalSystem B}
  (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB)

/-- The chain map between the values of the two bar modules at a pair of objects. -/
private noncomputable def barValueMap (x : A) (y : Aᵒᵖ) :
    PA.module.toEnrichedFunctor.obj (moduleIndex A A x y) ⟶
      PB.module.toEnrichedFunctor.obj (moduleIndex B B (f.obj x) (op (f.obj y.unop))) where
  f r := (PA.termIso x y r).hom ≫ ModuleCat.ofHom (totalMap f x y r) ≫
    (PB.termIso (f.obj x) (op (f.obj y.unop)) r).inv
  comm' r s h := by
    obtain rfl : r + 1 = s := h
    have hA := PA.differential_eq x y r
    have hB := PB.differential_eq (f.obj x) (op (f.obj y.unop)) r
    have hf : ModuleCat.ofHom (diagonalDifferential A x y r) ≫
        ModuleCat.ofHom (totalMap f x y (r + 1)) = ModuleCat.ofHom (totalMap f x y r) ≫
          ModuleCat.ofHom (diagonalDifferential B (f.obj x) (op (f.obj y.unop)) r) :=
      ModuleCat.hom_ext (totalMap_differential f x y r)
    rw [← cancel_mono (PB.termIso (f.obj x) (op (f.obj y.unop)) (r + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hB, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hA, hf]

/-- The same chain maps, as a family over the enveloping category of the source. -/
private noncomputable def barFamily (T : EnvelopingMap f) (X : (enveloping A A)ᵒᵖ) :
    PA.module.toEnrichedFunctor.obj X ⟶
      (restrictModule (envFunctor f T) PB.module).toEnrichedFunctor.obj X :=
  barValueMap f PA PB X.unop.1.unop (op X.unop.2)

private theorem barFamily_action (T : EnvelopingMap f) (x x' : A) (y y' : Aᵒᵖ) (p r : ℤ)
    (a : DGHom k p (moduleIndex A A x y) (moduleIndex A A x' y')) :
    (PA.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r (r + p) rfl ≫
        (barFamily f PA PB T (moduleIndex A A x' y')).f (r + p) =
      (barFamily f PA PB T (moduleIndex A A x y)).f r ≫
        ((restrictModule (envFunctor f T) PB.module).toEnrichedFunctor.dgMap p a :
          Cochain _ _ p).v r (r + p) rfl := by
  apply (cancel_epi (PA.termIso x y r).inv).1
  apply (cancel_mono (PB.termIso (f.obj x') (op (f.obj y'.unop)) (r + p)).hom).1
  refine diagonalValues_ext FA fun n v => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  have h₁ := PA.action_eq x x' y y' p r n v a z
  have h₂ := PB.action_eq (f.obj x) (f.obj x') (op (f.obj y.unop)) (op (f.obj y'.unop)) p r n
    (mappedPath f v)
    ((envFunctor f T).dgMap p (X := (op x', y'.unop)) (Y := (op x, y.unop)) a :)
    ((freeMap f T FA FB v (moduleIndex A A x y)).f (r + (n : ℤ)) z)
  have h₃ := congrArg (fun g => g z) (freeMap_equivariant f T FA FB v
    (by omega : r + (n : ℤ) + p = r + p + (n : ℤ)) a)
  rw [restrict_action] at h₃
  change ((PB.termIso (f.obj x') (op (f.obj y'.unop)) (r + p)).inv ≫
      (PB.termIso (f.obj x') (op (f.obj y'.unop)) (r + p)).hom) (totalMap f x' y' (r + p)
        ((PA.termIso x' y' (r + p)).hom ((PA.module.toEnrichedFunctor.dgMap p a :
          Cochain _ _ p).v r (r + p) rfl ((PA.termIso x y r).inv
            (includeFreeDiagonal FA n v x y r z))))) =
    (PB.termIso (f.obj x') (op (f.obj y'.unop)) (r + p)).hom
      (((restrictModule (envFunctor f T) PB.module).toEnrichedFunctor.dgMap p a :
        Cochain _ _ p).v r (r + p) rfl ((PB.termIso (f.obj x) (op (f.obj y.unop)) r).inv
          (totalMap f x y r (((PA.termIso x y r).inv ≫ (PA.termIso x y r).hom)
            (includeFreeDiagonal FA n v x y r z)))))
  rw [h₁, Iso.inv_hom_id, Iso.inv_hom_id, ModuleCat.id_apply, ModuleCat.id_apply, restrict_action,
    totalMap_includeFree f T FA FB v x y r z]
  refine Eq.trans ((map_zsmul_unit _ _ _).trans
    (congrArg (((n : ℤ) * p).negOnePow • ·) ?_)) h₂.symm
  exact (totalMap_includeFree f T FA FB v x' y' (r + p) _).trans (congrArg _ h₃)

private theorem barFamily_equivariant (T : EnvelopingMap f) :
    Equivariant (barFamily f PA PB T) := by
  intro X Y p r s h a
  subst h
  exact barFamily_action f PA PB T X.unop.1.unop Y.unop.1.unop (op X.unop.2) (op Y.unop.2) p r a

private theorem restrictModule_envFunctor (T : EnvelopingMap f) (R : RestrictionModel T.functor)
    (N : RightModule k (enveloping B B)) :
    restrictModule (envFunctor f T) N = R.functor.obj N := by
  rw [R.object_eq, envFunctor_eq f T]

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- The actual DG functor maps every bar path before the induction counit is formed. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_bar_restriction_map (k : Type u) [Field k] (A B : DGCat k) (f : A ⟶ B)
    (T : EnvelopingMap f) (R : RestrictionModel T.functor)
    (DA : EnvelopingModuleModel (diagonal A)) (DB : EnvelopingModuleModel (diagonal B))
    (FA : FreeDiagonalSystem A) (FB : FreeDiagonalSystem B)
    (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB) :
    BarRestrictionMapModel f T R PA PB where
  map := moduleHom _ (barFamily_equivariant f PA PB T) ≫
    eqToHom (restrictModule_envFunctor f T R PB.module)
  normalized x y r n v z := by
    have h : moduleComponent (moduleHom _ (barFamily_equivariant f PA PB T) ≫
        eqToHom (restrictModule_envFunctor f T R PB.module)) (moduleIndex A A x y) ≫
          (restrictionValueIso T R PB.module x y).hom = barValueMap f PA PB x y := by
      rw [moduleComponent_comp_eqToHom, moduleComponent_moduleHom, restrictionValueIso,
        eqToIso.hom, Category.assoc, eqToHom_trans]
      exact Category.comp_id _
    refine (congrArg (fun g => (PB.termIso (f.obj x) (op (f.obj y.unop)) r).hom (g.f r
      ((PA.termIso x y r).inv (includeDiagonal A x y r n
        ((Sigma.ι (fun w : PathVertices A n => pathTensor A y.unop w.val x) v).f _ z))))) h).trans
      ?_
    change ((PB.termIso _ _ r).inv ≫ (PB.termIso _ _ r).hom) (totalMap f x y r
      (((PA.termIso x y r).inv ≫ (PA.termIso x y r).hom) (includeDiagonal A x y r n
        ((Sigma.ι (fun w : PathVertices A n => pathTensor A y.unop w.val x) v).f _ z)))) = _
    rw [Iso.inv_hom_id, Iso.inv_hom_id, ModuleCat.id_apply, ModuleCat.id_apply, totalMap_include,
      barTermMap_ι]

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
