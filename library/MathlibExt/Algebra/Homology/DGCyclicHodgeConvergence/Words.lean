/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Actions
public import MathlibExt.CategoryTheory.DGBarDiagonalModels
public import MathlibExt.Algebra.Homology.TensorCochainCoherence

/-!
# Homogeneous tensors in the coefficient bar complex

The tensor generators are the inclusions into the native cochain tensor product.
We compute the differential, reassociation and braiding on these generators and
extend a homogeneous cochain on the first factor across a fixed second factor.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] {K L M N : Cochains k} {p q r i j n m : ℤ}

/-- A degreewise linear map out of the cochain tensor product is determined by
its values on homogeneous tensors, by `mapBifunctor.hom_ext` and tensor extensionality. -/
lemma tensor_ext {P : ModuleCat.{u} k} {f g : (K ⊗ L).X n ⟶ P}
    (h : ∀ (p q : ℤ) (e : p + q = n) (x : K.X p) (y : L.X q),
      f.hom (tensorElement K L e x y) = g.hom (tensorElement K L e x y)) : f = g :=
  mapBifunctor.hom_ext fun p q e ↦ ModuleCat.MonoidalCategory.tensor_ext (h p q e)

/-- Extend a family of bilinear maps on all degree splittings using `mapBifunctorDesc`. -/
def tensorLift (K L : Cochains k) {P : ModuleCat.{u} k}
    (f : ∀ i j : ℤ, i + j = n → K.X i →ₗ[k] L.X j →ₗ[k] P) : (K ⊗ L).X n ⟶ P :=
  mapBifunctorDesc fun i j h ↦ ModuleCat.ofHom (TensorProduct.lift (f i j h))

/-- By `ι_mapBifunctorDesc`, the extension agrees with each prescribed bilinear map
on its summand. -/
lemma tensorLift_apply {P : ModuleCat.{u} k}
    (f : ∀ i j : ℤ, i + j = n → K.X i →ₗ[k] L.X j →ₗ[k] P)
    (e : p + q = n) (x : K.X p) (y : L.X q) :
    (tensorLift K L f).hom (tensorElement K L e x y) = f p q e x y := by
  have h : ιTensorObj K L p q n e ≫ tensorLift K L f =
      ModuleCat.ofHom (TensorProduct.lift (f p q e)) := ι_mapBifunctorDesc _ _ _ _
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (x ⊗ₜ[k] y)

/-- On a homogeneous tensor the differential differentiates the second entry
with the sign of the first degree, by `ι_tensorObj_d'`. -/
lemma tensor_d (e : p + q = n) (e' : n + 1 = m) (x : K.X p) (y : L.X q) :
    ((K ⊗ L).d n m).hom (tensorElement K L e x y) =
      tensorElement K L (by omega : p + 1 + q = m) ((K.d p (p + 1)).hom x) y +
      p.negOnePow • tensorElement K L (by omega : p + (q + 1) = m) x ((L.d q (q + 1)).hom y) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_tensorObj_d' K L e rfl rfl e')) (x ⊗ₜ[k] y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply] at h
  erw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  exact h

/-- Tensoring two chain maps applies them to the respective entries, by `ι_tensorHom_apply`. -/
lemma tensor_map (f : K ⟶ M) (g : L ⟶ N) (e : p + q = n) (x : K.X p) (y : L.X q) :
    ((f ⊗ₘ g).f n).hom (tensorElement K L e x y) =
      tensorElement M N e ((f.f p).hom x) ((g.f q).hom y) :=
  ι_tensorHom_apply f g p q n e x y

/-- Reassociate three homogeneous entries to the left, by `ι_ι_associator_inv`. -/
lemma tensor_assoc_inv (h : p + q = i) (e : q + r = j) (d : p + j = n)
    (x : K.X p) (y : L.X q) (z : M.X r) :
    ((α_ K L M).inv.f n).hom (tensorElement K (L ⊗ M) d x (tensorElement L M e y z)) =
      tensorElement (K ⊗ L) M (by omega : i + r = n) (tensorElement K L h x y) z := by
  have t := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_ι_associator_inv K L M p q r i j n h e (by omega) d)) (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at t
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at t
  exact t

/-- The native braiding interchanges homogeneous entries with the Koszul sign, by
`ι_koszulBraidingHom`. -/
lemma tensor_braid (e : p + q = n) (x : K.X p) (y : L.X q) :
    ((β_ K L).hom.f n).hom (tensorElement K L e x y) =
      (p * q).negOnePow • tensorElement L K (by omega : q + p = n) y x := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_koszulBraidingHom (ModuleCat k) K L p q n e)) (x ⊗ₜ[k] y)
  rw [koszulBraidingSummand_def] at h
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply] at h
  erw [ModuleCat.MonoidalCategory.braiding_hom_apply] at h
  rw [braiding_eq_koszulBraiding, koszulBraiding_hom]
  exact h

/-- The linear map in each variable giving the homogeneous tensor inclusion. -/
def pair (K L : Cochains k) (e : p + q = n) : K.X p →ₗ[k] L.X q →ₗ[k] (K ⊗ L).X n :=
  (TensorProduct.mk k _ _).compr₂ (ιTensorObj K L p q n e).hom

/-- A sign on the first homogeneous entry factors out. -/
lemma tensor_sign (e : p + q = n) (x : K.X p) (y : L.X q) (a : ℤˣ) :
    tensorElement K L e (a • x) y = a • tensorElement K L e x y := by
  exact map_zsmul_unit ((pair K L e).flip y) a x

/-- A sign on the second homogeneous entry factors out. -/
lemma tensor_sign' (e : p + q = n) (x : K.X p) (y : L.X q) (a : ℤˣ) :
    tensorElement K L e x (a • y) = a • tensorElement K L e x y := by
  exact map_zsmul_unit (pair K L e x) a y

/-- `Cochain.tensorRightId` with the tensor product in the monoidal category of cochains. -/
abbrev first (M : Cochains k) (f : Cochain K L r) : Cochain (K ⊗ M) (L ⊗ M) r :=
  Cochain.tensorRightId f M

/-- The extension `Cochain.tensorRightId` on a homogeneous tensor with any
compatible degrees, from `Cochain.tensor_v`. -/
lemma first_apply (f : Cochain K L r) (e : p + q = n) (h : n + r = m) (hj : p + r = j)
    (x : K.X p) (y : M.X q) :
    ((first M f).v n m h).hom (tensorElement K M e x y) =
      tensorElement L M (by omega : j + q = m) ((f.v p j hj).hom x) y := by
  subst j
  have he : ιTensorObj K M p q n e ≫ (Cochain.tensorRightId f M).v n m h =
      (f.v p (p + r) rfl ⊗ₘ 𝟙 (M.X q)) ≫ ιTensorObj L M (p + r) q m (by omega) := by
    rw [Cochain.tensorRightId_v, Cochain.tensor_v, ι_mapBifunctorDesc]
    simp only [zero_mul, Int.negOnePow_zero, one_smul]
    have aux (o : ℤ) (ho : q + 0 = o) :
        (f.v p (p + r) rfl ⊗ₘ (Cochain.ofHom (𝟙 M)).v q o ho) ≫
          ιTensorObj L M (p + r) o m (by omega) =
        (f.v p (p + r) rfl ⊗ₘ 𝟙 (M.X q)) ≫ ιTensorObj L M (p + r) q m (by omega) := by
      obtain rfl : o = q := by omega
      rw [Cochain.ofHom_v, HomologicalComplex.id_f]
    exact aux _ rfl
  rw [tensorHom_id] at he
  have ht := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) (x ⊗ₜ[k] y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at ht
  erw [ModuleCat.MonoidalCategory.whiskerRight_apply] at ht
  exact ht

/-- Tensoring in the first factor is linear on degree-`r` cochains. -/
def firstMap (K L M : Cochains k) (r : ℤ) :
    Cochain K L r →ₗ[k] Cochain (K ⊗ M) (L ⊗ M) r where
  toFun := first M
  map_add' f g := Cochain.tensorRightId_add (T := M) f g
  map_smul' a f := by
    refine Cochain.ext _ _ fun n m h ↦ tensor_ext fun p q e x y ↦ ?_
    rw [RingHom.id_apply, Cochain.smul_v, ModuleCat.hom_smul, LinearMap.smul_apply,
      first_apply _ _ _ rfl, first_apply _ _ _ rfl,
      Cochain.smul_v, ModuleCat.hom_smul, LinearMap.smul_apply]
    exact map_smul ((pair L M _).flip y) a _

/-- Extension by the identity sends chain maps to their ordinary tensors, by
`Cochain.tensor_ofHom`. -/
lemma first_ofHom (M : Cochains k) (f : K ⟶ L) :
    first M (Cochain.ofHom f) = Cochain.ofHom (f ⊗ₘ 𝟙 M) := by
  refine Cochain.ext _ _ fun n m e ↦ ?_
  unfold first
  rw [Cochain.tensorRightId_v, Cochain.tensor_ofHom]
  rfl

/-- Extension by the identity commutes with the cochain differential by
`Cochain.tensor_δ_v`, since the identity is closed. -/
lemma first_delta (M : Cochains k) (f : Cochain K L r) :
    first M (δ r (r + 1) f) = δ r (r + 1) (first M f) := by
  refine Cochain.ext _ _ fun n m h ↦ ?_
  unfold first
  have ht := Cochain.tensor_δ_v f (Cochain.ofHom (𝟙 M)) n m (by omega)
  simp only [δ_ofHom, Cochain.tensor_zero_right, Cochain.zero_v, smul_zero, add_zero] at ht
  rw [Cochain.tensorRightId_v, ← ht]
  rw [δ_v _ _ rfl _ n m _ (n + r) (n + 1) (by omega) (by omega),
    δ_v _ _ rfl _ n m _ (n + r) (n + 1) (by omega) rfl]
  simp only [Cochain.tensorRightId_v, add_zero]
  rfl

/-- Reassociate three homogeneous entries to the right, by `ι_ι_associator_hom`. -/
lemma tensor_assoc (h : p + q = i) (e : q + r = j) (d : i + r = n)
    (x : K.X p) (y : L.X q) (z : M.X r) :
    ((α_ K L M).hom.f n).hom (tensorElement (K ⊗ L) M d (tensorElement K L h x y) z) =
      tensorElement K (L ⊗ M) (by omega : p + j = n) x (tensorElement L M e y z) := by
  have t := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_ι_associator_hom K L M p q r i j n h e d (by omega))) ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at t
  erw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at t
  exact t

/-- The canonical generator of the tensor unit, in degree zero. -/
def emptyWord (k : Type u) [CommRing k] : (𝟙_ (Cochains k)).X 0 :=
  (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat k))).inv.hom 1

/-- The inverse left unitor prepends the degree-zero generator by `leftUnitor_inv_f`. -/
lemma empty_left (x : K.X n) :
    ((λ_ K).inv.f n).hom x =
      tensorElement (𝟙_ (Cochains k)) K (zero_add n) (emptyWord k) x := by
  rw [leftUnitor_inv_f, leftUnitor'_inv]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

/-- The inverse right unitor appends the degree-zero generator by `rightUnitor_inv_f`. -/
lemma empty_right (x : K.X n) :
    ((ρ_ K).inv.f n).hom x =
      tensorElement K (𝟙_ (Cochains k)) (add_zero n) x (emptyWord k) := by
  rw [rightUnitor_inv_f, rightUnitor'_inv]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

open MathlibExt.CategoryTheory.MonoidalTensorWordModels BraidedCategory

variable {k : Type u} [CommRing k] {U V : Cochains k}

private def separate (A : Cochains k) (xs : List (Cochains k))
    (h : U = word xs) (e : V = word (xs ++ [A])) : V ≅ U ⊗ A :=
  eqToIso e ≪≫ appendIso xs [A] ≪≫ tensorIso (eqToIso h.symm) (ρ_ A)

private lemma separate_cons (A : Cochains k) (xs : List (Cochains k))
    (h : U = word xs) (e : V = word (xs ++ [A])) :
    (separate (U := A ⊗ U) (V := A ⊗ V) A (A :: xs)
      (congrArg (A ⊗ ·) h) (congrArg (A ⊗ ·) e)).hom =
      (𝟙 A ⊗ₘ (separate A xs h e).hom) ≫ (α_ A U A).inv := by
  subst U V
  simp only [separate, appendIso, List.cons_append, word, Iso.trans_hom, eqToIso_refl,
    Iso.refl_hom, tensorIso_hom, Iso.symm_hom, Category.id_comp, id_tensorHom,
    whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]

private lemma word_succ (A : Cochains k) (l : ℕ) :
    tensorPower A (l + 1) = word (List.replicate l A ++ [A]) := by
  rw [tensorPower_eq_word, ← List.replicate_one (a := A),
    ← List.replicate_add]

/-- Separate the last factor of a nonempty tensor power using `appendIso`. -/
def splitEnd (A : Cochains k) (l : ℕ) : tensorPower A (l + 1) ≅ tensorPower A l ⊗ A :=
  eqToIso (by rw [tensorPower_eq_word, ← List.replicate_one (a := A), ← List.replicate_add]) ≪≫
    appendIso (List.replicate l A) [A] ≪≫ tensorIso (eqToIso (tensorPower_eq_word A l).symm) (ρ_ A)

/-- On one letter, the trailing unit is moved to the front. -/
lemma splitEnd_zero (A : Cochains k) :
    (splitEnd A 0).hom = (ρ_ A).hom ≫ (λ_ A).inv := by
  change 𝟙 _ ≫ (λ_ (A ⊗ 𝟙_ _)).inv ≫ (𝟙 _ ⊗ₘ (ρ_ A).hom) = _
  rw [Category.id_comp, id_tensorHom, leftUnitor_inv_naturality]

/-- Separating the last letter commutes with prepending one, up to reassociation. -/
lemma splitEnd_succ (A : Cochains k) (l : ℕ) :
    (splitEnd A (l + 1)).hom =
      (𝟙 A ⊗ₘ (splitEnd A l).hom) ≫ (α_ A (tensorPower A l) A).inv := by
  unfold splitEnd
  simp only [List.replicate_succ]
  exact separate_cons A _ (tensorPower_eq_word A l) (word_succ A l)

/-- Native cyclic rotation is separation followed by the cochain braiding. -/
lemma rotate_splitEnd (A : Cochains k) (l : ℕ) :
    (cyclicRotation A l).hom =
      (splitEnd A l).hom ≫ (β_ (tensorPower A l) A).hom := by
  simp only [splitEnd, cyclicRotation, rotateLast, Iso.trans_hom, eqToIso.hom,
    tensorIso_hom, Iso.refl_hom, Category.assoc]
  rw [tensorHom_def' (eqToHom _) (ρ_ A).hom, Category.assoc, braiding_naturality_left]
  simp only [id_tensorHom, whiskerLeft_eqToHom]

/-- Append an entry by the inverse of the separation isomorphism. -/
def snoc (A : Cochains k) (l : ℕ) (e : i + j = n) (x : (tensorPower A l).X i) (y : A.X j) :
    (tensorPower A (l + 1)).X n :=
  ((splitEnd A l).inv.f n).hom (tensorElement _ _ e x y)

/-- Separating a word formed by appending recovers its two factors. -/
lemma splitEnd_snoc (A : Cochains k) (l : ℕ) (e : i + j = n) (x : (tensorPower A l).X i)
    (y : A.X j) : ((splitEnd A l).hom.f n).hom (snoc A l e x y) =
      tensorElement _ _ e x y := by
  rw [snoc, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← comp_f, Iso.inv_hom_id]
  rfl

/-- The appended letter crosses the whole prefix when rotated to the front. -/
lemma rotate_snoc (A : Cochains k) (l : ℕ) (e : i + j = n) (x : (tensorPower A l).X i)
    (y : A.X j) : ((cyclicRotation A l).hom.f n).hom (snoc A l e x y) =
      (i * j).negOnePow • tensorElement A (tensorPower A l) (by omega : j + i = n) y x := by
  rw [rotate_splitEnd, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, splitEnd_snoc]
  exact tensor_braid e x y

/-- Appending to a nonempty word keeps the first entry. -/
lemma snoc_cons (A : Cochains k) (l : ℕ) (h : p + q = i) (e : i + j = n) (d : q + j = m)
    (x : A.X p) (y : (tensorPower A l).X q) (z : A.X j) :
    snoc A (l + 1) e (tensorElement A _ h x y) z =
      tensorElement A (tensorPower A (l + 1)) (by omega : p + m = n) x (snoc A l d y z) := by
  apply (ModuleCat.mono_iff_injective ((splitEnd A (l + 1)).hom.f n)).mp inferInstance
  change ((splitEnd A (l + 1)).hom.f n).hom _ = ((splitEnd A (l + 1)).hom.f n).hom _
  rw [splitEnd_snoc, splitEnd_succ, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  have w := tensor_map (𝟙 A) (splitEnd A l).hom (by omega : p + m = n) x (snoc A l d y z)
  rw [splitEnd_snoc, id_f, ModuleCat.hom_id, LinearMap.id_apply] at w
  exact ((congrArg ((α_ A (tensorPower A l) A).inv.f n).hom w).trans
    (tensor_assoc_inv h d (by omega : p + m = n) x y z)).symm

/-- Induction on the homogeneous tensors of a fixed total degree, using
`tensor_ext` on the quotient by elements satisfying the property at every scale. -/
@[elab_as_elim]
lemma tensor_induction {motive : (K ⊗ L).X n → Prop}
    (pure : ∀ (p q : ℤ) (h : p + q = n) (x : K.X p) (y : L.X q),
      motive (tensorElement K L h x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (z : (K ⊗ L).X n) : motive z := by
  have hz : motive 0 := by
    simpa only [tensorElement, TensorProduct.zero_tmul, map_zero] using
      pure 0 n (zero_add n) 0 0
  let S : Submodule k ((K ⊗ L).X n) :=
    { carrier := {x | ∀ r : k, motive (r • x)}
      add_mem' := fun {x y} hx hy r ↦ by rw [smul_add]; exact add _ _ (hx r) (hy r)
      zero_mem' := fun r ↦ by rw [smul_zero]; exact hz
      smul_mem' := fun a x hx r ↦ by rw [smul_smul]; exact hx _ }
  have h : ModuleCat.ofHom S.mkQ = 0 := by
    refine tensor_ext fun p q e x y ↦ (Submodule.Quotient.mk_eq_zero S).mpr ?_
    intro r
    change motive (r • (pair K L e).flip y x)
    rw [← map_smul]
    exact pure p q e _ y
  have hz' : z ∈ S := (Submodule.Quotient.mk_eq_zero S).mp
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z)
  simpa using hz' (1 : k)

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
