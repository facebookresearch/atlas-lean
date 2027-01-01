/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels
import MathlibExt.CategoryTheory.DGBarRestrictionMap

/-!
# The mixed trace map of a DG functor

For a DG functor between DG categories over a commutative ring, the tensor of the
Hom maps on each cyclic word respects composition, insertion of an identity, and rotation.
This gives naturality of the Hochschild differential and the Connes operator on the direct
sum. Over a field, given mixed trace models for the source and target, the resulting
cochain map intertwines the Connes operators and acts by the prescribed map on every bar.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.MonoidalTensorWordModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

universe u

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.Algebra.Homology.DGCategoryTraceMap

variable {k : Type u} [CommRing k] {C D : DGCat k} (F : C ⟶ D)

-- Use lists to split a cycle at either end without changing its summand.
private lemma vertices (xs : List C) {n : ℕ} (h : xs.length = n) :
    ∃ t : Fin n → C, xs = List.ofFn t := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

private def incl (a : C) (xs : List C) {n : ℕ} (h : xs.length = n) :
    pathTensor C a xs a ⟶ barTerm C n :=
  eqToHom (congrArg (fun l => pathTensor C a l a) (vertices xs h).choose_spec) ≫
    Sigma.ι (fun s : CyclicObjects C n => cycleTensor C s) ⟨a, (vertices xs h).choose⟩

private lemma incl_eq (a : C) (xs : List C) {n : ℕ} (h : xs.length = n) (t : Fin n → C)
    (ht : xs = List.ofFn t) :
    incl a xs h = eqToHom (congrArg (fun l => pathTensor C a l a) ht) ≫
      Sigma.ι (fun s : CyclicObjects C n => cycleTensor C s) ⟨a, t⟩ := by
  have e := List.ofFn_injective ((vertices xs h).choose_spec.symm.trans ht)
  subst t
  rfl

private lemma bar_ext {n : ℕ} {X : Cochains k} {f g : barTerm C n ⟶ X}
    (h : ∀ (a : C) (xs : List C) (hx : xs.length = n), incl a xs hx ≫ f = incl a xs hx ≫ g) :
    f = g := by
  apply Sigma.hom_ext
  rintro ⟨a, t⟩
  have e := h a (List.ofFn t) List.length_ofFn
  erw [incl_eq _ _ _ t rfl, eqToHom_refl, Category.id_comp] at e
  exact e

@[reassoc]
private lemma incl_map (a : C) (xs : List C) {n : ℕ} (h : xs.length = n) :
    incl a xs h ≫ barMap F n = mapPathTensor F a xs a ≫
      incl (F.obj a) (xs.map F.obj) (by simpa using h) := by
  obtain ⟨t, rfl⟩ := vertices xs h
  rw [incl_eq _ _ _ t rfl, incl_eq _ _ _ (F.obj ∘ t) (List.map_ofFn ..)]
  erw [eqToHom_refl, Category.id_comp, barMap, Sigma.ι_comp_desc, mapCycleTensor,
    Category.assoc]

@[reassoc]
private lemma incl_head (a b : C) (xs : List C) {n : ℕ} (h : (b :: xs).length = n + 1) :
    incl a (b :: xs) h ≫ headFace C n =
      contractFirst C a b xs a ≫ incl a xs (Nat.succ.inj h) := by
  obtain ⟨t, rfl⟩ := vertices xs (Nat.succ.inj h)
  rw [incl_eq _ _ _ (Fin.cons b t) (List.ofFn_cons b t).symm, incl_eq _ _ _ t rfl]
  erw [eqToHom_refl, Category.id_comp, Category.assoc, headFace, Sigma.ι_comp_desc,
    headFaceWord, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[reassoc]
private lemma incl_extra (a : C) (xs : List C) {n : ℕ} (h : xs.length = n) :
    incl a xs h ≫ extraDegeneracy C n = (λ_ (pathTensor C a xs a)).inv ≫
      (eId (Cochains k) a ⊗ₘ 𝟙 _) ≫ incl a (a :: xs) (by simp [h]) := by
  obtain ⟨t, rfl⟩ := vertices xs h
  rw [incl_eq _ _ _ t rfl, incl_eq _ _ _ (Fin.cons a t) (List.ofFn_cons a t).symm]
  erw [eqToHom_refl, Category.id_comp, extraDegeneracy, Sigma.ι_comp_desc, extraWord,
    Category.assoc, Category.assoc]

-- Split off the closing edge, keeping the trailing tensor unit on both words.
private def splitLast (a : C) (xs : List C) (b c : C) :
    pathTensor C a (xs ++ [b]) c ⟶ pathTensor C a xs b ⊗ pathTensor C b [] c :=
  eqToHom (congrArg word (pathFactors_append_last C a b c xs)) ≫
    (appendIso (pathFactors C a xs b) [dgHomComplex k b c]).hom

@[reassoc]
private lemma incl_rotation (a : C) (xs : List C) (b : C) {n : ℕ}
    (h : (xs ++ [b]).length = n + 1) :
    incl a (xs ++ [b]) h ≫ rotation C (n + 1) = splitLast a xs b a ≫
      (𝟙 _ ⊗ₘ (ρ_ (dgHomComplex k b a)).hom) ≫ (β_ _ _).hom ≫
        incl b (a :: xs) (by simpa using h) := by
  obtain ⟨t, ht⟩ := vertices (xs ++ [b]) h
  rw [List.ofFn_succ', List.concat_eq_append] at ht
  obtain ⟨rfl, hb⟩ := List.append_inj ht (by simp_all)
  have := (List.cons.inj hb).1
  subst b
  rw [incl_eq _ _ _ t (by rw [List.ofFn_succ', List.concat_eq_append]),
    incl_eq _ _ _ (Fin.cons a (fun i : Fin n => t i.castSucc)) (List.ofFn_cons ..).symm]
  erw [rotation, Category.assoc, Sigma.ι_comp_desc, rotationWordIso]
  simp only [Iso.trans_hom, eqToIso.hom, rotateLast, splitLast, Category.assoc,
    eqToHom_trans_assoc]
  rfl

private lemma cast_tensor (X : Cochains k) {Y Z : Cochains k} (h : Y = Z) :
    eqToHom (congrArg (X ⊗ ·) h) = 𝟙 X ⊗ₘ eqToHom h := by
  subst Z
  simp

private lemma splitLast_cons (a x : C) (xs : List C) (b c : C) :
    splitLast a (x :: xs) b c = (𝟙 (dgHomComplex k a x) ⊗ₘ splitLast x xs b c) ≫
      (α_ _ _ _).inv := by
  let h := congrArg word (pathFactors_append_last C x b c xs)
  unfold splitLast
  erw [cast_tensor (dgHomComplex k a x) h, appendIso, Iso.trans_hom, tensorIso_hom,
    Iso.refl_hom, Iso.symm_hom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rfl

private def mapLast (a : C) (xs : List C) (b c : C) :
    pathTensor C a (xs ++ [b]) c ⟶
      pathTensor D (F.obj a) (xs.map F.obj ++ [F.obj b]) (F.obj c) :=
  mapPathTensor F a (xs ++ [b]) c ≫
    eqToHom (congrArg (fun l => pathTensor D (F.obj a) l (F.obj c))
      (List.map_append (f := F.obj) (l₁ := xs) (l₂ := [b])))

private lemma map_cons (a x : C) (xs : List C) (b : C) :
    mapPathTensor F a (x :: xs) b = F.map a x ⊗ₘ mapPathTensor F x xs b := by
  rw [mapPathTensor]

private lemma mapLast_cons (a x : C) (xs : List C) (b c : C) :
    mapLast F a (x :: xs) b c = F.map a x ⊗ₘ mapLast F x xs b c := by
  let h := congrArg (fun l => pathTensor D (F.obj x) l (F.obj c))
    (List.map_append (f := F.obj) (l₁ := xs) (l₂ := [b]))
  change (mapPathTensor F a (x :: (xs ++ [b])) c ≫
    eqToHom (congrArg (dgHomComplex k (F.obj a) (F.obj x) ⊗ ·) h)) = _
  rw [map_cons, cast_tensor _ h, tensorHom_comp_tensorHom, Category.comp_id]
  rfl

private lemma splitLast_nil (a b c : C) :
    splitLast a [] b c = (𝟙 (dgHomComplex k a b) ⊗ₘ (λ_ (pathTensor C b [] c)).inv) ≫
      (α_ _ _ _).inv := by
  unfold splitLast
  simp only [pathFactors, appendIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, eqToHom_refl]
  exact Category.id_comp _

private lemma map_nil (a b : C) :
    mapPathTensor F a [] b = F.map a b ⊗ₘ 𝟙 (𝟙_ (Cochains k)) := by
  rw [mapPathTensor]

private lemma split_naturality {A B X Y Z X' Y' Z' : Cochains k}
    (f : A ⟶ B) (g : X ⟶ X') (u : Y ⟶ Y') (v : Z ⟶ Z')
    (s : X ⟶ Y ⊗ Z) (s' : X' ⟶ Y' ⊗ Z') (h : g ≫ s' = s ≫ (u ⊗ₘ v)) :
    (f ⊗ₘ g) ≫ (𝟙 B ⊗ₘ s') ≫ (α_ _ _ _).inv =
      ((𝟙 A ⊗ₘ s) ≫ (α_ _ _ _).inv) ≫ ((f ⊗ₘ u) ⊗ₘ v) := by
  rw [Category.assoc, ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, h]

private lemma map_splitLast (a : C) (xs : List C) (b c : C) :
    mapLast F a xs b c ≫
      splitLast (F.obj a) (xs.map F.obj) (F.obj b) (F.obj c) = splitLast a xs b c ≫
        (mapPathTensor F a xs b ⊗ₘ mapPathTensor F b [] c) := by
  induction xs generalizing a with
  | nil =>
    have he : mapLast F a [] b c = F.map a b ⊗ₘ mapPathTensor F b [] c := by
      unfold mapLast
      erw [eqToHom_refl, Category.comp_id]
      exact map_cons F a b [] c
    erw [he, splitLast_nil (F.obj a) (F.obj b) (F.obj c), splitLast_nil a b c, map_nil F a b]
    exact split_naturality (F.map a b) (mapPathTensor F b [] c) (𝟙 _) (mapPathTensor F b [] c)
      (λ_ _).inv (λ_ _).inv (by rw [leftUnitor_inv_naturality, id_tensorHom])
  | cons x xs ih =>
    erw [mapLast_cons, splitLast_cons (F.obj a) (F.obj x) (xs.map F.obj) (F.obj b) (F.obj c),
      splitLast_cons a x xs b c, map_cons F a x xs]
    exact split_naturality (F.map a x) _ _ _ _ _ (ih x)

private lemma map_contract_aux (a b c : C) {V W : Cochains k} (g : V ⟶ W) :
    (F.map a b ⊗ₘ F.map b c ⊗ₘ g) ≫ (α_ _ _ _).inv ≫
      (eComp (Cochains k) (F.obj a) (F.obj b) (F.obj c) ⊗ₘ 𝟙 W) =
    (α_ _ _ _).inv ≫ (eComp (Cochains k) a b c ⊗ₘ 𝟙 V) ≫ (F.map a c ⊗ₘ g) := by
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, F.map_comp]

private lemma map_contract (a b : C) (xs : List C) (c : C) :
    mapPathTensor F a (b :: xs) c ≫
      contractFirst D (F.obj a) (F.obj b) (xs.map F.obj) (F.obj c) =
    contractFirst C a b xs c ≫ mapPathTensor F a xs c := by
  cases xs with
  | nil =>
    rw [map_cons, map_nil, map_nil]
    exact (map_contract_aux F a b c (𝟙 (𝟙_ (Cochains k)))).trans (Category.assoc ..).symm
  | cons x xs =>
    rw [map_cons, map_cons, map_cons]
    exact (map_contract_aux F a b x (mapPathTensor F x xs c)).trans (Category.assoc ..).symm

private lemma map_head (n : ℕ) :
    barMap F (n + 1) ≫ headFace D n = headFace C n ≫ barMap F n := by
  apply bar_ext
  rintro a (_ | ⟨b, xs⟩) h
  · cases h
  rw [incl_map_assoc, incl_head_assoc, incl_map]
  have hD : (F.obj b :: xs.map F.obj).length = n + 1 := by simpa using h
  erw [incl_head (F.obj a) (F.obj b) (xs.map F.obj) hD]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ incl (F.obj a) (xs.map F.obj) (Nat.succ.inj hD))
      (map_contract F a b xs a)).trans (Category.assoc ..))

private lemma map_extra (n : ℕ) :
    barMap F n ≫ extraDegeneracy D n = extraDegeneracy C n ≫ barMap F (n + 1) := by
  apply bar_ext
  intro a xs h
  erw [incl_map_assoc, incl_extra, incl_extra_assoc, incl_map, map_cons F a a xs,
    leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, F.map_id]
  rfl

private lemma incl_cast (a : C) {xs ys : List C} {n : ℕ} (h : xs.length = n) (e : xs = ys) :
    incl a xs h = eqToHom (congrArg (fun l => pathTensor C a l a) e) ≫
      incl a ys (e ▸ h) := by
  subst ys
  simp

@[reassoc]
private lemma incl_mapLast (a : C) (xs : List C) (b : C) {n : ℕ}
    (h : (xs ++ [b]).length = n) :
    incl a (xs ++ [b]) h ≫ barMap F n = mapLast F a xs b a ≫
      incl (F.obj a) (xs.map F.obj ++ [F.obj b]) (by simpa using h) := by
  rw [incl_map, incl_cast _ _ List.map_append, mapLast, Category.assoc]
  rfl

@[reassoc]
private lemma rotate_naturality {X Y A B : Cochains k} (f : X ⟶ Y) (g : A ⟶ B) :
    (f ⊗ₘ g ⊗ₘ 𝟙 (𝟙_ (Cochains k))) ≫ (𝟙 Y ⊗ₘ (ρ_ B).hom) ≫ (β_ Y B).hom =
      (𝟙 X ⊗ₘ (ρ_ A).hom) ≫ (β_ X A).hom ≫ (g ⊗ₘ f) := by
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_id, rightUnitor_naturality,
    ← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]

private lemma rotation_zero (C : DGCat k) : rotation C 0 = 𝟙 _ := by
  apply Sigma.hom_ext
  intro s
  erw [rotation, Sigma.ι_comp_desc, rotationWordIso, Iso.refl_hom, Category.id_comp]

private lemma map_rotation (n : ℕ) :
    barMap F n ≫ rotation D n = rotation C n ≫ barMap F n := by
  cases n with
  | zero => rw [rotation_zero, rotation_zero, Category.comp_id, Category.id_comp]
  | succ n =>
    apply bar_ext
    intro a xs h
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, b, hb⟩
    · cases h
    rw [List.concat_eq_append] at hb
    subst xs
    rw [incl_mapLast_assoc, incl_rotation, incl_rotation_assoc, incl_map, map_cons F b a ys,
      ← Category.assoc, map_splitLast, Category.assoc, map_nil]
    exact congrArg (splitLast a ys b a ≫ ·) (rotate_naturality_assoc
      (mapPathTensor F a ys b) (F.map b a)
      (incl (F.obj b) (F.obj a :: ys.map F.obj) (n := n + 1) (by simpa using h)))

private lemma map_power (n m : ℕ) :
    barMap F n ≫ rotationPower D n m = rotationPower C n m ≫ barMap F n := by
  induction m with
  | zero => simp [rotationPower]
  | succ m ih =>
    rw [rotationPower, rotationPower, ← Category.assoc, ih, Category.assoc, map_rotation,
      Category.assoc]

private lemma map_face (n : ℕ) (i : Fin (n + 2)) :
    barMap F (n + 1) ≫ face D n i = face C n i ≫ barMap F n := by
  unfold face
  rw [← Category.assoc, map_power, Category.assoc, ← Category.assoc (barMap F _),
    map_head, Category.assoc, map_power, Category.assoc, Category.assoc]

private lemma map_signed (n : ℕ) :
    barMap F n ≫ signedRotation D n = signedRotation C n ≫ barMap F n := by
  rw [signedRotation, signedRotation, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    map_rotation]

private lemma map_norm (n : ℕ) :
    barMap F n ≫ cyclicNorm D n = cyclicNorm C n ≫ barMap F n := by
  rw [cyclicNorm, cyclicNorm, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  clear hi
  induction i with
  | zero => simp [signedRotationPower]
  | succ i ih =>
    rw [signedRotationPower, signedRotationPower, ← Category.assoc, ih, Category.assoc,
      map_signed, Category.assoc]

private lemma map_connesBar (n : ℕ) :
    barMap F n ≫ connesBar D n = connesBar C n ≫ barMap F (n + 1) := by
  unfold connesBar
  rw [← Category.assoc, map_norm, Category.assoc, ← Category.assoc (barMap F _),
    map_extra, Category.assoc, Preadditive.comp_sub, Category.comp_id, map_signed,
    Category.assoc, Category.assoc, Preadditive.sub_comp, Category.id_comp]

-- Check each differential on one summand, transporting only its cochain degree.
open MathlibExt.Algebra.Homology.DGCyclicMixedModels (degreeCast_map)

private lemma apply_square {A B X Y : ModuleCat.{u} k} {a : A ⟶ B} {b : B ⟶ Y}
    {c : A ⟶ X} {d : X ⟶ Y} (e : a ≫ b = c ≫ d) (x : A) :
    b.hom (a.hom x) = d.hom (c.hom x) :=
  ConcreteCategory.congr_hom e x

private lemma map_internal (r : ℤ) (n : ℕ) (x : TraceSummand C r n) :
    traceInternalBlock D r n (((barMap F n).f _).hom x) =
      traceTermMap F (r + 1) (traceInternalBlock C r n x) := by
  simp only [traceInternalBlock, LinearMap.comp_apply, traceTermMap, includeTrace,
    DirectSum.toModule_lof]
  rw [apply_square ((barMap F n).comm (r + n) (r + n + 1)), ← degreeCast_map]

private lemma map_faces (r : ℤ) (n : ℕ) (x : TraceSummand C r n) :
    traceFaceBlock D r n (((barMap F n).f _).hom x) =
      traceTermMap F (r + 1) (traceFaceBlock C r n x) := by
  cases n with
  | zero => simp [traceFaceBlock]
  | succ n =>
    simp only [traceFaceBlock, LinearMap.comp_apply, traceTermMap, includeTrace,
      DirectSum.toModule_lof, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := congrArg (fun g => g.f (r + ((n + 1 : ℕ) : ℤ))) (map_face F n i)
    simp only [HomologicalComplex.comp_f] at e
    rw [apply_square e, ← degreeCast_map]

private lemma map_differential (r : ℤ) :
    ModuleCat.ofHom (traceTermMap F r) ≫ ModuleCat.ofHom (traceDifferential D r) =
      ModuleCat.ofHom (traceDifferential C r) ≫ ModuleCat.ofHom (traceTermMap F (r + 1)) := by
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  congr 1
  apply DirectSum.linearMap_ext k
  intro n
  ext x : 1
  simp only [LinearMap.comp_apply, traceDifferential, traceTermMap, includeTrace,
    DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul]
  rw [map_internal, map_faces]
  rfl

private lemma map_connes (r : ℤ) :
    ModuleCat.ofHom (traceTermMap F r) ≫ ModuleCat.ofHom (connesDifferential D r) =
      ModuleCat.ofHom (connesDifferential C r) ≫ ModuleCat.ofHom (traceTermMap F (r - 1)) := by
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  congr 1
  apply DirectSum.linearMap_ext k
  intro n
  ext x : 1
  simp only [LinearMap.comp_apply, connesDifferential, traceTermMap, includeTrace,
    DirectSum.toModule_lof]
  have e := congrArg (fun g => g.f (r + (n : ℤ))) (map_connesBar F n)
  simp only [HomologicalComplex.comp_f] at e
  rw [apply_square e, ← degreeCast_map]

end MathlibExt.Algebra.Homology.DGCategoryTraceMap

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open MathlibExt.Algebra.Homology.DGCategoryTraceMap

/-- A DG functor induces the fixed trace map on every actual bar tensor. -/
@[nolint defsWithUnderscore]
public def dg_category_trace_map (k : Type u) [Field k] (C D : DGCat k) (f : C ⟶ D)
    (M : TraceMixedModel C) (N : TraceMixedModel D) : TraceMapModel f M N where
  map :=
    { f := fun r => (M.total.termIso r).hom ≫ ModuleCat.ofHom (traceTermMap f r) ≫
        (N.total.termIso r).inv
      comm' := by
        rintro r _ rfl
        apply (cancel_mono (N.total.termIso (r + 1)).hom).mp
        simp only [Category.assoc, N.total.differential_eq, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, Category.comp_id, map_differential]
        rw [← Category.assoc (M.total.complex.d ..), M.total.differential_eq, Category.assoc] }
  term_eq r := by simp
  connes_comm := by
    intro a b h
    obtain rfl : b = a - 1 := by omega
    apply (cancel_mono (N.total.termIso (a - 1)).hom).mp
    simp only [Category.assoc, N.connes_eq, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, map_connes]
    rw [← Category.assoc (M.connes.v ..), M.connes_eq, Category.assoc]

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
