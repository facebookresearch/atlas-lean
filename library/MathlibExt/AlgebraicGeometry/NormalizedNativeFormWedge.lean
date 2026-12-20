/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ChainMap
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleCrossing
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleUnit
import MathlibExt.AlgebraicTopology.ModuleMooreComplex

/-!
# The wedge of Moore-normalized simplicial one-forms

The degreewise exterior product commutes with simplex maps because the forms `a db` span
and `(a db) ∧ (c de) = (ac) db ∧ de`. Apply this product after the Eilenberg–Zilber shuffle.
On Moore-normalized inputs, each positive face of the shuffle vanishes: mixed faces cancel
in pairs, and an unmixed face factors through a positive face of one input. Consequently
the Moore projection leaves the literal signed sum unchanged. Extending to cochain degree
`-n` preserves the tensor differential since `(-1)⁻ⁿ = (-1)ⁿ`.

Sources: S. Eilenberg and J. A. Zilber, *On products of complexes*; Stacks Project, Tag 0FKF
(the exterior product of differential forms).
-/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels (wedge)
open scoped TensorProduct Pointwise

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

universe u

variable {k : Type u} [CommRing k] {A : SAlg k}

private def termWedge (n : SimplexCategoryᵒᵖ) :
    formTerm A 1 n →ₗ[k] formTerm A 1 n →ₗ[k] formTerm A 2 n :=
  LinearMap.mk₂ k (wedge k (A.obj n) 1 1)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

private theorem gen_span (n : SimplexCategoryᵒᵖ) :
    Submodule.span k (Set.range (formGenerator A 1 n)) = ⊤ := by
  let B := A.obj n
  let e := exteriorPower.oneEquiv B (Ω[B⁄k])
  change Submodule.span k (Set.range fun b : Fin 2 → B ↦
    b 0 • exteriorPower.ιMulti B 1 (fun i ↦ KaehlerDifferential.D k B (b i.succ))) = ⊤
  apply (Submodule.map_injective_of_injective (f := e.toLinearMap.restrictScalars k) e.injective)
  rw [Submodule.map_span, Submodule.map_top,
    (LinearMap.range_eq_top (f := e.toLinearMap.restrictScalars k)).mpr e.surjective]
  have hr : (e.toLinearMap.restrictScalars k) '' Set.range (formGenerator A 1 n) =
      (Set.univ : Set B) • Set.range (KaehlerDifferential.D k B) := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b 0, Set.mem_univ _, _, ⟨b 1, rfl⟩, by simp [formGenerator, e, B]⟩
    · rintro ⟨c, -, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, ⟨![c, b], rfl⟩, by simp [formGenerator, e, B]⟩
  unfold formGenerator at hr
  rw [hr, Submodule.span_smul_of_span_eq_top Submodule.span_univ,
    KaehlerDifferential.span_range_derivation, Submodule.restrictScalars_top]

private theorem wedge_generators (n : SimplexCategoryᵒᵖ) (b c : Fin 2 → A.obj n) :
    termWedge n (formGenerator A 1 n b) (formGenerator A 1 n c) =
      formGenerator A 2 n ![b 0 * c 0, b 1, c 1] := by
  apply Subtype.ext
  change (_ • _) * (_ • _) = _ • _
  simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_apply, smul_smul, Matrix.vecTail, mul_comm (c 0) (b 0)]

private def termMap (M : SimplicialDRModel A) (r : ℕ) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    formTerm A r m ⟶ formTerm A r n :=
  (M.termIso r m).inv ≫ (M.forms r).map f ≫ (M.termIso r n).hom

private theorem wedge_natural (M : SimplicialDRModel A) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x y : formTerm A 1 m) :
    termMap M 2 f (termWedge m x y) = termWedge n (termMap M 1 f x) (termMap M 1 f y) := by
  let g := (termMap M 1 f).hom
  let h := (termMap M 2 f).hom
  let lhs := (termWedge (A := A) m).compr₂ h
  let rhs := ((termWedge (A := A) n).comp g).compl₂ g
  suffices he : lhs = rhs from congrArg (fun F ↦ (F x) y) he
  apply LinearMap.ext_on_range (gen_span m)
  intro b
  apply LinearMap.ext_on_range (gen_span m)
  intro c
  change termMap M 2 f (termWedge m (formGenerator A 1 m b) (formGenerator A 1 m c)) = _
  rw [wedge_generators, show ∀ r d, termMap M r f (formGenerator A r m d) =
    formGenerator A r n (fun i ↦ A.map f (d i)) from fun r d ↦ M.map_generator r m n f d]
  change _ = termWedge n (termMap M 1 f (formGenerator A 1 m b))
    (termMap M 1 f (formGenerator A 1 m c))
  rw [show ∀ d, termMap M 1 f (formGenerator A 1 m d) =
    formGenerator A 1 n (fun i ↦ A.map f (d i)) from fun d ↦ M.map_generator 1 m n f d,
    show termMap M 1 f (formGenerator A 1 m c) = _ from M.map_generator 1 m n f c,
    wedge_generators]
  congr 1
  funext i
  fin_cases i <;> simp

private def simplicialWedge (M : SimplicialDRModel A) : M.forms 1 ⊗ M.forms 1 ⟶ M.forms 2 where
  app n := ((M.termIso 1 n).hom ⊗ₘ (M.termIso 1 n).hom) ≫
    ModuleCat.ofHom (TensorProduct.lift (termWedge n)) ≫ (M.termIso 2 n).inv
  naturality m n f := by
    apply (cancel_mono (M.termIso 2 n).hom).mp
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have h := (wedge_natural M f ((M.termIso 1 m).hom x) ((M.termIso 1 m).hom y)).symm
    simp only [termMap, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      Iso.hom_inv_id_apply, Monoidal.tensorObj_obj, Monoidal.tensorObj_map, ModuleCat.of_coe,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ConcreteCategory.hom_ofHom, ModuleCat.MonoidalCategory.tensorHom_tmul] at h ⊢
    exact h

open EilenbergZilber
open scoped Simplicial

private abbrev SS := MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.Shuffle

private def positions {p q : ℕ} : Shuffle p q ≃ SS p q := Shuffle.equivLeftPositions

private theorem sign_positions {p q : ℕ} (s : Shuffle p q) :
    shuffleSignZ s = (-1 : ℤ) ^
      MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.inversions (positions s) := by
  rw [s.shuffleSignZ_eq_neg_one_pow_crossingNumber]
  congr 1
  unfold Shuffle.crossingNumber MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.inversions
  apply Finset.card_bij (fun x _ ↦ x.swap)
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change b ∉ s.leftPositions.val ∧ a ∈ s.leftPositions.val ∧ b < a
    exact ⟨fun hb ↦ (s.mem_rightPositions_iff_not_mem_leftPositions b).mp hx.1.2 hb,
      hx.1.1, hx.2⟩
  · exact fun _ _ _ _ h ↦ Prod.swap_injective h
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.2.1,
      Set.powersetCard.mem_coe_iff.mpr ((s.mem_rightPositions_iff_not_mem_leftPositions a).mpr
        (fun ha ↦ hx.1 (Set.powersetCard.mem_coe_iff.mpr ha)))⟩, hx.2.2⟩, rfl⟩

private theorem right_positions {p q : ℕ} (s : Shuffle p q) :
    s.rightHom = MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.rightProjection
      (positions s) := by
  ext i
  change ((s.rightPositions.val.filter fun j ↦ j.val < i.val).card : ℕ) = _
  rw [s.rightPositions_eq_compl]
  rfl

private theorem left_positions {p q : ℕ} (s : Shuffle p q) :
    s.leftHom = MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.leftProjection
      (positions s) := rfl

open HomologicalComplex Limits

private abbrev NC := ChainComplex (ModuleCat.{u} k) ℕ
private abbrev E := ComplexShape.embeddingUpIntLE 0

private abbrev degree (K : NC (k := k)) {a : ℕ} {i : ℤ} (h : -(a : ℤ) = i) :=
  K.extendXIso E (i := a) (i' := i) (by simpa [E] using h)

private def extendedSummand (K L : NC (k := k)) (i j n : ℤ) (h : i + j = n) :
    (K.extend E).X i ⊗ (L.extend E).X j ⟶ ((K ⊗ L).extend E).X n :=
  if hi : i ≤ 0 then if hj : j ≤ 0 then
    ((degree K (a := i.natAbs) (i := i) (by omega)).hom ⊗ₘ
      (degree L (a := j.natAbs) (i := j) (by omega)).hom) ≫
      ιTensorObj K L i.natAbs j.natAbs _ rfl ≫
        (degree (K ⊗ L) (a := i.natAbs + j.natAbs) (i := n) (by omega)).inv
    else 0 else 0

private def extendedTensorF (K L : NC (k := k)) (n : ℤ) :
    (K.extend E ⊗ L.extend E).X n ⟶ ((K ⊗ L).extend E).X n :=
  mapBifunctorDesc fun i j h ↦ extendedSummand K L i j n h

@[reassoc] private theorem inc_extended (K L : NC (k := k)) (i j n : ℤ) (h : i + j = n) :
    ιTensorObj (K.extend E) (L.extend E) i j n h ≫ extendedTensorF K L n =
      extendedSummand K L i j n h := ι_mapBifunctorDesc _ i j h

private theorem summand_neg (K L : NC (k := k)) {i j n : ℤ} (h : i + j = n)
    {a b t : ℕ} (ha : -(a : ℤ) = i) (hb : -(b : ℤ) = j) (ht : a + b = t) :
    extendedSummand K L i j n h =
      ((degree K ha).hom ⊗ₘ (degree L hb).hom) ≫ ιTensorObj K L a b t ht ≫
        (degree (K ⊗ L) (a := t) (by omega)).inv := by
  have he : ∀ (a' b' : ℕ) (ha' : -(a' : ℤ) = i) (hb' : -(b' : ℤ) = j),
      ((degree K ha').hom ⊗ₘ (degree L hb').hom) ≫ ιTensorObj K L a' b' _ rfl ≫
        (degree (K ⊗ L) (a := a' + b') (i := n) (by omega)).inv =
      ((degree K ha).hom ⊗ₘ (degree L hb).hom) ≫ ιTensorObj K L a b t ht ≫
        (degree (K ⊗ L) (a := t) (i := n) (by omega)).inv := by
    intro a' b' ha' hb'
    obtain rfl : a' = a := by omega
    obtain rfl : b' = b := by omega
    subst t; rfl
  unfold extendedSummand
  rw [dite_eq_left (show i ≤ 0 by omega), dite_eq_left (show j ≤ 0 by omega)]
  apply he

private theorem zero_source (K : NC (k := k)) {i : ℤ} (h : 0 < i) : IsZero ((K.extend E).X i) :=
  K.isZero_extend_X E i ((ComplexShape.notMem_range_embeddingUpIntLE_iff 0 i).mpr h)

private theorem zero_tensor_left {P Q : ModuleCat.{u} k} (h : IsZero P) : IsZero (P ⊗ Q) := by
  exact (IsZero.iff_id_eq_zero _).mpr (by rw [← id_tensorHom_id, h.eq_of_src (𝟙 P) 0,
    MonoidalPreadditive.zero_tensor])

private theorem zero_tensor_right {P Q : ModuleCat.{u} k} (h : IsZero Q) : IsZero (P ⊗ Q) := by
  exact (IsZero.iff_id_eq_zero _).mpr (by rw [← id_tensorHom_id, h.eq_of_src (𝟙 Q) 0,
    MonoidalPreadditive.tensor_zero])

private theorem extend_d (K : NC (k := k)) {a b : ℕ} {i j : ℤ}
    (hi : -(a : ℤ) = i) (hj : -(b : ℤ) = j) :
    (K.extend E).d i j = (degree K hi).hom ≫ K.d a b ≫ (degree K hj).inv :=
  K.extend_d_eq E _ _

private theorem step_left (K L : NC (k := k)) {a b t : ℕ} {i i' j m : ℤ}
    (hi : -((a + 1 : ℕ) : ℤ) = i) (hi' : -(a : ℤ) = i') (hj : -(b : ℤ) = j)
    (h : i' + j = m) (ht : a + b = t) :
    ((K.extend E).d i i' ▷ (L.extend E).X j) ≫ extendedSummand K L i' j m h =
      ((degree K hi).hom ⊗ₘ (degree L hj).hom) ≫ (K.d (a + 1) a ▷ L.X b) ≫
        ιTensorObj K L a b t ht ≫ (degree (K ⊗ L) (a := t) (by omega)).inv := by
  rw [summand_neg K L h hi' hj ht]
  simp only [whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc,
    extend_d K hi hi', Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem step_right (K L : NC (k := k)) {a b t : ℕ} {i j j' m : ℤ}
    (hi : -(a : ℤ) = i) (hj : -((b + 1 : ℕ) : ℤ) = j) (hj' : -(b : ℤ) = j')
    (h : i + j' = m) (ht : a + b = t) :
    ((K.extend E).X i ◁ (L.extend E).d j j') ≫ extendedSummand K L i j' m h =
      ((degree K hi).hom ⊗ₘ (degree L hj).hom) ≫ (K.X a ◁ L.d (b + 1) b) ≫
        ιTensorObj K L a b t ht ≫ (degree (K ⊗ L) (a := t) (by omega)).inv := by
  rw [summand_neg K L h hi hj' ht]
  simp only [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc,
    extend_d L hj hj', Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem extendedTensor_comm (K L : NC (k := k)) (n m : ℤ) (hn : n + 1 = m) :
    extendedTensorF K L n ≫ ((K ⊗ L).extend E).d n m =
      (K.extend E ⊗ L.extend E).d n m ≫ extendedTensorF K L m := by
  apply mapBifunctor.hom_ext
  intro i j hij
  change i + j = n at hij
  by_cases hi : i ≤ 0
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, -(a : ℤ) = i := ⟨i.natAbs, by omega⟩
    by_cases hj : j ≤ 0
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, -(b : ℤ) = j := ⟨j.natAbs, by omega⟩
      by_cases hn0 : a + b = 0
      · exact (zero_source (K ⊗ L) (by omega : 0 < m)).eq_of_tgt _ _
      obtain ⟨t, ht⟩ : ∃ t : ℕ, a + b = t + 1 := ⟨a + b - 1, by omega⟩
      have hnt : -((t + 1 : ℕ) : ℤ) = n := by omega
      have hmt : -(t : ℤ) = m := by omega
      change ιTensorObj _ _ i j n hij ≫ _ = ιTensorObj _ _ i j n hij ≫ _
      rw [inc_extended_assoc, summand_neg K L hij ha hb ht, extend_d (K ⊗ L) hnt hmt]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have hd : ιTensorObj K L a b (t + 1) ht ≫ (K ⊗ L).d (t + 1) t = _ :=
        ιTensorObj_comp_d_down_nat K L a b t ht
      rw [← Category.assoc (ιTensorObj K L a b (t + 1) ht), hd]
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          have hi' : (1 : ℤ) = i + 1 := by omega
          rw [ι_tensorObj_d'_assoc _ _ hij hi'.symm (q' := -(b : ℤ)) (by omega) hn]
          simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
            inc_extended]
          rw [step_right K L ha hb rfl _ (show 0 + b = t by omega)]
          have hzero : ∀ z (hz : 1 + z = m), extendedSummand K L 1 z m hz = 0 := by
            intro z hz; simp [extendedSummand]
          simp [hzero, ← ha, id_tensorHom, Category.assoc]
      | succ a =>
        cases b with
        | zero =>
          rw [ι_tensorObj_d'_assoc _ _ hij (p' := -(a : ℤ)) (q' := 1) (by omega) (by omega) hn]
          simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
            inc_extended]
          rw [step_left K L ha rfl hb _ (show a + 0 = t by omega)]
          have hzero : ∀ z (hz : z + 1 = m), extendedSummand K L z 1 m hz = 0 := by
            intro z hz; simp [extendedSummand]
          simp [hzero, tensorHom_id, Category.assoc]
        | succ b =>
          rw [ι_tensorObj_d'_assoc _ _ hij (p' := -(a : ℤ)) (q' := -(b : ℤ))
            (by omega) (by omega) hn]
          simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
            inc_extended]
          rw [step_left K L ha rfl hb _ (show a + (b + 1) = t by omega),
            step_right K L ha hb rfl _ (show (a + 1) + b = t by omega)]
          have hs : (i.negOnePow : ℤ) = (-1 : ℤ) ^ (a + 1) := by
            rw [← ha, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_one_sub_one, tensorHom_id, Category.assoc, Int.reduceNeg, id_tensorHom,
            Linear.smul_comp, Preadditive.comp_add, Linear.comp_smul, hs]
    · exact (zero_tensor_right (P := (K.extend E).X i)
        (zero_source L (by omega : 0 < j))).eq_of_src _ _
  · exact (zero_tensor_left (Q := (L.extend E).X j)
      (zero_source K (by omega : 0 < i))).eq_of_src _ _

private def extendedTensor (K L : NC (k := k)) : K.extend E ⊗ L.extend E ⟶ (K ⊗ L).extend E where
  f := extendedTensorF K L
  comm' := extendedTensor_comm K L

open ModuleMooreComplex

private def del (X : SimplicialObject (ModuleCat.{u} k)) {d n : ℕ} (h : d = n + 1)
    (i : Fin (d + 1)) : X.obj (op ⦋d⦌) ⟶ X.obj (op ⦋n⦌) :=
  eqToHom (by rw [h]) ≫ X.δ (Fin.cast (by omega) i)

private def faceTerm (X Y : SimplicialObject (ModuleCat.{u} k)) {p q n : ℕ}
    (h : p + q = n + 1) (s : Shuffle p q) (i : Fin (p + q + 1))
    (x : X.obj (op ⦋p⦌)) (y : Y.obj (op ⦋q⦌)) :
    TensorProduct k (X.obj (op ⦋n⦌)) (Y.obj (op ⦋n⦌)) :=
  ((X.map s.leftHom.op ≫ del X h i) x) ⊗ₜ[k] ((Y.map s.rightHom.op ≫ del Y h i) y)

private theorem left_face_zero (X Y : SimplicialObject (ModuleCat.{u} k)) {p q n : ℕ}
    (h : (p + 1) + q = n + 1) (t : Shuffle p q) (a : Fin (p + 2))
    (ha : Shuffle.leftBoundaryIndex t a ≠ 0) (x : normalizedSubmodule X (p + 1))
    (y : Y.obj (op ⦋q⦌)) : faceTerm X Y h (Shuffle.leftBoundaryShuffle t a)
      (Shuffle.leftBoundaryIndex t a) x.val y = 0 := by
  obtain rfl : n = p + q := by omega
  cases a using Fin.cases with
  | zero => exact (ha (Shuffle.leftBoundaryIndex_zero t)).elim
  | succ a =>
    simp only [faceTerm, del, leftBoundaryShuffle_left_map,
      ModuleCat.comp_apply, (mem_normalizedSubmodule X p x.val).mp x.property a,
      map_zero, TensorProduct.zero_tmul]

private theorem right_face_zero (X Y : SimplicialObject (ModuleCat.{u} k)) {p q n : ℕ}
    (h : p + (q + 1) = n + 1) (t : Shuffle p q) (b : Fin (q + 2))
    (hb : Shuffle.rightBoundaryIndex t b ≠ 0) (x : X.obj (op ⦋p⦌))
    (y : normalizedSubmodule Y (q + 1)) : faceTerm X Y h (Shuffle.rightBoundaryShuffle t b)
      (Shuffle.rightBoundaryIndex t b) x y.val = 0 := by
  obtain rfl : n = p + q := by omega
  cases b using Fin.cases with
  | zero => exact (hb (Shuffle.rightBoundaryIndex_zero t)).elim
  | succ b =>
    simp only [faceTerm, del, eqToHom_refl, Category.id_comp, rightBoundaryShuffle_right_map,
      ModuleCat.comp_apply, (mem_normalizedSubmodule Y q y.val).mp y.property b,
      map_zero, TensorProduct.tmul_zero]

private theorem shuffle_face_zero_pos (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (j : Fin (((p + 1) + (q + 1)) + 1)) (hj : j ≠ 0)
    (x : normalizedSubmodule X (p + 1)) (y : normalizedSubmodule Y (q + 1)) :
    ∑ s : Shuffle (p + 1) (q + 1), shuffleSignZ s •
      faceTerm X Y (p := p + 1) (q := q + 1) rfl s j x.val y.val = 0 := by
  classical
  let F := fun (s : Shuffle (p + 1) (q + 1)) (i : Fin (((p + 1) + (q + 1)) + 1)) ↦
    if i = j then faceTerm X Y (p := p + 1) (q := q + 1) rfl s i x.val y.val else 0
  have hm (z : Shuffle.MixedFace (p + 1) (q + 1)) :
      F z.partner.shuffle z.partner.faceIndex = F z.shuffle z.faceIndex := by
    dsimp only [F, Shuffle.MixedFace.partner_faceIndex]
    split_ifs
    · have he := congrArg (fun g ↦ ModuleCat.Hom.hom g (x.val ⊗ₜ[k] y.val))
        (mixedFace_tensor_map_eq X Y z)
      simp only [faceTerm, del, eqToHom_refl, Category.id_comp]
      exact he
    · rfl
  have H := (Shuffle.sum_boundary_eq_sum_nonmixedBoundaryFaces F hm).trans
    (Shuffle.sum_nonmixedBoundaryFaces_positive (fun s i ↦ shuffleSignZ s • F s i))
  have hL : ∀ a : Fin (p + 2) × Shuffle p (q + 1),
      F (Shuffle.leftBoundaryPair a).1 (Shuffle.leftBoundaryPair a).2 = 0 := by
    rintro ⟨a, t⟩
    dsimp only [F, Shuffle.leftBoundaryPair]
    split_ifs with ha
    · exact left_face_zero X Y (p := p) (q := q + 1) (n := (p + 1) + q) rfl t a
        (fun h ↦ hj (ha.symm.trans h)) x y.val
    · rfl
  have hR : ∀ b : Fin (q + 2) × Shuffle (p + 1) q,
      F (Shuffle.rightBoundaryPair b).1 (Shuffle.rightBoundaryPair b).2 = 0 := by
    rintro ⟨b, t⟩
    dsimp only [F, Shuffle.rightBoundaryPair]
    split_ifs with hb
    · exact right_face_zero X Y (p := p + 1) (q := q) (n := (p + 1) + q) rfl t b
        (fun h ↦ hj (hb.symm.trans h)) x.val y
    · rfl
  simp only [hL, hR, smul_zero, Finset.sum_const_zero, zero_add] at H
  simpa [Fintype.sum_prod_type, F, smul_ite] using H

private theorem signed_apply {V W : ModuleCat.{u} k} {I : Type*} [Fintype I]
    (e : I → ℤ) (g : I → (V ⟶ W)) (x : V) : (∑ s, e s • g s) x = ∑ s, e s • g s x := by
  change (∑ s, e s • g s).hom x = ∑ s, e s • (g s).hom x
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem shuffle_mem (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (x : normalizedSubmodule X p) (y : normalizedSubmodule Y q) :
    shuffleBidegree X Y p q (x.val ⊗ₜ[k] y.val) ∈ normalizedSubmodule (X ⊗ Y) (p + q) := by
  classical
  cases p with
  | zero =>
    cases q with
    | zero => exact Submodule.mem_top
    | succ q =>
      let d := 0 + q
      apply (mem_normalizedSubmodule (X ⊗ Y) d _).mpr
      intro j
      rw [shuffleBidegree_left_zero_eq_summand]
      simp only [shuffleSummand, Shuffle.leftUnitShuffle_sign, one_smul,
        Shuffle.leftUnitShuffle_rightHom]
      have hY := (mem_normalizedSubmodule Y q y.val).mp y.property
      have he : ∀ (q' : ℕ) (h : q = q') (j' : Fin (q' + 1)),
          Y.δ j'.succ (Y.map (eqToHom (by rw [h]) : ⦋q' + 1⦌ ⟶ ⦋q + 1⦌).op y.val) = 0 := by
        rintro _ rfl j'
        simpa using hY j'
      change (_ : X.obj (op ⦋d⦌)) ⊗ₜ[k]
        (Y.δ j.succ (Y.map (eqToHom (by simp [d]) : ⦋d + 1⦌ ⟶ ⦋q + 1⦌).op y.val)) = 0
      rw [he d (by simp [d]) j, TensorProduct.tmul_zero]
  | succ p =>
    cases q with
    | zero =>
      apply (mem_normalizedSubmodule (X ⊗ Y) p _).mpr
      intro j
      rw [shuffleBidegree_right_zero_eq_summand]
      simp only [shuffleSummand, Shuffle.rightUnitShuffle_sign, one_smul,
        Shuffle.rightUnitShuffle_leftHom, eqToHom_refl, op_id]
      change X.δ j.succ (X.map (𝟙 _) x.val) ⊗ₜ[k] (_ : Y.obj (op ⦋p⦌)) = 0
      rw [X.map_id, ModuleCat.id_apply, (mem_normalizedSubmodule X p x.val).mp x.property j,
        TensorProduct.zero_tmul]
    | succ q =>
      apply (mem_normalizedSubmodule (X ⊗ Y) ((p + 1) + q) _).mpr
      intro j
      rw [shuffleBidegree]
      simp only [shuffleSummand, signed_apply, map_sum, map_zsmul]
      exact shuffle_face_zero_pos X Y p q j.succ (Fin.succ_ne_zero _) x y

private abbrev moore (X : SimplicialObject (ModuleCat.{u} k)) :=
  (normalizedMooreComplex (ModuleCat.{u} k)).obj X

private def normalizedShuffle (X Y : SimplicialObject (ModuleCat.{u} k)) :
    moore X ⊗ moore Y ⟶ moore (X ⊗ Y) :=
  HomologicalComplex.tensorHom (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y) ≫
    alternatingMap X Y ≫ DoldKan.PInftyToNormalizedMooreComplex (X ⊗ Y)

private theorem projected_value (X : SimplicialObject (ModuleCat.{u} k)) (n : ℕ)
    (z : normalizedSubmodule X n) : ((inclusionOfMooreComplexMap X).f n)
      ((DoldKan.PInftyToNormalizedMooreComplex X).f n z.val) = z.val := by
  obtain ⟨x, hx⟩ := (LinearMap.mem_range.mp (by rw [inclusion_range]; exact z.property) :
    ∃ x, ((inclusionOfMooreComplexMap X).f n).hom x = z.val)
  rw [← hx]
  have h := (DoldKan.splitMonoInclusionOfMooreComplexMap X).id
  have hh := congrArg (fun f ↦ (f.f n).hom x) h
  exact congrArg ((inclusionOfMooreComplexMap X).f n).hom hh

private theorem normalizedShuffle_apply (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (x : (moore X).X p) (y : (moore Y).X q) :
    ((inclusionOfMooreComplexMap (X ⊗ Y)).f (p + q))
      ((normalizedShuffle X Y).f (p + q)
        (ιTensorObj (moore X) (moore Y) p q (p + q) rfl (x ⊗ₜ[k] y))) =
      shuffleBidegree X Y p q (((termEquiv X p x).val) ⊗ₜ[k] ((termEquiv Y q y).val)) := by
  simp only [normalizedShuffle, comp_f, ModuleCat.comp_apply, alternatingMap_f]
  have h := ιTensorObj_comp_shuffleComponent X Y p q (p + q) rfl
  have hh := congrArg (fun f ↦ f.hom ((termEquiv X p x).val ⊗ₜ[k] (termEquiv Y q y).val)) h
  simp only [eqToHom_refl, Category.comp_id, ModuleCat.comp_apply] at hh
  have hi := ι_tensorHom_apply (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y)
    p q (p + q) rfl x y
  erw [hi, hh]
  exact projected_value _ _ ⟨_, shuffle_mem X Y p q (termEquiv X p x) (termEquiv Y q y)⟩

private def wedgeMap (M : SimplicialDRModel A) :
    normalizedForms M 1 ⊗ normalizedForms M 1 ⟶ normalizedForms M 2 :=
  extendedTensor (moore (M.forms 1)) (moore (M.forms 1)) ≫
    extendMap (normalizedShuffle (M.forms 1) (M.forms 1) ≫
      (normalizedMooreComplex _).map (simplicialWedge M)) E

private theorem simplicial_shuffle [Algebra ℚ k] (M : SimplicialDRModel A) (p q : ℕ)
    (x : (M.forms 1).obj (op ⦋p⦌)) (y : (M.forms 1).obj (op ⦋q⦌)) :
    (M.termIso 2 (op ⦋p + q⦌)).hom ((simplicialWedge M).app _
      (shuffleBidegree (M.forms 1) (M.forms 1) p q (x ⊗ₜ[k] y))) =
      formWedgeShuffle M p q ((M.termIso 1 _).hom x) ((M.termIso 1 _).hom y) := by
  classical
  simp only [shuffleBidegree, shuffleSummand, signed_apply, map_sum, map_zsmul]
  unfold formWedgeShuffle
  apply Fintype.sum_equiv positions
  intro s
  have hsign : (shuffleSignZ s : k) = algebraMap ℚ k ((-1 : ℚ) ^
      MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.inversions (positions s)) := by
    rw [sign_positions]
    simp
  rw [← Int.cast_smul_eq_zsmul k, hsign]
  simp [simplicialWedge, formPull, termWedge, ModuleCat.MonoidalCategory.tensorHom_tmul,
    left_positions, right_positions]
  rfl

private theorem wedge_component (M : SimplicialDRModel A) (p q : ℕ) :
    ιTensorObj (normalizedForms M 1) (normalizedForms M 1) (-(p : ℤ)) (-(q : ℤ))
        (-((p + q : ℕ) : ℤ)) (by omega) ≫ (wedgeMap M).f _ ≫
        (degree (moore (M.forms 2)) (a := p + q) rfl).hom =
      ((degree (moore (M.forms 1)) (a := p) rfl).hom ⊗ₘ
        (degree (moore (M.forms 1)) (a := q) rfl).hom) ≫
      ιTensorObj _ _ p q (p + q) rfl ≫ (normalizedShuffle (M.forms 1) (M.forms 1)).f _ ≫
        ((normalizedMooreComplex _).map (simplicialWedge M)).f _ := by
  let X := M.forms 1
  let F := normalizedShuffle X X ≫ (normalizedMooreComplex _).map (simplicialWedge M)
  have he := extendMap_f F E (i := p + q) (i' := -((p + q : ℕ) : ℤ)) (by simp [E])
  change ιTensorObj ((moore X).extend E) ((moore X).extend E) _ _ _ _ ≫
    (extendedTensorF (moore X) (moore X) _ ≫ (extendMap F E).f _) ≫ _ = _
  rw [he, Category.assoc, inc_extended_assoc,
    summand_neg _ _ _ (a := p) (b := q) rfl rfl rfl]
  simp [degree, Category.assoc, F, X]

/-- Assemble the literal signed polynomial/simplex wedge coefficients into their native cochain map.
-/
def normalized_native_form_wedge (k : Type u) [CommRing k] [Algebra ℚ k]
    (Q : AlgebraReplacementFunctor k) (D : AffineDRSystem Q) (A : SAlg k) :
    NormalizedFormWedge (D.forms A) where
  map := wedgeMap (D.forms A)
  normalized p q z w := by
    let M := D.forms A
    let X := M.forms 1
    let Y := M.forms 2
    let a := (degree (moore X) (a := p) rfl).hom z
    let b := (degree (moore X) (a := q) rfl).hom w
    change (M.termIso 2 _).hom (((inclusionOfMooreComplexMap Y).f (p + q))
      ((ιTensorObj (normalizedForms M 1) (normalizedForms M 1) _ _ _ _ ≫
        (wedgeMap M).f _ ≫ (degree (moore Y) (a := p + q) rfl).hom).hom (z ⊗ₜ[k] w))) = _
    rw [wedge_component]
    change (M.termIso 2 _).hom (termEquiv Y (p + q)
      (((normalizedMooreComplex _).map (simplicialWedge M)).f (p + q)
        ((normalizedShuffle X X).f _
          (ιTensorObj (moore X) (moore X) p q _ rfl (a ⊗ₜ[k] b))))).val = _
    rw [termEquiv_map_value (X ⊗ X)]
    change (M.termIso 2 _).hom ((simplicialWedge M).app _
      (((inclusionOfMooreComplexMap (X ⊗ X)).f _)
        ((normalizedShuffle X X).f _ (ιTensorObj (moore X) (moore X) p q _ rfl (a ⊗ₜ[k] b))))) = _
    rw [normalizedShuffle_apply]
    exact simplicial_shuffle M p q (termEquiv X p a).val (termEquiv X q b).val

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
