/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeligneCubicalModels
import MathlibExt.AlgebraicGeometry.SheafTensorSections

/-!
# The section Koszul complex with a unit coordinate

Only insertion at the distinguished index can be nonzero. Its unsigned map is the
inverse left unitor at the appropriate position in the ordered tensor product. Thus
subsets not containing the index pair with subsets containing it, and the inverses of
the signed insertion maps give a contracting homotopy.

Sources: The Stacks Project, [Tag 0621](https://stacks.math.columbia.edu/tag/0621),
§15.29, Lemmas 15.29.5–6 (the Koszul homotopy). The construction here uses the subset and
sign conventions of `MathlibExt.AlgebraicGeometry.DeligneSymbolModels`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.DeligneCubicalModels

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries RelativeDeterminantPairings DeligneSymbolModels
open MathlibExt.AlgebraicGeometry.DeligneCubicalModels CanonicalKoszulDeterminants
open NativeTensorComparisons
open scoped TensorProduct

variable {X : Scheme.{0}} {m : ℕ}

private abbrev foldLine (L : Fin m → X.Modules) (xs : List (Fin m)) :=
  xs.foldr (fun i M ↦ AlgebraicLineBundleFamilies.moduleTensor X (L i) M) (structureModule X)

private def unitAt {M : X.Modules} (h : M = structureModule X) (U : X.Opens) : Γ(M, U) := by
  rw [h]
  exact (1 : Γ(X, U))

private lemma restrict_unitAt {M : X.Modules} (h : M = structureModule X) (U : X.Opens) :
    M.val.map (homOfLE (le_top : U ≤ ⊤)).op (unitAt h ⊤) = unitAt h U := by
  subst M
  change (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (1 : Γ(X, ⊤)) = 1
  exact map_one _

private lemma restrict_unit (L : Fin m → X.Modules) (j : Fin m)
    (h : L j = structureModule X) (U : X.Opens) :
    (L j).val.map (homOfLE (le_top : U ≤ ⊤)).op (unitSections L j h j) = unitAt h U := by
  apply Eq.trans _ (restrict_unitAt h U)
  congr 1
  simp [unitSections, unitAt]

private lemma unitUnitor {M : X.Modules} (h : M = structureModule X) (A : X.Modules) :
    ∃ f : A ≅ AlgebraicLineBundleFamilies.moduleTensor X M A,
      ∀ (U : X.Opens) (a : Γ(A, U)), f.hom.app U a =
        MetrizedFibrePowerModels.tensorSectionAt M A U (unitAt h U) a := by
  subst M
  refine ⟨(tensorLeftUnit X A).symm, fun U a ↦ ?_⟩
  apply_fun (tensorLeftUnit X A).hom.app U using
    (ConcreteCategory.bijective_of_isIso ((tensorLeftUnit X A).hom.app U)).injective
  change ((tensorLeftUnit X A).inv ≫ (tensorLeftUnit X A).hom).app U a = _
  rw [Iso.inv_hom_id]
  let F := (LineBundleTaskContracts.forgetModules X).obj A
  let ε := (moduleAdjunction X).counit
  have hn := unit_naturality_apply X (λ_ F).hom (op U) ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] a)
  have ht := congrArg (fun q : F ⟶ F ↦ q.app' (op U) a)
    ((moduleAdjunction X).right_triangle_components A)
  have hl : (λ_ F).hom.app' (op U) ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] a) = a := by
    change (1 : Γ(X, U)) • a = a
    exact one_smul _ _
  rw [hl] at hn
  exact ht.symm.trans (congrArg (fun y ↦ (ε.app A).app U y) hn.symm)

private lemma filter_sort_insert (t : Finset (Fin m)) (j : Fin m) (hj : j ∉ t) :
    ((insert j t).sort (· ≤ ·)).filter (· != j) = t.sort (· ≤ ·) := by
  let l := (insert j t).sort (· ≤ ·)
  have he : (l.filter (· != j)).toFinset = t := by
    ext a
    by_cases ha : a = j <;> simp_all [l]
  exact (((List.toFinset_sort (· ≤ ·) (((insert j t).sort_nodup _).filter (· != j))).2
    (((insert j t).pairwise_sort _).filter _)).symm).trans (congrArg (Finset.sort · (· ≤ ·)) he)

private def InsertsUnits (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (ys xs : List (Fin m)) : Prop :=
  ∃ f : foldLine L ys ≅ foldLine L xs,
    ∀ (U : X.Opens) (e v : ∀ i, Γ(L i, U)), v j = unitAt h U →
      (∀ i, i ≠ j → v i = e i) → f.hom.app U (sectionTensor L U e ys) = sectionTensor L U v xs

private lemma listUnit (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (xs : List (Fin m)) : InsertsUnits L j h (xs.filter (· != j)) xs := by
  induction xs with
  | nil => exact ⟨Iso.refl _, by intros; rfl⟩
  | cons i xs ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases hij : i = j
    · subst i
      rw [show (j :: xs).filter (· != j) = xs.filter (· != j) by simp]
      obtain ⟨g, hg⟩ := unitUnitor h (foldLine L xs)
      refine ⟨f ≪≫ g, fun U e v hv he ↦ ?_⟩
      change g.hom.app U (f.hom.app U _) = _
      rw [hf U e v hv he, hg, ← hv]
      rfl
    · rw [show (i :: xs).filter (· != j) = i :: xs.filter (· != j) by simp [hij]]
      refine ⟨NativeTensorComparisons.tensorIso (Iso.refl (L i)) f, fun U e v hv he ↦ ?_⟩
      exact (SheafTensorSections.tensorMap_tensorSection X _ _ U (𝟙 (L i)) f.hom (e i) _).trans
        (congrArg₂ (MetrizedFibrePowerModels.tensorSectionAt _ _ U) (he i hij).symm
          (hf U e v hv he))

private lemma unitEdge_exists (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t : Finset (Fin m)) (hj : j ∉ t) :
    ∃ f : subsetTensor L t ≅ subsetTensor L (insert j t),
      ∀ (U : X.Opens) (e : ∀ i, Γ(L i, U)), f.hom.app U (subsetSection L U e t) =
        subsetSection L U (fun i ↦ if i = j then (L i).val.map (homOfLE (le_top : U ≤ ⊤)).op
          (unitSections L j h i) else e i) (insert j t) := by
  have H := listUnit L j h ((insert j t).sort (· ≤ ·))
  rw [filter_sort_insert t j hj] at H
  obtain ⟨f, hf⟩ := H
  refine ⟨f, fun U e ↦ hf U e _ ?_ ?_⟩
  · simpa using restrict_unit L j h U
  · intro i hi
    simp [hi]

private lemma zero_tensor (L : Fin m → X.Modules) (U : X.Opens) (v : ∀ i, Γ(L i, U))
    (k : Fin m) (hk : v k = 0) (xs : List (Fin m)) (hm : k ∈ xs) :
    sectionTensor L U v xs = 0 := by
  induction xs with
  | nil => simp at hm
  | cons i xs ih =>
    change SheafTensorSections.tensorSection X (L i) _ U (v i) (sectionTensor L U v xs) = 0
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [hk, SheafTensorSections.tensorSection_zero_left]
    · rw [ih hmem, SheafTensorSections.tensorSection_zero_right]

section Pairs

-- Each lower face is matched with the face obtained by adjoining `j`. The
-- two arrows on a matched pair are inverse, including the orientation sign.
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
variable (F : Finset (Fin m) → C) (j : Fin m)
variable (E : ∀ t : Finset (Fin m), j ∉ t → (F t ≅ F (insert j t)))

private abbrev family (i : ℤ) (t : GradedSubsets m i) := F t.val

private lemma degree_insert {t : Finset (Fin m)} {j : Fin m} (hj : j ∉ t) :
    subsetDegree (insert j t) = subsetDegree t + 1 := by
  simp only [subsetDegree, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
  omega

private def up (i k : ℤ) : biproduct (family F i) ⟶ biproduct (family F k) :=
  biproduct.desc fun t ↦ if H : j ∉ t.val ∧ subsetDegree (insert j t.val) = k then
    (E t.val H.1).hom ≫ biproduct.ι (family F k) ⟨_, H.2⟩ else 0

private lemma inc_up {i k : ℤ} (t : Finset (Fin m)) (ht : subsetDegree t = i)
    (hj : j ∉ t) (hk : subsetDegree (insert j t) = k) :
    biproduct.ι (family F i) ⟨t, ht⟩ ≫ up F j E i k =
      (E t hj).hom ≫ biproduct.ι (family F k) ⟨_, hk⟩ := by
  simp [up, hj, hk]

private lemma inc_up_zero {i k : ℤ} (t : GradedSubsets m i)
    (H : ¬ (j ∉ t.val ∧ subsetDegree (insert j t.val) = k)) :
    biproduct.ι (family F i) t ≫ up F j E i k = 0 := by simp [up, H]

private def pairedComplex : CochainComplex C ℤ where
  X i := biproduct (family F i)
  d := up F j E
  shape i k h := by
    apply biproduct.hom_ext'
    intro t
    rw [comp_zero]
    apply inc_up_zero
    rintro ⟨hj, hk⟩
    exact h (by change i + 1 = k; rw [← t.property, ← degree_insert hj, hk])
  d_comp_d' i k l _ _ := by
    apply biproduct.hom_ext'
    intro t
    rw [comp_zero, ← Category.assoc]
    by_cases H : j ∉ t.val ∧ subsetDegree (insert j t.val) = k
    · rw [inc_up F j E t.val t.property H.1 H.2, Category.assoc,
        inc_up_zero F j E _ (by simp), comp_zero]
    · rw [inc_up_zero F j E t H, zero_comp]

private lemma subset_cases {P : Finset (Fin m) → Prop}
    (lo : ∀ t, j ∉ t → P t) (hi : ∀ t, j ∉ t → P (insert j t)) (t) : P t := by
  by_cases h : j ∈ t
  · simpa [Finset.insert_erase h] using hi (t.erase j) (Finset.notMem_erase _ _)
  · exact lo t h

-- Specify the reverse row on the two halves of the matching. Uniqueness of
-- the lower endpoint avoids identifying distinct dependent tensor products.
private lemma reverseRow (k : ℤ) (u : Finset (Fin m)) :
    ∃ r : F u ⟶ biproduct (family F k), (j ∉ u → r = 0) ∧
      ∀ t (hj : j ∉ t) (hu : insert j t = u) (ht : subsetDegree t = k),
        eqToHom (congrArg F hu) ≫ r = (E t hj).inv ≫ biproduct.ι (family F k) ⟨t, ht⟩ := by
  apply subset_cases j _ _ u
  · intro t hj
    refine ⟨0, fun _ ↦ rfl, ?_⟩
    intro s _ he
    exact (hj (he ▸ Finset.mem_insert_self j s)).elim
  · intro s hs
    by_cases hd : subsetDegree s = k
    · refine ⟨(E s hs).inv ≫ biproduct.ι (family F k) ⟨s, hd⟩, by simp, ?_⟩
      intro t ht he _
      have hts : t = s := by
        simpa [Finset.erase_insert ht, Finset.erase_insert hs] using congrArg (·.erase j) he
      subst t
      simp
    · refine ⟨0, by simp, ?_⟩
      intro t ht he hk
      have hts : t = s := by
        simpa [Finset.erase_insert ht, Finset.erase_insert hs] using congrArg (·.erase j) he
      exact (hd (hts ▸ hk)).elim

private def down (i k : ℤ) : biproduct (family F i) ⟶ biproduct (family F k) :=
  biproduct.desc fun u ↦ (reverseRow F j E k u.val).choose

private lemma inc_down_zero {i k : ℤ} (t : GradedSubsets m i) (hj : j ∉ t.val) :
    biproduct.ι (family F i) t ≫ down F j E i k = 0 := by
  rw [down, biproduct.ι_desc]
  exact (reverseRow F j E k t.val).choose_spec.1 hj

private lemma inc_down {i k : ℤ} (t : Finset (Fin m)) (hj : j ∉ t)
    (hi : subsetDegree (insert j t) = i) (hk : subsetDegree t = k) :
    biproduct.ι (family F i) ⟨insert j t, hi⟩ ≫ down F j E i k =
      (E t hj).inv ≫ biproduct.ι (family F k) ⟨t, hk⟩ := by
  rw [down, biproduct.ι_desc]
  simpa using (reverseRow F j E k (insert j t)).choose_spec.2 t hj rfl hk

end Pairs

section PairsAdditive

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
variable (F : Finset (Fin m) → C) (j : Fin m)
variable (E : ∀ t : Finset (Fin m), j ∉ t → (F t ≅ F (insert j t)))

private lemma contraction (i : ℤ) :
    down F j E i (i-1) ≫ up F j E (i-1) i + up F j E i (i+1) ≫ down F j E (i+1) i = 𝟙 _ := by
  apply biproduct.hom_ext'
  rintro ⟨u, hu⟩
  revert hu
  apply subset_cases j _ _ u
  · intro t hj ht
    have hd : subsetDegree (insert j t) = i+1 := (degree_insert hj).trans (by rw [ht])
    simp only [Preadditive.comp_add, Category.comp_id, ← Category.assoc]
    rw [inc_down_zero F j E _ hj, zero_comp, zero_add, inc_up F j E t ht hj hd,
      Category.assoc, inc_down F j E t hj hd ht, Iso.hom_inv_id_assoc]
  · intro t hj ht
    have hd : subsetDegree t = i-1 := by rw [degree_insert hj] at ht; omega
    simp only [Preadditive.comp_add, Category.comp_id, ← Category.assoc]
    rw [inc_up_zero F j E _ (by simp), zero_comp, add_zero, inc_down F j E t hj ht hd,
      Category.assoc, inc_up F j E t hd hj ht, Iso.inv_hom_id_assoc]

omit [HasFiniteBiproducts C] in
private lemma exact_of_contract {S : ShortComplex C} [S.HasHomology]
    (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂) (h : r ≫ S.f + S.g ≫ s = 𝟙 _) : S.Exact := by
  rw [S.exact_iff_iCycles_pOpcycles_zero]
  calc
    S.iCycles ≫ S.pOpcycles = S.iCycles ≫ (r ≫ S.f + S.g ≫ s) ≫ S.pOpcycles := by
      rw [h, Category.id_comp]
    _ = 0 := by simp [Category.assoc, ← Category.assoc S.iCycles S.g]

private lemma pairedExact (i : ℤ) [((pairedComplex F j E).sc i).HasHomology] :
    ((pairedComplex F j E).sc i).Exact := by
  have hp : (ComplexShape.up ℤ).prev i = i - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change i-1+1 = i; omega)
  have hn : (ComplexShape.up ℤ).next i = i + 1 := (ComplexShape.up ℤ).next_eq' rfl
  have := ShortComplex.hasHomology_of_iso ((pairedComplex F j E).isoSc' (i-1) i (i+1) hp hn)
  change (pairedComplex F j E).ExactAt i
  apply ((pairedComplex F j E).exactAt_iff' (i-1) i (i+1) hp hn).2
  exact exact_of_contract (down F j E i (i-1)) (down F j E (i+1) i) (contraction F j E i)

end PairsAdditive

private def signedEdge (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t : Finset (Fin m)) (hj : j ∉ t) : subsetTensor L t ≅ subsetTensor L (insert j t) :=
  ((-1 : ℤˣ) ^ (t.filter (· < j)).card) • (unitEdge_exists L j h t hj).choose

private def insertMap (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t : Finset (Fin m)) (k : Fin m) (hk : k ∉ t) :
    subsetTensor L t ⟶ subsetTensor L (insert k t) :=
  if he : j = k then he ▸ (unitEdge_exists L j h t (he.symm ▸ hk)).choose.hom else 0

private lemma insertMap_pure (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t : Finset (Fin m)) (k : Fin m) (hk : k ∉ t) (U : X.Opens) (e : ∀ i, Γ(L i, U)) :
    (insertMap L j h t k hk).app U (subsetSection L U e t) =
      subsetSection L U (fun i ↦ if i = k then (L i).val.map (homOfLE (le_top : U ≤ ⊤)).op
        (unitSections L j h i) else e i) (insert k t) := by
  by_cases he : j = k
  · subst k
    simpa [insertMap] using (unitEdge_exists L j h t hk).choose_spec U e
  · rw [insertMap, dite_eq_right he]
    change 0 = sectionTensor L U _ _
    apply Eq.symm
    refine zero_tensor L U _ k ?_ _ (by simp)
    have hz : unitSections L j h k = 0 := by simp [unitSections, Ne.symm he]
    rw [ite_eq_left rfl, hz]
    exact ((L k).val.map (homOfLE (le_top : U ≤ ⊤)).op).hom.map_zero

private local instance : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts

private def pairedTerms (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X) :
    KoszulSubsetTerms L where
  cochain := pairedComplex (subsetTensor L) j (signedEdge L j h)
  terms _ := Iso.refl _

private lemma block_formula (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t u : Finset (Fin m)) : (pairedTerms L j h).block t u =
      biproduct.ι (family (subsetTensor L) (subsetDegree t)) ⟨t,rfl⟩ ≫
      up (subsetTensor L) j (signedEdge L j h) (subsetDegree t) (subsetDegree u) ≫
      biproduct.π (family (subsetTensor L) (subsetDegree u)) ⟨u,rfl⟩ := by
  simp [KoszulSubsetTerms.block, KoszulSubsetTerms.inclusion, KoszulSubsetTerms.projection,
    pairedTerms, pairedComplex]

private lemma block_zero (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t u : Finset (Fin m)) (hx : j ∉ t → insert j t ≠ u) : (pairedTerms L j h).block t u = 0 := by
  rw [block_formula, ← Category.assoc]
  by_cases H : j ∉ t ∧ subsetDegree (insert j t) = subsetDegree u
  · rw [inc_up _ _ _ t rfl H.1 H.2, Category.assoc, biproduct.ι_π_ne, comp_zero]
    exact fun he ↦ hx H.1 (congrArg Subtype.val he)
  · rw [inc_up_zero _ _ _ _ H, zero_comp]

private lemma block_insert (L : Fin m → X.Modules) (j : Fin m) (h : L j = structureModule X)
    (t : Finset (Fin m)) (k : Fin m) (hk : k ∉ t) :
    (pairedTerms L j h).block t (insert k t) =
      ((-1 : ℤ) ^ (t.filter (· < k)).card) • insertMap L j h t k hk := by
  by_cases hj : j = k
  · subst k
    rw [block_formula, ← Category.assoc, inc_up _ _ _ t rfl hk rfl, Category.assoc,
      biproduct.ι_π_self, Category.comp_id]
    simp [signedEdge, insertMap, Units.smul_def]
  · rw [block_zero, insertMap, dite_eq_right hj, smul_zero]
    intro hnot he
    exact hnot ((Finset.mem_insert.mp (he ▸ Finset.mem_insert_self j t)).resolve_left hj)

/-- Unit rigidity has a genuine full section Koszul source for every family of module sheaves
one of which is the structure sheaf, even when the others have no nonzero global sections. The
family of line bundles is a special case. -/
public def unitKoszul {X : Scheme.{0}} (m : ℕ) (L : Fin m → X.Modules)
    (j : Fin m) (h : L j = structureModule X) :
    FullSectionKoszul L (unitSections L j h) where
  toKoszulSubsetTerms := pairedTerms L j h
  insertion := insertMap L j h
  insertion_normalized := insertMap_pure L j h
  differential_insert := block_insert L j h
  differential_other t u hu := block_zero L j h t u (hu j)
  acyclic i := pairedExact (subsetTensor L) j (signedEdge L j h) i

end WantedExt.AlgebraicGeometry.DeligneCubicalModels
