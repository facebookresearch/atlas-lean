/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import MathlibExt.Algebra.Homology.CochainComplex.ShortExactConnectingMap
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lifting maps of cohomology sequences

Splitting the differentials realizes a map of graded cohomology objects by a cochain
map. Equality on cohomology gives the homotopy needed for a strict lift of a square
of connecting maps.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {K : Type} [Field K] {A B : CochainComplex (ModuleCat.{0} K) ℤ}

/-- For integer cochain complexes of vector spaces over a field, every family of
linear maps on cohomology is induced by a cochain map. This uses the homology
projection and inclusion from `Splitting.ofProjectiveImagesAndHomology`. -/
theorem exists_map_of_homology (u : ∀ i, A.homology i ⟶ B.homology i) :
    ∃ f : A ⟶ B, ∀ i, homologyMap f i = u i := by
  let s := Splitting.ofProjectiveImagesAndHomology A (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  let t := Splitting.ofProjectiveImagesAndHomology B (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  let g : homologyZeroComplex A ⟶ homologyZeroComplex B :=
    (zeroDifferentialFunctor (C := ModuleCat.{0} K) (.up ℤ)).map u
  refine ⟨s.homologyProjection ≫ g ≫ t.homologyInclusion, fun i ↦ ?_⟩
  have e := s.homologyInclusion_comp_map_comp_projection t
    (s.homologyProjection ≫ g ≫ t.homologyInclusion)
  rw [Category.assoc, Category.assoc, t.homologyInclusion_homologyProjection, Category.comp_id,
    ← Category.assoc, s.homologyInclusion_homologyProjection, Category.id_comp] at e
  exact congrArg (fun f ↦ f.f i) e.symm

/-- Two maps of integer cochain complexes over a field inducing the same map
in each cohomological degree are homotopic, by the homotopies to the homology
projectors of `Splitting.ofProjectiveImagesAndHomology`. -/
theorem homotopy_of_homology_eq (f g : A ⟶ B)
    (h : ∀ i, homologyMap f i = homologyMap g i) : Nonempty (Homotopy f g) := by
  let s := Splitting.ofProjectiveImagesAndHomology A (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  let t := Splitting.ofProjectiveImagesAndHomology B (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have aux (k : A ⟶ B) : Homotopy k
      (s.homologyProjection ≫ homologyZeroComplexMap k ≫ t.homologyInclusion) := by
    rw [← s.homologyInclusion_comp_map_comp_projection t k]
    let H := s.homotopyIdHomologyProjectionInclusion.compRight k
    let G := t.homotopyIdHomologyProjectionInclusion.compLeft
      ((s.homologyProjection ≫ s.homologyInclusion) ≫ k)
    exact (Homotopy.ofEq (Category.id_comp k).symm) |>.trans H |>.trans
      (.ofEq (Category.comp_id _).symm) |>.trans G |>.trans (.ofEq (by simp only [Category.assoc]))
  have he : homologyZeroComplexMap f = homologyZeroComplexMap g := by
    ext i : 1
    exact h i
  exact ⟨(aux f).trans ((Homotopy.ofEq (by rw [he])).trans (aux g).symm)⟩

open Category Preadditive

-- Descend to the image of the first projection before lifting. An arbitrary extension
-- to the whole quotient might no longer land in the kernel of the second projection.
private theorem factor_middle {P Q : ShortComplex (ModuleCat.{0} K)}
    (hP : P.Exact) (hQ : Q.Exact) (d : P.X₂ ⟶ Q.X₂)
    (hf : P.f ≫ d = 0) (hg : d ≫ Q.g = 0) :
    ∃ l : P.X₃ ⟶ Q.X₁, P.g ≫ l ≫ Q.f = d := by
  have hm := hP.mono_fromOpcycles
  have hi : Module.Injective K Q.X₁ := Module.injective_of_isSemisimpleRing K _
  have hJ : Injective Q.X₁ := Module.injective_object_of_injective_module K Q.X₁
  have hz : P.descOpcycles d hf ≫ Q.g = 0 := by
    rw [← cancel_epi P.pOpcycles, ← assoc, P.p_descOpcycles, hg, comp_zero]
  let k := hQ.liftFromProjective _ hz
  refine ⟨Injective.factorThru k P.fromOpcycles, ?_⟩
  rw [← P.p_fromOpcycles, assoc, Injective.comp_factorThru_assoc,
    hQ.liftFromProjective_comp, P.p_descOpcycles]

variable {S T : ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ)}
  (hS : S.ShortExact) (hT : T.ShortExact)
  (a : S.X₁ ⟶ T.X₁) (c : S.X₃ ⟶ T.X₃)

include hS hT in
private theorem correct_middle (b : S.X₂ ⟶ T.X₂)
    (hf : S.f ≫ b = a ≫ T.f) (hg : b ≫ T.g = S.g ≫ c)
    (v : ∀ i, S.X₂.homology i ⟶ T.X₂.homology i)
    (h₁ : ∀ i, homologyMap S.f i ≫ v i = homologyMap a i ≫ homologyMap T.f i)
    (h₂ : ∀ i, v i ≫ homologyMap T.g i = homologyMap S.g i ≫ homologyMap c i) :
    ∃ b' : S.X₂ ⟶ T.X₂, S.f ≫ b' = a ≫ T.f ∧ b' ≫ T.g = S.g ≫ c ∧
      ∀ i, homologyMap b' i = v i := by
  have H (i : ℤ) := factor_middle (hS.homology_exact₂ i) (hT.homology_exact₂ i)
    (v i - homologyMap b i)
    (by dsimp only
        rw [comp_sub, h₁, ← homologyMap_comp, ← homologyMap_comp, hf, sub_self])
    (by dsimp only
        rw [sub_comp, h₂, ← homologyMap_comp, ← homologyMap_comp, hg, sub_self])
  choose l hl using H
  obtain ⟨k, hk⟩ := exists_map_of_homology (A := S.X₃) (B := T.X₁) l
  refine ⟨b + S.g ≫ k ≫ T.f, ?_, ?_, fun i ↦ ?_⟩
  · rw [comp_add, hf, S.zero_assoc, zero_comp, add_zero]
  · rw [add_comp, hg, assoc, assoc, T.zero, comp_zero, comp_zero, add_zero]
  · rw [homologyMap_add, homologyMap_comp, homologyMap_comp, hk]
    exact (congrArg (homologyMap b i + ·) (hl i)).trans (add_sub_cancel _ _)

-- In cochain convention the shifted differential contributes the minus sign.
private theorem shift_homotopy_components
    (u v : A ⟶ B⟦(1 : ℤ)⟧) (H : Homotopy u v) :
    ∃ h : ∀ i, A.X i ⟶ B.X i, ∀ i,
      u.f i = A.d i (i + 1) ≫ h (i + 1) - h i ≫ B.d i (i + 1) +
        (show A.X i ⟶ B.X (i + 1) from v.f i) := by
  have aux (i : ℤ) : ∃ f : A.X i ⟶ B.X i, ∀ j : ℤ, ∀ _e : j + 1 = i,
      HEq f (H.hom i j) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, j + 1 = i := ⟨i - 1, by omega⟩
    refine ⟨H.hom (j + 1) j, fun k hk ↦ ?_⟩
    obtain rfl : k = j := by omega
    rfl
  choose h hh using aux
  refine ⟨h, fun i ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, j + 1 = i := ⟨i - 1, by omega⟩
  have eh (k : ℤ) : h (k + 1) = H.hom (k + 1) k := eq_of_heq (hh _ k rfl)
  rw [eh, eh, H.comm, dNext_eq _ (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), shiftFunctor_obj_d',
    Int.negOnePow_one, Units.neg_smul, one_smul, comp_neg, sub_eq_add_neg]

private theorem connecting_homotopy
    (s : ∀ i, (S.map (eval _ _ i)).Splitting) (t : ∀ i, (T.map (eval _ _ i)).Splitting)
    (hδ : ∀ i : ℤ, hS.δ i (i + 1) rfl ≫ homologyMap a (i + 1) =
      homologyMap c i ≫ hT.δ i (i + 1) rfl) :
    Nonempty (Homotopy (c ≫ homOfDegreewiseSplit T t)
      (homOfDegreewiseSplit S s ≫ a⟦(1 : ℤ)⟧')) := by
  apply homotopy_of_homology_eq
  intro i
  have e := (hδ i).symm
  rw [hS.δ_eq_shiftMap_homOfDegreewiseSplit s, hT.δ_eq_shiftMap_homOfDegreewiseSplit t] at e
  let F := homologyFunctor (ModuleCat.{0} K) (.up ℤ) 0
  have he : F.shiftMap (c ≫ homOfDegreewiseSplit T t) i (i + 1) (by omega) =
      F.shiftMap (homOfDegreewiseSplit S s ≫ a⟦(1 : ℤ)⟧') i (i + 1) (by omega) := by
    rw [Functor.shiftMap_comp', Functor.shiftMap_comp]
    exact e
  unfold Functor.shiftMap at he
  rw [cancel_mono] at he
  exact he

set_option backward.isDefEq.respectTransparency false

private theorem section_d (s : ∀ i, (S.map (eval _ _ i)).Splitting) (i : ℤ) :
    (s i).s ≫ S.X₂.d i (i + 1) =
      ((show S.X₃.X i ⟶ S.X₂.X i from (s i).s) ≫ S.X₂.d i (i + 1) ≫ (s (i + 1)).r) ≫ S.f.f (i + 1) +
        S.X₃.d i (i + 1) ≫ (show S.X₃.X (i + 1) ⟶ S.X₂.X (i + 1) from (s (i + 1)).s) := by
  have hr := (s (i + 1)).r_f
  have hs := (s i).s_g
  dsimp at hr hs
  erw [assoc, assoc, hr, comp_sub, comp_id, comp_sub, ← S.g.comm_assoc,
    ← assoc (s i).s (S.g.f i), hs, id_comp, sub_add_cancel]

private theorem lift_middle
    (s : ∀ i, (S.map (eval _ _ i)).Splitting) (t : ∀ i, (T.map (eval _ _ i)).Splitting)
    (H : Homotopy (c ≫ homOfDegreewiseSplit T t)
      (homOfDegreewiseSplit S s ≫ a⟦(1 : ℤ)⟧')) :
    ∃ b : S.X₂ ⟶ T.X₂, S.f ≫ b = a ≫ T.f ∧ b ≫ T.g = S.g ≫ c := by
  obtain ⟨h, hh⟩ := shift_homotopy_components _ _ H
  let b (i : ℤ) : S.X₂.X i ⟶ T.X₂.X i :=
    (show S.X₂.X i ⟶ S.X₁.X i from (s i).r) ≫ a.f i ≫ T.f.f i +
      S.g.f i ≫ (h i ≫ T.f.f i + c.f i ≫ (show T.X₃.X i ⟶ T.X₂.X i from (t i).s))
  have hz (U : ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ)) (i : ℤ) :
      U.f.f i ≫ U.g.f i = 0 := congrArg (fun f ↦ f.f i) U.zero
  have hf (i : ℤ) : S.f.f i ≫ b i = a.f i ≫ T.f.f i := by
    have e := (s i).f_r
    dsimp at e
    dsimp only [b]
    rw [comp_add, ← assoc, e, id_comp, ← assoc, hz, zero_comp, add_zero]
  have hs (i : ℤ) : (s i).s ≫ b i = h i ≫ T.f.f i +
      c.f i ≫ (show T.X₃.X i ⟶ T.X₂.X i from (t i).s) := by
    have e := (s i).s_g
    dsimp at e
    dsimp only [b]
    erw [comp_add, ← assoc, (s i).s_r, zero_comp, ← assoc, e, id_comp, zero_add]
  have hg (i : ℤ) : b i ≫ T.g.f i = S.g.f i ≫ c.f i := by
    have e := (t i).s_g
    dsimp at e
    simp only [b, add_comp, assoc, hz, e, comp_id, comp_zero, zero_add]
  have hb (i : ℤ) : b i ≫ T.X₂.d i (i + 1) = S.X₂.d i (i + 1) ≫ b (i + 1) := by
    have hf' : S.f.f i ≫ b i ≫ T.X₂.d i (i + 1) =
        S.f.f i ≫ S.X₂.d i (i + 1) ≫ b (i + 1) := by
      rw [← assoc, hf, assoc, T.f.comm, ← assoc, a.comm, assoc,
        S.f.comm_assoc, hf]
    have hs' : (s i).s ≫ b i ≫ T.X₂.d i (i + 1) =
        (s i).s ≫ S.X₂.d i (i + 1) ≫ b (i + 1) := by
      have e := hh i
      simp only [comp_f, homOfDegreewiseSplit_f, cocycleOfDegreewiseSplit,
        HomComplex.Cocycle.mk_coe, HomComplex.Cochain.mk_v, shiftFunctor_map_f'] at e
      conv_rhs =>
        rw [← assoc, section_d s, add_comp, assoc, hf, assoc _ _ (b _), hs, comp_add]
      conv_lhs =>
        rw [← assoc, hs, add_comp, assoc, T.f.comm, assoc, section_d t, comp_add,
          ← assoc (c.f i), e, add_comp, sub_comp, ← assoc (c.f i), c.comm]
      simp only [assoc]
      abel
    have hi := (s i).id
    dsimp at hi
    have aux (w : S.X₂.X i ⟶ T.X₂.X (i + 1)) :
        w = (show S.X₂.X i ⟶ S.X₁.X i from (s i).r) ≫ S.f.f i ≫ w + S.g.f i ≫ (s i).s ≫ w := by
      rw [← assoc, ← assoc, ← add_comp, hi, id_comp]
    exact (aux _).trans (by rw [hf', hs']; exact (aux _).symm)
  exact ⟨CochainComplex.ofHom b hb,
    by ext i : 1; exact hf i, by ext i : 1; exact hg i⟩

include hS hT in
/-- For two short exact sequences of integer cochain complexes of vector spaces over
a field, suppose the outer cochain isomorphisms commute on cohomology with the
connecting maps in every degree. Every family of middle cohomology maps commuting
with the inclusion and quotient squares lifts to a strict middle cochain isomorphism
commuting with the given outer maps. -/
theorem lift_homology_sequence (e : S.X₁ ≅ T.X₁) (g : S.X₃ ≅ T.X₃)
    (v : ∀ i, S.X₂.homology i ⟶ T.X₂.homology i)
    (h₁ : ∀ i, homologyMap S.f i ≫ v i = homologyMap e.hom i ≫ homologyMap T.f i)
    (h₂ : ∀ i, v i ≫ homologyMap T.g i = homologyMap S.g i ≫ homologyMap g.hom i)
    (hδ : ∀ i : ℤ, hS.δ i (i + 1) rfl ≫ homologyMap e.hom (i + 1) =
      homologyMap g.hom i ≫ hT.δ i (i + 1) rfl) :
    ∃ b : S.X₂ ≅ T.X₂, S.f ≫ b.hom = e.hom ≫ T.f ∧ b.hom ≫ T.g = S.g ≫ g.hom ∧
      ∀ i, homologyMap b.hom i = v i := by
  let s i := ((shortExact_iff_degreewise_shortExact S).mp hS i).splittingOfProjective
  let t i := ((shortExact_iff_degreewise_shortExact T).mp hT i).splittingOfProjective
  obtain ⟨H⟩ := connecting_homotopy hS hT e.hom g.hom s t hδ
  obtain ⟨b, hf, hg⟩ := lift_middle e.hom g.hom s t H
  obtain ⟨b', hf', hg', hv⟩ := correct_middle hS hT e.hom g.hom b hf hg v h₁ h₂
  let w : S ⟶ T := ⟨e.hom, b', g.hom, hf'.symm, hg'⟩
  have : IsIso b' := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' w hS hT
    e.isIso_hom g.isIso_hom
  exact ⟨asIso b', hf', hg', hv⟩

end CochainComplex
