/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.LefschetzDecomposition
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Deligne's Lefschetz splitting criterion

`MathlibExt.CategoryTheory.LefschetzDecompositionWanted.deligne_lefschetz_decomposition`
splits a bounded object with a hard Lefschetz degree-two morphism into shifted
cohomology objects. The outer Lefschetz isomorphism splits the two extremal
truncation triangles, leaving a smaller interval on which to apply induction.

## References

* P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites
  spectrales*, Publ. Math. IHÉS 35 (1968), 107–126, Theorem 1.5.
* M. A. A. de Cataldo and L. Migliorini, *Hodge-theoretic aspects of the
  Decomposition Theorem*, §2.2.
-/

namespace MathlibExt.CategoryTheory.LefschetzDecompositionWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Triangulated
open _root_.MathlibExt.CategoryTheory.LefschetzDecomposition
open Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (j : ℤ), (shiftFunctor C j).Additive] [Pretriangulated C]
  [IsTriangulated C]

private noncomputable def pureIso (t : TStructure C) (X : C) (j : ℤ)
    [t.IsLE X j] [t.IsGE X j] :
    (cohomologyFunctor t j).obj X⟦-j⟧ ≅ X := by
  letI := t.isLE_shift X j j 0 (by omega)
  letI := t.isGE_shift X j j 0 (by omega)
  let a := (t.truncLEι 0).app (X⟦j⟧)
  let b := (t.truncGEπ 0).app ((t.truncLE 0).obj (X⟦j⟧))
  let e : (cohomologyFunctor t j).obj X ≅ X⟦j⟧ :=
    (asIso b).symm ≪≫ asIso a
  exact (shiftFunctor C (-j)).mapIso e ≪≫
    (shiftFunctorCompIsoId C j (-j) (by omega)).app X

private theorem isIso_of_slice_map (t : TStructure C) {X Y : C}
    [t.IsLE X 0] [t.IsGE X 0] [t.IsLE Y 0] [t.IsGE Y 0]
    (f : X ⟶ Y) (hf : IsIso ((t.truncGELE 0 0).map f)) : IsIso f := by
  let : IsIso ((t.truncGE 0).map ((t.truncLE 0).map f)) := hf
  have : IsIso ((t.truncLE 0).map f) :=
    IsIso.of_isIso_fac_right ((t.truncGEπ 0).naturality ((t.truncLE 0).map f))
  exact IsIso.of_isIso_fac_left ((t.truncLEι 0).naturality f).symm

private theorem isIso_cohomology_map₁ (t : TStructure C) (T : Triangle C)
    (hT : T ∈ distTriang C) (j : ℤ) (h : t.IsGE T.obj₃ (j + 1)) :
    IsIso ((cohomologyFunctor t j).map T.mor₁) := by
  let := h
  let U := (shiftFunctor (Triangle C) j).obj T
  have hU : U ∈ distTriang C := T.shift_distinguished hT j
  have h₃ : t.IsGE U.obj₃ 1 := t.isGE_shift T.obj₃ (j + 1) j 1 rfl
  have := t.isIso₁_truncLE_map_of_isGE U hU 0 1 rfl h₃
  let F := t.truncLE 0
  have : IsIso (j.negOnePow • F.map (T.mor₁⟦j⟧')) := by
    rw [← F.map_units_smul]
    exact ‹IsIso ((t.truncLE 0).map U.mor₁)›
  have : IsIso (F.map (T.mor₁⟦j⟧')) := by
    simpa only [Preadditive.smul_iso_hom, asIso_hom, inv_smul_smul] using
      (inferInstance : IsIso ((j.negOnePow⁻¹ • asIso (j.negOnePow • F.map (T.mor₁⟦j⟧'))).hom))
  change IsIso ((t.truncGE 0).map (F.map (T.mor₁⟦j⟧')))
  infer_instance

private theorem isIso_cohomology_map₂ (t : TStructure C) (T : Triangle C)
    (hT : T ∈ distTriang C) (j : ℤ) (h : t.IsLE T.obj₁ (j - 1)) :
    IsIso ((cohomologyFunctor t j).map T.mor₂) := by
  let := h
  let U := (shiftFunctor (Triangle C) j).obj T
  have hU : U ∈ distTriang C := T.shift_distinguished hT j
  have h₁ : t.IsLE U.obj₁ (-1) := t.isLE_shift T.obj₁ (j - 1) j (-1) (by omega)
  have := t.isIso₂_truncGE_map_of_isLE U hU (-1) 0 (by omega) h₁
  let F := t.truncGE 0
  have : IsIso (j.negOnePow • F.map (T.mor₂⟦j⟧')) := by
    rw [← F.map_units_smul]
    exact ‹IsIso ((t.truncGE 0).map U.mor₂)›
  have : IsIso (F.map (T.mor₂⟦j⟧')) := by
    simpa only [Preadditive.smul_iso_hom, asIso_hom, inv_smul_smul] using
      (inferInstance : IsIso ((j.negOnePow⁻¹ • asIso (j.negOnePow • F.map (T.mor₂⟦j⟧'))).hom))
  have h' : IsIso ((t.truncLEGE 0 0).map (T.mor₂⟦j⟧')) := by
    change IsIso ((t.truncLE 0).map (F.map (T.mor₂⟦j⟧')))
    infer_instance
  let e := t.truncGELEIsoLEGE 0 0
  let e' := e.app (T.obj₂⟦j⟧) ≪≫ asIso ((t.truncLEGE 0 0).map (T.mor₂⟦j⟧')) ≪≫
    (e.app (T.obj₃⟦j⟧)).symm
  change IsIso ((t.truncGELE 0 0).map (T.mor₂⟦j⟧'))
  rw [← NatIso.naturality_2 e (T.mor₂⟦j⟧')]
  exact (inferInstance : IsIso e'.hom)

omit [IsTriangulated C] in
private theorem cohomology_zero_outside (t : TStructure C) (X : C) (a b j : ℤ)
    [t.IsGE X a] [t.IsLE X b] (hj : j < a ∨ b < j) :
    IsZero ((cohomologyFunctor t j).obj X) := by
  let := t.isGE_shift X a j (a - j) (by omega)
  let := t.isLE_shift X b j (b - j) (by omega)
  change IsZero ((t.truncGE 0).obj ((t.truncLE 0).obj (X⟦j⟧)))
  rcases hj with hj | hj
  · let := t.isGE_of_ge (X⟦j⟧) 1 (a - j) (by omega)
    exact (t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 rfl _)
  · let : t.IsLE ((t.truncLE 0).obj (X⟦j⟧)) (b - j) := inferInstance
    let := t.isLE_of_le ((t.truncLE 0).obj (X⟦j⟧)) (b - j) (-1) (by omega)
    exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by omega) _

private noncomputable def biprodInsertIso (f : ℤ → C) (s : Finset ℤ) (a : ℤ) (ha : a ∉ s) :
    f a ⊞ biproduct (fun i : s ↦ f i) ≅ biproduct (fun i : (insert a s : Finset ℤ) ↦ f i) := by
  let g : Option s → C
    | none => f a
    | some i => f i
  let e : f a ⊞ biproduct (fun i : s ↦ f i) ≅ biproduct g :=
    { hom := biproduct.lift (fun i ↦ match i with
        | none => biprod.fst
        | some j => biprod.snd ≫ biproduct.π _ j)
      inv := biprod.lift (biproduct.π g none) (biproduct.lift fun j ↦ biproduct.π g (some j))
      hom_inv_id := by
        apply biprod.hom_ext
        · simp
        · apply biproduct.hom_ext
          intro j
          simp
      inv_hom_id := by
        apply biproduct.hom_ext
        intro i
        cases i with
        | none =>
          simp only [Category.assoc, biproduct.lift_π, Category.id_comp]
          exact biprod.lift_fst (X := f a) _ _
        | some j => simp }
  let k := Finset.subtypeInsertEquivOption ha
  exact e ≪≫ biproduct.whiskerEquiv (f := g) (g := fun i : (insert a s : Finset ℤ) ↦ f i)
    k.symm (fun i ↦ by cases i <;> exact Iso.refl _)

private theorem split_interval (t : TStructure C) (n : ℕ) (K : C)
    (hlo : t.IsGE K (-(n : ℤ))) (hhi : t.IsLE K (n : ℤ))
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ n →
      ∃ f : K⟦-i⟧ ⟶ K⟦i⟧, IsIso ((t.truncGELE 0 0).map f)) :
    Nonempty (K ≅ biproduct
      (fun j : Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ (cohomologyFunctor t j).obj K⟦-(j : ℤ)⟧)) := by
  induction n generalizing K with
  | zero =>
    simp only [Nat.cast_zero, neg_zero] at hlo hhi ⊢
    let I := Finset.Icc (0 : ℤ) 0
    let : Unique (↑I) :=
      { default := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
        uniq := fun j ↦
          let hj := Finset.mem_Icc.mp j.property
          Subtype.ext (le_antisymm hj.2 hj.1) }
    let F (j : I) := (cohomologyFunctor t j).obj K⟦-(j : ℤ)⟧
    change Nonempty (K ≅ biproduct F)
    exact ⟨(pureIso t K 0).symm ≪≫ (biproductUniqueIso F).symm⟩
  | succ n ih =>
    let r : ℤ := (n : ℤ) + 1
    have hr : 0 < r := by dsimp [r]; omega
    have hlo' : t.IsGE K (-r) := hlo
    have hhi' : t.IsLE K r := hhi
    let T := (t.triangleLEGE (-r) (-(n : ℤ)) (by dsimp [r]; omega)).obj K
    have hT : T ∈ distTriang C := t.triangleLEGE_distinguished _ _ _ _
    let L := T.obj₁
    let B := T.obj₃
    let U := (t.triangleLEGE (n : ℤ) r rfl).obj B
    have hU : U ∈ distTriang C := t.triangleLEGE_distinguished _ _ _ _
    let M := U.obj₁
    let R := U.obj₃
    let a : L ⟶ K := T.mor₁
    let b : K ⟶ B := T.mor₂
    let c : M ⟶ B := U.mor₁
    let d : B ⟶ R := U.mor₂
    have hLlo : t.IsGE L (-r) := by change t.IsGE ((t.truncLE (-r)).obj K) (-r); infer_instance
    have hLhi : t.IsLE L (-r) := by change t.IsLE ((t.truncLE (-r)).obj K) (-r); infer_instance
    have hBlo : t.IsGE B (-(n : ℤ)) := by
      change t.IsGE ((t.truncGE (-(n : ℤ))).obj K) (-(n : ℤ))
      infer_instance
    have hBhi : t.IsLE B r := by change t.IsLE ((t.truncGE (-(n : ℤ))).obj K) r; infer_instance
    have hRlo : t.IsGE R r := by change t.IsGE ((t.truncGE r).obj B) r; infer_instance
    have hRhi : t.IsLE R r := by change t.IsLE ((t.truncGE r).obj B) r; infer_instance
    have hMlo : t.IsGE M (-(n : ℤ)) := by
      change t.IsGE ((t.truncLE (n : ℤ)).obj B) (-(n : ℤ))
      infer_instance
    have hMhi : t.IsLE M (n : ℤ) := by
      change t.IsLE ((t.truncLE (n : ℤ)).obj B) (n : ℤ)
      infer_instance
    have hLlo₀ := t.isGE_shift L (-r) (-r) 0 (by omega)
    have hLhi₀ := t.isLE_shift L (-r) (-r) 0 (by omega)
    have hRlo₀ := t.isGE_shift R r r 0 (by omega)
    have hRhi₀ := t.isLE_shift R r r 0 (by omega)
    have ha : IsIso ((cohomologyFunctor t (-r)).map a) :=
      isIso_cohomology_map₁ t T hT (-r) (t.isGE_of_ge B _ (-(n : ℤ)) (by dsimp [r]; omega))
    have hb (j : ℤ) (hj : -(n : ℤ) ≤ j) : IsIso ((cohomologyFunctor t j).map b) :=
      isIso_cohomology_map₂ t T hT j (t.isLE_of_le L (-r) _ (by dsimp [r]; omega))
    have hc (j : ℤ) (hj : j ≤ n) : IsIso ((cohomologyFunctor t j).map c) :=
      isIso_cohomology_map₁ t U hU j (t.isGE_of_ge R _ r (by dsimp [r]; omega))
    have hd : IsIso ((cohomologyFunctor t r).map d) :=
      isIso_cohomology_map₂ t U hU r (t.isLE_of_le M (n : ℤ) _ (by dsimp [r]; omega))
    obtain ⟨f, hf⟩ := h r hr.le le_rfl
    let G := t.truncGELE 0 0
    -- The two shifted endpoints lie in the heart, where the slice detects isomorphisms.
    let w := a⟦-r⟧' ≫ f ≫ b⟦r⟧' ≫ d⟦r⟧'
    have hwG : IsIso (G.map w) := by
      have : IsIso (G.map (a⟦-r⟧')) := ha
      have : IsIso (G.map (b⟦r⟧')) := hb r (by dsimp [r]; omega)
      have : IsIso (G.map (d⟦r⟧')) := hd
      dsimp only [w]
      simp only [Functor.map_comp]
      infer_instance
    have hw : IsIso w := isIso_of_slice_map t w hwG
    have haMono : Mono a :=
      (shiftFunctor C (-r)).mono_of_mono_map (mono_of_mono _ (f ≫ b⟦r⟧' ≫ d⟦r⟧'))
    have hdEpi : Epi d := (shiftFunctor C r).epi_of_epi_map (epi_of_epi_fac
      (show (a⟦-r⟧' ≫ f ≫ b⟦r⟧') ≫ d⟦r⟧' = w by simp [w]))
    obtain ⟨eL, -, hbSplit⟩ :=
      exists_iso_binaryBiproduct_of_distTriang T hT (T.mor₃_eq_zero_of_mono₁ hT haMono)
    obtain ⟨eR, hcSplit, -⟩ :=
      exists_iso_binaryBiproduct_of_distTriang U hU (U.mor₃_eq_zero_of_epi₂ hU hdEpi)
    let sB : B ⟶ K := biprod.inr ≫ eL.inv
    let pB : B ⟶ M := eR.hom ≫ biprod.fst
    have hsB : sB ≫ b = 𝟙 B := by
      change (biprod.inr ≫ eL.inv) ≫ T.mor₂ = 𝟙 _
      rw [hbSplit, Category.assoc, eL.inv_hom_id_assoc, biprod.inr_snd]
    have hpB : c ≫ pB = 𝟙 M := by
      change U.mor₁ ≫ eR.hom ≫ biprod.fst = 𝟙 _
      rw [← Category.assoc, hcSplit, biprod.inl_fst]
    let s : M ⟶ K := c ≫ sB
    let p : K ⟶ M := b ≫ pB
    have hMid (j : ℤ) (hj₁ : -(n : ℤ) ≤ j) (hj₂ : j ≤ n) :
        IsIso ((cohomologyFunctor t j).map s) ∧ IsIso ((cohomologyFunctor t j).map p) := by
      let F := cohomologyFunctor t j
      have := hb j hj₁
      have := hc j hj₂
      have : IsIso (F.map sB) := IsIso.of_isIso_fac_right (by rw [← F.map_comp, hsB, F.map_id])
      have : IsIso (F.map pB) := IsIso.of_isIso_fac_left (by rw [← F.map_comp, hpB, F.map_id])
      change IsIso (F.map (c ≫ sB)) ∧ IsIso (F.map (b ≫ pB))
      simp only [F.map_comp]
      exact ⟨inferInstance, inferInstance⟩
    -- Compose each Lefschetz map with the inclusion and projection of the middle summand.
    have hM (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ n) :
        ∃ f : M⟦-i⟧ ⟶ M⟦i⟧, IsIso (G.map f) := by
      obtain ⟨f, hf⟩ := h i hi (by dsimp [r]; omega)
      have : IsIso (G.map (s⟦-i⟧')) := (hMid (-i) (by omega) (by omega)).1
      have : IsIso (G.map (p⟦i⟧')) := (hMid i (by omega) hi').2
      refine ⟨s⟦-i⟧' ≫ f ≫ p⟦i⟧', ?_⟩
      simp only [Functor.map_comp]
      infer_instance
    obtain ⟨eM⟩ := ih M hMlo hMhi hM
    let F (j : ℤ) := (cohomologyFunctor t j).obj K⟦-j⟧
    let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
    have ea : L ≅ F (-r) := (pureIso t L (-r)).symm ≪≫
      (shiftFunctor C (-(-r))).mapIso (asIso ((cohomologyFunctor t (-r)).map a))
    have ed : R ≅ F r := by
      have := hb r (by dsimp [r]; omega)
      exact (pureIso t R r).symm ≪≫ (shiftFunctor C (-r)).mapIso
        ((asIso ((cohomologyFunctor t r).map d)).symm ≪≫
          (asIso ((cohomologyFunctor t r).map b)).symm)
    have em : M ≅ biproduct (fun j : I ↦ F j) := by
      refine eM ≪≫ biproduct.mapIso (fun j ↦ ?_)
      have hj := Finset.mem_Icc.mp j.property
      have := (hMid j hj.1 hj.2).1
      exact (shiftFunctor C (-(j : ℤ))).mapIso (asIso ((cohomologyFunctor t j).map s))
    have hrI : r ∉ I := by simp [I, r]
    have hnrI : -r ∉ insert r I := by
      simp only [Finset.mem_insert, I, Finset.mem_Icc, not_or]
      dsimp [r]
      omega
    have hI : insert (-r) (insert r I) = Finset.Icc (-r) r := by
      ext j
      simp only [Finset.mem_insert, I, Finset.mem_Icc]
      dsimp [r]
      omega
    have e : K ≅ biproduct (fun j : (insert (-r) (insert r I) : Finset ℤ) ↦ F j) :=
      eL ≪≫ biprod.mapIso ea (eR ≪≫ biprod.mapIso em ed ≪≫
        biprod.braiding _ _ ≪≫ biprodInsertIso F I r hrI) ≪≫
        biprodInsertIso F (insert r I) (-r) hnrI
    rw [hI] at e
    exact ⟨e⟩

/-- Deligne's Lefschetz criterion: a bounded object with a hard Lefschetz
degree-two morphism admits a finite decomposition into its cohomology
objects shifted by their negative degrees.
Source: Deligne (1968), Theorem 1.5; de Cataldo–Migliorini, §2.2. -/
public theorem deligne_lefschetz_decomposition
    (t : TStructure C) (K : C) (η : K ⟶ K⟦(2 : ℤ)⟧)
    (hK : t.bounded K) (hη : HasHardLefschetz t η) :
    ∃ degrees : Finset ℤ,
      (∀ j : ℤ, j ∉ degrees →
        IsZero ((cohomologyFunctor t j).obj K)) ∧
      Nonempty (K ≅ biproduct
        (fun j : degrees ↦ (cohomologyFunctor t (j : ℤ)).obj K⟦-(j : ℤ)⟧))
    := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK
  let n := max a.natAbs b.natAbs
  have hn₁ : -(n : ℤ) ≤ a := by
    have h : (a.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_max_left a.natAbs b.natAbs
    omega
  have hn₂ : b ≤ (n : ℤ) := by
    have h : (b.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_max_right a.natAbs b.natAbs
    omega
  have hlo := t.isGE_of_ge K (-(n : ℤ)) a hn₁
  have hhi := t.isLE_of_le K b (n : ℤ) hn₂
  refine ⟨Finset.Icc (-(n : ℤ)) (n : ℤ), ?_, split_interval t n K hlo hhi ?_⟩
  · intro j hj
    exact cohomology_zero_outside t K (-(n : ℤ)) (n : ℤ) j (by
      simp only [Finset.mem_Icc] at hj
      omega)
  · intro i hi _
    lift i to ℕ using hi
    exact ⟨(lefschetzPower η i)⟦-(i : ℤ)⟧' ≫
      (shiftFunctorAdd' C (2 * (i : ℤ)) (-(i : ℤ)) (i : ℤ) (by omega)).inv.app K, hη i⟩

end MathlibExt.CategoryTheory.LefschetzDecompositionWanted
