/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Morphisms from an acyclic object to a K-injective complex

Let `I` be a K-injective complex of an abelian category, `G` an object with
`Extᵏ(G, Hⁿ(I)) = 0` for all `n` and all `k ≥ 1`, and assume that every object is a quotient of an
object with this property. Then `Hom(G, -)` commutes with the cohomology of `I`: a morphism
`G ⟶ Iⁿ` that is locally a boundary is a boundary (`exists_comp_d_eq`), and, if the terms of `I`
are injective, every morphism `G ⟶ Hⁿ(I)` lifts to the cocycles (`exists_lift_homology`). No
boundedness assumption is made on `I`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExt.AcyclicCovers

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (I : CochainComplex C ℤ)

/-- **Objects acyclic for the cohomology of a complex.** The objects `G` of an abelian category such
that `Extᵏ(G, Hⁿ(I)) = 0` for every `k ≥ 1` and every `n`. -/
@[expose] public def Acy : ObjectProperty C :=
  fun G => ∀ (n : ℤ) (k : ℕ), 1 ≤ k → ∀ x : Ext G (I.homology n) k, x = 0

variable {I}

lemma acy_kernel {K P : C} (hK : Acy I K) (hP : Acy I P) (π : P ⟶ K) [Epi π] :
    Acy I (kernel π) := by
  intro n k hk x
  let S : ShortComplex C := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
      mono_f := inferInstanceAs (Mono (kernel.ι π))
      epi_g := inferInstanceAs (Epi π) }
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS _ x (add_comm 1 k)
    (hK n (k + 1) (by omega) _)
  rw [← hy, hP n k hk y, Ext.comp_zero]

lemma exists_extend {K P : C} (hK : Acy I K) (π : P ⟶ K) [Epi π] (n : ℤ)
    (c : kernel π ⟶ I.homology n) : ∃ g : P ⟶ I.homology n, kernel.ι π ≫ g = c := by
  let S : ShortComplex C := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
      mono_f := inferInstanceAs (Mono (kernel.ι π))
      epi_g := inferInstanceAs (Epi π) }
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS _ (Ext.mk₀ c) (add_zero 1)
    (hK n 1 le_rfl _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  exact ⟨g, (Ext.mk₀_bijective _ _).1 hy⟩

variable (I) in
-- A morphism from an acyclic object to `Iⁿ` that is locally a boundary.
structure Stage (n : ℤ) where
  K : C
  hK : Acy I K
  φ : K ⟶ I.X n
  hφ : φ ≫ I.pOpcycles n = 0

variable (hI : ∀ A : C, ∃ (P : C) (π : P ⟶ A), Epi π ∧ Acy I P)

lemma comp_d_eq_zero {n m : ℤ} (s : Stage I n) : s.φ ≫ I.d n m = 0 := by
  rw [← I.p_fromOpcycles, ← Category.assoc, s.hφ, zero_comp]

omit [HasExt.{w} C] in
lemma exists_lift {n m : ℤ} (hm : m + 1 = n) {A : C} (φ : A ⟶ I.X n)
    (hφ : φ ≫ I.pOpcycles n = 0) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (y : A' ⟶ I.X m), π ≫ φ = y ≫ I.d m n := by
  have h1 : (ShortComplex.mk (I.d m n) (I.pOpcycles n) (I.d_pOpcycles m n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (I.opcyclesIsCokernel m n (by simp [← hm]))
  exact h1.exact_up_to_refinements φ hφ

include hI in
lemma exists_next {n m : ℤ} (hm : m + 1 = n) (s : Stage I n) :
    ∃ (P : C) (π : P ⟶ s.K) (y : P ⟶ I.X m), Epi π ∧ Acy I P ∧ y ≫ I.d m n = π ≫ s.φ ∧
      (kernel.ι π ≫ y) ≫ I.pOpcycles m = 0 := by
  obtain ⟨P, π, y, hπ, hP, hy⟩ : ∃ (P : C) (π : P ⟶ s.K) (y : P ⟶ I.X m), Epi π ∧ Acy I P ∧
      y ≫ I.d m n = π ≫ s.φ := by
    obtain ⟨A, a, ha, y₀, hy₀⟩ := exists_lift hm s.φ s.hφ
    obtain ⟨P, b, hb, hP⟩ := hI A
    exact ⟨P, b ≫ a, b ≫ y₀, epi_comp _ _, hP, by rw [Category.assoc, Category.assoc, hy₀]⟩
  have h0 : (kernel.ι π ≫ y) ≫ I.d m n = 0 := by
    rw [Category.assoc, hy, kernel.condition_assoc, zero_comp]
  let z : kernel π ⟶ I.cycles m := I.liftCycles (kernel.ι π ≫ y) n (by simp [← hm]) h0
  have hz : z ≫ I.iCycles m = kernel.ι π ≫ y := I.liftCycles_i _ _ _ _
  obtain ⟨g, hg⟩ := exists_extend s.hK π m (z ≫ I.homologyπ m)
  obtain ⟨P', ρ, g', hρ, hP', hg'⟩ : ∃ (P' : C) (ρ : P' ⟶ P) (g' : P' ⟶ I.cycles m), Epi ρ ∧
      Acy I P' ∧ ρ ≫ g = g' ≫ I.homologyπ m := by
    obtain ⟨A', a', ha', g₀, hg₀⟩ := surjective_up_to_refinements_of_epi (I.homologyπ m) g
    obtain ⟨P', b', hb', hP'⟩ := hI A'
    exact ⟨P', b' ≫ a', b' ≫ g₀, epi_comp _ _, hP', by rw [Category.assoc, Category.assoc, hg₀]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ρ ≫ π := ⟨_, rfl⟩
  refine ⟨P', σ, ρ ≫ y - g' ≫ I.iCycles m, hσ ▸ epi_comp _ _, hP', ?_, ?_⟩
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hy, I.iCycles_d, comp_zero, sub_zero,
      hσ, Category.assoc]
  · let t : kernel σ ⟶ kernel π := kernel.lift _ (kernel.ι σ ≫ ρ) (by
      rw [Category.assoc, ← hσ, kernel.condition])
    have ht : t ≫ kernel.ι π = kernel.ι σ ≫ ρ := kernel.lift_ι _ _ _
    have h1 : kernel.ι σ ≫ (ρ ≫ y - g' ≫ I.iCycles m) =
        (t ≫ z - kernel.ι σ ≫ g') ≫ I.iCycles m := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, hz, reassoc_of% ht,
        Category.assoc]
    have h2 : (t ≫ z - kernel.ι σ ≫ g') ≫ I.homologyπ m = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← hg, reassoc_of% ht, Category.assoc, ← hg',
        sub_self]
    rw [h1, Category.assoc, ← I.homology_π_ι, ← Category.assoc, h2, zero_comp]

section Construction

variable {n : ℤ}

-- The source of the next stage.
def nextP {m : ℤ} (hm : m + 1 = n) (s : Stage I n) : C := (exists_next hI hm s).choose

-- The covering of the source.
def nextπ {m : ℤ} (hm : m + 1 = n) (s : Stage I n) : nextP hI hm s ⟶ s.K :=
  (exists_next hI hm s).choose_spec.choose

-- The primitive on the covering.
def nexty {m : ℤ} (hm : m + 1 = n) (s : Stage I n) : nextP hI hm s ⟶ I.X m :=
  (exists_next hI hm s).choose_spec.choose_spec.choose

lemma next_spec {m : ℤ} (hm : m + 1 = n) (s : Stage I n) : Epi (nextπ hI hm s) ∧
    Acy I (nextP hI hm s) ∧ nexty hI hm s ≫ I.d m n = nextπ hI hm s ≫ s.φ ∧
      (kernel.ι (nextπ hI hm s) ≫ nexty hI hm s) ≫ I.pOpcycles m = 0 :=
  (exists_next hI hm s).choose_spec.choose_spec.choose_spec

-- The next stage.
def next {m : ℤ} (hm : m + 1 = n) (s : Stage I n) : Stage I m where
  K := kernel (nextπ hI hm s)
  hK := by
    have := (next_spec hI hm s).1
    exact acy_kernel s.hK (next_spec hI hm s).2.1 _
  φ := kernel.ι (nextπ hI hm s) ≫ nexty hI hm s
  hφ := (next_spec hI hm s).2.2.2

variable (s : Stage I n)

-- Transport of a stage along an equality of degrees.
def cast₀ {m : ℤ} (hm : n = m) : Stage I m where
  K := s.K
  hK := s.hK
  φ := s.φ ≫ (I.XIsoOfEq hm).hom
  hφ := by
    subst hm
    simp [s.hφ]

lemma hdeg (n : ℤ) (k : ℕ) : n - (k + 1 : ℕ) + 1 = n - k := by push_cast; ring

-- The sequence of stages.
def seq : ∀ k : ℕ, Stage I (n - k)
  | 0 => cast₀ s (by simp)
  | k + 1 => next hI (hdeg n k) (seq k)

-- The terms of the acyclic complex.
def cX : ℕ → C
  | 0 => s.K
  | k + 1 => nextP hI (hdeg n k) (seq hI s k)

-- The projection of a term to the source of its stage.
def cp : ∀ k, cX hI s (k + 1) ⟶ (seq hI s k).K := fun k => nextπ hI (hdeg n k) (seq hI s k)

-- The inclusion of the source of a stage in the previous term.
def ci : ∀ k, (seq hI s k).K ⟶ cX hI s k
  | 0 => 𝟙 s.K
  | k + 1 => kernel.ι (nextπ hI (hdeg n k) (seq hI s k))

lemma epi_cp (k : ℕ) : Epi (cp hI s k) := (next_spec hI (hdeg n k) (seq hI s k)).1

lemma mono_ci (k : ℕ) : Mono (ci hI s k) := by
  cases k with
  | zero => exact inferInstanceAs (Mono (𝟙 s.K))
  | succ k => exact inferInstanceAs (Mono (kernel.ι (nextπ hI (hdeg n k) (seq hI s k))))

lemma ci_cp (k : ℕ) : ci hI s (k + 1) ≫ cp hI s k = 0 :=
  kernel.condition (nextπ hI (hdeg n k) (seq hI s k))

-- The components of the morphism to `I`.
def cy : ∀ k : ℕ, cX hI s k ⟶ I.X (n - k)
  | 0 => (seq hI s 0).φ
  | k + 1 => nexty hI (hdeg n k) (seq hI s k)

lemma ci_cy (k : ℕ) : ci hI s k ≫ cy hI s k = (seq hI s k).φ := by
  cases k with
  | zero => exact Category.id_comp _
  | succ k => rfl

lemma cy_d (k : ℕ) (m : ℤ) (hm : n - (k + 1 : ℕ) + 1 = m) (hm' : n - k = m) :
    cy hI s (k + 1) ≫ I.d (n - (k + 1 : ℕ)) m =
      cp hI s k ≫ (seq hI s k).φ ≫ (I.XIsoOfEq hm').hom := by
  subst hm'
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact (next_spec hI hm (seq hI s k)).2.2.1

-- The acyclic complex, indexed by the natural numbers.
def cC : ChainComplex C ℕ :=
  ChainComplex.of (cX hI s) (fun k => cp hI s k ≫ ci hI s k) (fun k => by
    rw [Category.assoc, reassoc_of% (ci_cp hI s k), zero_comp, comp_zero])

lemma cC_d (k : ℕ) : (cC hI s).d (k + 1) k = cp hI s k ≫ ci hI s k :=
  ChainComplex.of_d (cX hI s) (fun k => cp hI s k ≫ ci hI s k) k

lemma cC_exactAt (k : ℕ) : (cC hI s).ExactAt k := by
  have h1 := epi_cp hI s k
  have h2 := mono_ci hI s k
  cases k with
  | zero =>
    have h3 : Epi ((cC hI s).d 1 0) := by
      rw [cC_d]
      have : Epi (ci hI s 0) := inferInstanceAs (Epi (𝟙 s.K))
      exact epi_comp (cp hI s 0) (ci hI s 0)
    rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)]
    have h4 : ((cC hI s).sc' 1 0 0).g = 0 := (cC hI s).shape 0 0 (by simp)
    exact (ShortComplex.exact_iff_epi _ h4).2 h3
  | succ k =>
    have h5 := epi_cp hI s (k + 1)
    have h6 := mono_ci hI s k
    rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
      ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    change A ⟶ cX hI s (k + 1) at x
    have h7 : x ≫ cp hI s k = 0 := by
      have h8 : x ≫ (cC hI s).d (k + 1) k = 0 := hx
      rw [cC_d] at h8
      rw [← cancel_mono (ci hI s k), Category.assoc, zero_comp]
      exact h8
    let l : A ⟶ (seq hI s (k + 1)).K := kernel.lift _ x h7
    have hl : l ≫ ci hI s (k + 1) = x := kernel.lift_ι _ _ _
    obtain ⟨A', π, hπ, y, hy⟩ := surjective_up_to_refinements_of_epi (cp hI s (k + 1)) l
    refine ⟨A', π, hπ, y, ?_⟩
    refine Eq.trans ?_ (congrArg (y ≫ ·) (cC_d hI s (k + 1))).symm
    change π ≫ x = y ≫ cp hI s (k + 1) ≫ ci hI s (k + 1)
    rw [← hl, reassoc_of% hy]

-- The acyclic complex.
def cK : CochainComplex C ℤ := (cC hI s).extend (ComplexShape.embeddingUpIntLE n)

lemma cK_acyclic : (cK hI s).Acyclic := by
  intro j
  by_cases h : ∃ k, (ComplexShape.embeddingUpIntLE n).f k = j
  · obtain ⟨k, hk⟩ := h
    exact ((cC hI s).extend_exactAt_iff (ComplexShape.embeddingUpIntLE n) hk).2 (cC_exactAt hI s k)
  · exact (cC hI s).extend_exactAt _ j fun k hk => h ⟨k, hk⟩

-- The identification of the terms of the acyclic complex.
def cKX (k : ℕ) : (cK hI s).X (n - k) ≅ cX hI s k :=
  (cC hI s).extendXIso (ComplexShape.embeddingUpIntLE n) (i := k) rfl

lemma cK_d (k : ℕ) (m : ℤ) (hm : n - k = m) : (cK hI s).d (n - (k + 1 : ℕ)) m =
    (cKX hI s (k + 1)).hom ≫ cp hI s k ≫ ci hI s k ≫ (cKX hI s k).inv ≫
      ((cK hI s).XIsoOfEq hm).hom := by
  subst hm
  have h1 := (cC hI s).extend_d_eq (ComplexShape.embeddingUpIntLE n) (i := k + 1) (j := k)
    (i' := n - (k + 1 : ℕ)) (j' := n - k) rfl rfl
  refine h1.trans ?_
  rw [cC_d]
  simp only [cKX, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

open Classical in
-- The morphism from the acyclic complex.
def cf (j : ℤ) : (cK hI s).X j ⟶ I.X j :=
  if h : ∃ k : ℕ, n - k = j then
    ((cK hI s).XIsoOfEq h.choose_spec).inv ≫ (cKX hI s _).hom ≫ cy hI s h.choose ≫
      (I.XIsoOfEq h.choose_spec).hom
  else 0

lemma cf_eq (k : ℕ) : cf hI s (n - k) = (cKX hI s k).hom ≫ cy hI s k := by
  have h : ∃ l : ℕ, n - l = n - k := ⟨k, rfl⟩
  have h1 : ∀ (l : ℕ) (hl : n - l = n - k), ((cK hI s).XIsoOfEq hl).inv ≫ (cKX hI s l).hom ≫
      cy hI s l ≫ (I.XIsoOfEq hl).hom = (cKX hI s k).hom ≫ cy hI s k := by
    intro l hl
    obtain rfl : l = k := by omega
    simp
  rw [cf, dite_eq_left h]
  exact h1 _ _

lemma cK_isZero (j : ℤ) (h : ∀ k : ℕ, n - k ≠ j) : IsZero ((cK hI s).X j) :=
  (cC hI s).isZero_extend_X _ j h

-- The morphism from the acyclic complex, as a morphism of complexes.
def cF : cK hI s ⟶ I where
  f := cf hI s
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases h : ∃ k : ℕ, n - k = i
    · obtain ⟨k, rfl⟩ := h
      cases k with
      | zero =>
        have h1 : IsZero ((cK hI s).X j) := cK_isZero hI s j fun k hk => by
          simp at hij'
          omega
        rw [h1.eq_of_tgt ((cK hI s).d _ j) 0, zero_comp, cf_eq, Category.assoc]
        have h2 : cy hI s 0 ≫ I.d (n - (0 : ℕ)) j = 0 := comp_d_eq_zero (seq hI s 0)
        rw [h2, comp_zero]
      | succ k =>
        have hj : n - k = j := by push_cast at hij'; omega
        subst hj
        rw [cf_eq, cf_eq, cK_d hI s k _ rfl, Category.assoc, cy_d hI s k _ (by push_cast; ring) rfl]
        simp only [Category.assoc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id,
          Iso.inv_hom_id_assoc, ci_cy]
    · exact (cK_isZero hI s i fun k hk => h ⟨k, hk⟩).eq_of_src _ _

end Construction

include hI in
/-- **Local boundaries are boundaries.** Let `I` be a K-injective complex of an abelian category and
`G` an object with `Extᵏ(G, Hⁿ(I)) = 0` for all `k ≥ 1` and all `n` (`Acy`). Assume that every
object is a quotient of an object with this property. If the composite of a morphism `φ : G ⟶ Iⁿ`
with the projection to the quotient of `Iⁿ` by the image of `Iⁿ⁻¹` is zero, then `φ` factors through
the differential `Iⁿ⁻¹ ⟶ Iⁿ`. -/
public theorem exists_comp_d_eq [I.IsKInjective] {G : C} (hG : Acy I G) {m n : ℤ} (hm : m + 1 = n)
    (φ : G ⟶ I.X n) (hφ : φ ≫ I.pOpcycles n = 0) : ∃ h : G ⟶ I.X m, h ≫ I.d m n = φ := by
  let s : Stage I n := { K := G, hK := hG, φ := φ, hφ := hφ }
  let H := CochainComplex.IsKInjective.homotopyZero (cF hI s) (cK_acyclic hI s)
  have h1 := H.comm (n - (0 : ℕ))
  have h2 : IsZero ((cK hI s).X (n - (0 : ℕ) + 1)) := cK_isZero hI s _ fun k hk => by
    simp at hk
    omega
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n - (0 : ℕ)) (n - (0 : ℕ) + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m (n - (0 : ℕ)) from by simp [hm]),
    h2.eq_of_tgt ((cK hI s).d _ _) 0, zero_comp, zero_add, HomologicalComplex.zero_f,
    add_zero] at h1
  have h3 : (cKX hI s 0).hom ≫ φ ≫ (I.XIsoOfEq (by simp)).hom =
      H.hom _ m ≫ I.d m (n - (0 : ℕ)) := (cf_eq hI s 0).symm.trans h1
  refine ⟨(cKX hI s 0).inv ≫ H.hom _ m, ?_⟩
  have h4 : φ ≫ (I.XIsoOfEq (show n = n - (0 : ℕ) by simp)).hom =
      ((cKX hI s 0).inv ≫ H.hom _ m) ≫ I.d m (n - (0 : ℕ)) := by
    rw [Category.assoc, ← h3, Iso.inv_hom_id_assoc]
    rfl
  rw [← cancel_mono (I.XIsoOfEq (show n = n - (0 : ℕ) by simp)).hom, h4, Category.assoc,
    HomologicalComplex.d_comp_XIsoOfEq_hom]
  rfl

include hI in
/-- **Lifting to cocycles.** Let `I` be a K-injective complex with injective terms of an abelian
category and `G` an object with `Extᵏ(G, Hⁿ(I)) = 0` for all `k ≥ 1` and all `n` (`Acy`). Assume
that every object is a quotient of an object with this property. Every morphism `G ⟶ Hⁿ(I)` lifts to
a morphism from `G` to the cocycles of `I` in degree `n`. -/
public theorem exists_lift_homology [I.IsKInjective] [∀ n, Injective (I.X n)] {G : C} (hG : Acy I G)
    (n : ℤ) (x : G ⟶ I.homology n) : ∃ z : G ⟶ I.cycles n, z ≫ I.homologyπ n = x := by
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = n := ⟨n - 1, by ring⟩
  obtain ⟨P, π, z₀, hπ, hP, hz₀⟩ : ∃ (P : C) (π : P ⟶ G) (z₀ : P ⟶ I.cycles n), Epi π ∧ Acy I P ∧
      π ≫ x = z₀ ≫ I.homologyπ n := by
    obtain ⟨A, a, ha, y₀, hy₀⟩ := surjective_up_to_refinements_of_epi (I.homologyπ n) x
    obtain ⟨P, b, hb, hP⟩ := hI A
    exact ⟨P, b ≫ a, b ≫ y₀, epi_comp _ _, hP, by rw [Category.assoc, Category.assoc, hy₀]⟩
  have h1 : (kernel.ι π ≫ z₀ ≫ I.iCycles n) ≫ I.pOpcycles n = 0 := by
    rw [Category.assoc, Category.assoc, ← I.homology_π_ι, ← reassoc_of% hz₀, kernel.condition_assoc,
      zero_comp]
  obtain ⟨h, hh⟩ := exists_comp_d_eq hI (acy_kernel hG hP π) hm _ h1
  let h' : P ⟶ I.X m := Injective.factorThru h (kernel.ι π)
  have hh' : kernel.ι π ≫ h' = h := Injective.comp_factorThru _ _
  have h2 : kernel.ι π ≫ (z₀ - h' ≫ I.toCycles m n) = 0 := by
    rw [← cancel_mono (I.iCycles n), zero_comp, Category.assoc, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc, I.toCycles_i, reassoc_of% hh', hh, sub_self]
  let z : G ⟶ I.cycles n := (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).desc
    (CokernelCofork.ofπ _ h2)
  have hz : π ≫ z = z₀ - h' ≫ I.toCycles m n :=
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).fac _ WalkingParallelPair.one
  refine ⟨z, ?_⟩
  rw [← cancel_epi π, ← Category.assoc, hz, Preadditive.sub_comp, Category.assoc,
    I.toCycles_comp_homologyπ, comp_zero, sub_zero, hz₀]

end

end MathlibExt.AcyclicCovers
