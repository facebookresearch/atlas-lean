/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SequentialProductHomology
public import MathlibExt.Algebra.Homology.ExactSequenceFour
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public meta import Mathlib.Tactic

/-!
# The Milnor short exact sequence from the original complex Roos sequence

Exact countable products identify the original homology Roos maps with the
stage-homology differences. The adjacent native homology exact sequences give
an exact four-arrow window. The existing cokernel/kernel extractor and the
canonical product charts then give the Milnor short exact sequence. Its readers
retain the original connecting map, product projections and limit legs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

attribute [local instance] complexCountableProductsForRoos

local notation "H" n => homologyFunctor C (.up ℤ) n

section NativeWindow

variable (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
  (s : ∀ (m : ℕ) (i : ℤ), (T.obj (Opposite.op m)).X i ⟶
    (T.obj (Opposite.op (m + 1))).X i)
  (hs : ∀ (m : ℕ) (i : ℤ),
    s m i ≫ (T.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)

local notation "hR" => sequentialComplexRoosShortExact T s hs

/-- The rotated native homology window centered on homology of the original complex limit. -/
def sequentialMilnorHomologyWindow (n : ℤ) : ComposableArrows C 4 :=
  ComposableArrows.mk₄ (homologyMap (sequentialDifference T) (n - 1))
    (hR.δ (n - 1) n (by change n - 1 + 1 = n; omega))
    (homologyMap (sequentialLimitToProduct T) n) (homologyMap (sequentialDifference T) n)

/-- The actual adjacent native homology sequences make the rotated window exact. -/
theorem sequentialMilnorHomologyWindow_exact (n : ℤ) :
    (sequentialMilnorHomologyWindow T s hs n).Exact := by
  exact ComposableArrows.exact_of_δ₀
    (hR.homology_exact₃ (n - 1) n (by change n - 1 + 1 = n; omega)).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀
      (hR.homology_exact₁ (n - 1) n (by change n - 1 + 1 = n; omega)).exact_toComposableArrows
      (hR.homology_exact₂ n).exact_toComposableArrows)

/-- The existing exact-window extractor uses the original homology maps. -/
def sequentialMilnorRawShortComplex (n : ℤ) : ShortComplex C :=
  ComposableArrows.exactSequenceFourShortComplex (sequentialMilnorHomologyWindow T s hs n)
    (sequentialMilnorHomologyWindow_exact T s hs n)

/-- Its left projection recovers the original native connecting map. -/
@[reassoc (attr := simp)]
theorem sequentialMilnorRawShortComplex_π_f (n : ℤ) :
    cokernel.π (homologyMap (sequentialDifference T) (n - 1)) ≫
        (sequentialMilnorRawShortComplex T s hs n).f =
      hR.δ (n - 1) n (by change n - 1 + 1 = n; omega) :=
  ComposableArrows.exactSequenceFourShortComplex_π_f _ _

/-- Its right inclusion recovers the original limit-to-product homology map. -/
@[reassoc (attr := simp)]
theorem sequentialMilnorRawShortComplex_g_ι (n : ℤ) :
    (sequentialMilnorRawShortComplex T s hs n).g ≫
        kernel.ι (homologyMap (sequentialDifference T) n) =
      homologyMap (sequentialLimitToProduct T) n :=
  ComposableArrows.exactSequenceFourShortComplex_g_ι _ _

end NativeWindow

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The canonical product chart identifies the original homology-difference cokernel
with the concrete sequential lim-one of the stage homology tower. -/
def sequentialMilnorCokernelIso (i : ℤ) :
    cokernel (homologyMap (sequentialDifference T) i) ≅ sequentialLimOne (T ⋙ H i) :=
  cokernel.mapIso _ _ (sequentialProductHomologyIso T i) (sequentialProductHomologyIso T i)
    (sequentialProductHomologyIso_difference T i)

/-- The same original product chart identifies the kernels of the two differences. -/
def sequentialMilnorKernelIso (i : ℤ) :
    kernel (homologyMap (sequentialDifference T) i) ≅ kernel (sequentialDifference (T ⋙ H i)) :=
  kernel.mapIso _ _ (sequentialProductHomologyIso T i) (sequentialProductHomologyIso T i)
    (sequentialProductHomologyIso_difference T i)

/-- The inverse cokernel comparison retains the actual sequential lim-one projection. -/
@[reassoc (attr := simp)]
theorem sequentialMilnorCokernelIso_inv_π (i : ℤ) :
    sequentialLimOneπ (T ⋙ H i) ≫ (sequentialMilnorCokernelIso T i).inv =
      (sequentialProductHomologyIso T i).inv ≫
        cokernel.π (homologyMap (sequentialDifference T) i) := by
  dsimp only [sequentialMilnorCokernelIso, cokernel.mapIso, sequentialLimOneπ]
  simp only [cokernel.map, cokernel.π_desc]

/-- The kernel comparison retains the original product inclusion. -/
@[reassoc (attr := simp)]
theorem sequentialMilnorKernelIso_hom_ι (i : ℤ) :
    (sequentialMilnorKernelIso T i).hom ≫ kernel.ι (sequentialDifference (T ⋙ H i)) =
      kernel.ι (homologyMap (sequentialDifference T) i) ≫
        (sequentialProductHomologyIso T i).hom := by
  dsimp only [sequentialMilnorKernelIso, kernel.mapIso]
  simp only [kernel.map, kernel.lift_ι]

variable [HasLimit T]
  (s : ∀ (m : ℕ) (i : ℤ), (T.obj (Opposite.op m)).X i ⟶
    (T.obj (Opposite.op (m + 1))).X i)
  (hs : ∀ (m : ℕ) (i : ℤ),
    s m i ≫ (T.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)
  (n : ℤ) [HasLimit (T ⋙ H n)]

local notation "hR" => sequentialComplexRoosShortExact T s hs

local notation "R" => sequentialMilnorRawShortComplex T s hs n
local notation "eL" => sequentialMilnorCokernelIso T (n - 1)
local notation "eK" => sequentialMilnorKernelIso T n
local notation "eR" => sequentialLimitKernelIso (T ⋙ H n)

/-- The original connecting and limit maps give the actual Milnor short complex. -/
def sequentialMilnorShortComplex : ShortComplex C :=
  ShortComplex.mk (eL.inv ≫ R.f) (R.g ≫ eK.hom ≫ eR.inv) (by
    calc
      (eL.inv ≫ R.f) ≫ (R.g ≫ eK.hom ≫ eR.inv) =
          eL.inv ≫ (R.f ≫ R.g) ≫ eK.hom ≫ eR.inv := by simp only [Category.assoc]
      _ = 0 := by simp only [R.zero, zero_comp, comp_zero])

/-- The constructed endpoint charts identify this short complex with the exact native window. -/
def sequentialMilnorShortComplexIso : sequentialMilnorShortComplex T s hs n ≅ R :=
  ShortComplex.isoMk eL.symm (Iso.refl _) (eR ≪≫ eK.symm)
    (by
      change eL.inv ≫ R.f = (eL.inv ≫ R.f) ≫ 𝟙 _
      rw [Category.comp_id])
    (by
      change 𝟙 _ ≫ R.g = (R.g ≫ eK.hom ≫ eR.inv) ≫ (eR.hom ≫ eK.inv)
      simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id, Category.comp_id])

/-- Exact countable products and actual degreewise transition sections give
0 → lim-one H^(n-1)(T) → H^n(lim T) → lim H^n(T) → 0. -/
theorem sequentialMilnorShortComplex_shortExact :
    (sequentialMilnorShortComplex T s hs n).ShortExact :=
  ShortComplex.shortExact_of_iso (sequentialMilnorShortComplexIso T s hs n).symm
    (ComposableArrows.exactSequenceFourShortComplex_shortExact _ _)

/-- The left Milnor arrow retains the original native Roos connecting morphism. -/
@[reassoc]
theorem sequentialMilnorShortComplex_π_f :
    sequentialLimOneπ (T ⋙ H (n - 1)) ≫ (sequentialMilnorShortComplex T s hs n).f =
      (sequentialProductHomologyIso T (n - 1)).inv ≫
        hR.δ (n - 1) n (by change n - 1 + 1 = n; omega) := by
  change sequentialLimOneπ (T ⋙ H (n - 1)) ≫ eL.inv ≫ R.f = _
  rw [← Category.assoc, sequentialMilnorCokernelIso_inv_π, Category.assoc,
    sequentialMilnorRawShortComplex_π_f]

/-- Every right Milnor projection is the original complex limit leg in homology. -/
@[reassoc]
theorem sequentialMilnorShortComplex_g_π (m : ℕ) :
    (sequentialMilnorShortComplex T s hs n).g ≫ limit.π (T ⋙ H n) (Opposite.op m) =
      homologyMap (limit.π T (Opposite.op m)) n := by
  change (R.g ≫ eK.hom ≫ eR.inv) ≫ limit.π (T ⋙ H n) (Opposite.op m) = _
  rw [← sequentialLimitToProduct_π (T ⋙ H n) m]
  simp only [Category.assoc, sequentialLimitKernelIso_inv_comp_toProduct_assoc,
    sequentialMilnorKernelIso_hom_ι_assoc, sequentialMilnorRawShortComplex_g_ι_assoc,
    sequentialProductHomologyIso_hom_π]
  rw [← homologyMap_comp, sequentialLimitToProduct_π]

end ExactProducts

end HomologicalComplex
