/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TotalComplexMap
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The canonical additive coefficient comparison for actual totals

For a bicomplex $M$ and additive $F:C\to D$, the canonical coproduct
comparisons on the original total fibers assemble to
$\operatorname{Tot}(FM)\to F\operatorname{Tot}(M)$. They retain every
original total injection and both original differential signs.

When $F$ preserves the actual fiber coproducts, this comparison is an
isomorphism of complexes. Additivity earns that preservation for finite
fibers; finite-support arguments may earn it for other original fibers.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD w₁ w₂ w₃

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₃ : ComplexShape I₃)
variable [TotalComplexShape c₁ c₂ c₃]

variable (M : HomologicalComplex₂ C c₁ c₂) [decEq : DecidableEq I₃]
variable [hM : M.HasTotal c₃] [hFM : (mapBicomplex F M).HasTotal c₃]

local notation "fiber" n => M.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c₃) n

/-- **The canonical original total-fiber component.** Its morphism is
exactly the coproduct comparison for $F$ on the original total fiber.
-/
def totalCoefficientComponent (n : I₃) :
    ((mapBicomplex F M).total c₃).X n ⟶ F.obj ((M.total c₃).X n) := by
  letI : HasCoproduct (fiber n) := hM n
  letI : HasCoproduct (fun b => F.obj ((fiber n) b)) := hFM n
  exact sigmaComparison F (fiber n)

/-- **Original total injections through the coefficient component.**
The image of the original injection is retained at the same pair of indices.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_injection (i : I₁) (j : I₂) (n : I₃)
    (h : ComplexShape.π c₁ c₂ c₃ (i, j) = n) :
    (mapBicomplex F M).ιTotal c₃ i j n h ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.ιTotal c₃ i j n h) := by
  letI : HasCoproduct (fiber n) := hM n
  letI : HasCoproduct (fun b => F.obj ((fiber n) b)) := hFM n
  let index : (ComplexShape.π c₁ c₂ c₃) ⁻¹' ({n} : Set I₃) := ⟨(i, j), h⟩
  change Sigma.ι (fun b => F.obj ((fiber n) b)) index ≫ sigmaComparison F (fiber n) =
    F.map (Sigma.ι (fiber n) index)
  exact ι_comp_sigmaComparison F (fiber n) index

/-- **Original zero injections through the coefficient component.**
The same characteristic holds when the pair is outside the specified fiber.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_injectionOrZero (i : I₁) (j : I₂) (n : I₃) :
    (mapBicomplex F M).ιTotalOrZero c₃ i j n ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.ιTotalOrZero c₃ i j n) := by
  by_cases h : ComplexShape.π c₁ c₂ c₃ (i, j) = n
  · rw [ιTotalOrZero_eq _ _ _ _ _ h, ιTotalOrZero_eq _ _ _ _ _ h]
    exact totalCoefficientComponent_injection F c₃ M i j n h
  · rw [ιTotalOrZero_eq_zero _ _ _ _ _ h, ιTotalOrZero_eq_zero _ _ _ _ _ h,
      CategoryTheory.Limits.zero_comp, F.map_zero] <;> rfl

private lemma map_signed_component_comp
    (G : C ⥤ D) [G.Additive] {X Y Z : C} {W : D} (s : ℤˣ)
    (f : X ⟶ Y) (g : Y ⟶ Z) (g' : G.obj Y ⟶ W) (k : W ⟶ G.obj Z)
    (h : g' ≫ k = G.map g) :
    (s • (G.map f ≫ g')) ≫ k = G.map (s • (f ≫ g)) := by
  simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, h, Functor.map_zsmul,
    Functor.map_comp]

/-- **The original horizontal sign is retained.** Additivity carries
its integer unit action through the original horizontal total summand.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_d₁ (i : I₁) (j : I₂) (n : I₃) :
    (mapBicomplex F M).d₁ c₃ i j n ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.d₁ c₃ i j n) := by
  let f := (M.d i (c₁.next i)).f j
  let g := M.ιTotalOrZero c₃ (c₁.next i) j n
  let g' : F.obj ((M.X (c₁.next i)).X j) ⟶ ((mapBicomplex F M).total c₃).X n :=
    (mapBicomplex F M).ιTotalOrZero c₃ (c₁.next i) j n
  let k := totalCoefficientComponent F c₃ M n
  have h : g' ≫ k = F.map g :=
    totalCoefficientComponent_injectionOrZero F c₃ M (c₁.next i) j n
  let s := ComplexShape.ε₁ c₁ c₂ c₃ (i, j)
  change (s • (F.map f ≫ g')) ≫ k = F.map (s • (f ≫ g))
  exact map_signed_component_comp F s f g g' k h

/-- **The original vertical sign is retained.** Additivity carries
its integer unit action through the original vertical total summand.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_d₂ (i : I₁) (j : I₂) (n : I₃) :
    (mapBicomplex F M).d₂ c₃ i j n ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.d₂ c₃ i j n) := by
  let f := (M.X i).d j (c₂.next j)
  let g := M.ιTotalOrZero c₃ i (c₂.next j) n
  let g' : F.obj ((M.X i).X (c₂.next j)) ⟶ ((mapBicomplex F M).total c₃).X n :=
    (mapBicomplex F M).ιTotalOrZero c₃ i (c₂.next j) n
  let k := totalCoefficientComponent F c₃ M n
  have h : g' ≫ k = F.map g :=
    totalCoefficientComponent_injectionOrZero F c₃ M i (c₂.next j) n
  let s := ComplexShape.ε₂ c₁ c₂ c₃ (i, j)
  change (s • (F.map f ≫ g')) ≫ k = F.map (s • (f ≫ g))
  exact map_signed_component_comp F s f g g' k h

private lemma total_injection_d (i : I₁) (j : I₂) (n m : I₃)
    (h : ComplexShape.π c₁ c₂ c₃ (i, j) = n) :
    M.ιTotal c₃ i j n h ≫ (M.total c₃).d n m = M.d₁ c₃ i j m + M.d₂ c₃ i j m := by
  let ι := M.ιTotal c₃ i j n h
  change ι ≫ (M.D₁ c₃ n m + M.D₂ c₃ n m) = _
  have hsum : ι ≫ (M.D₁ c₃ n m + M.D₂ c₃ n m) =
      (ι ≫ M.D₁ c₃ n m) + (ι ≫ M.D₂ c₃ n m) := by
    simp only [Preadditive.comp_add]
  exact hsum.trans (congrArg₂ (fun f g => f + g) (M.ι_D₁ c₃ n m i j h) (M.ι_D₂ c₃ n m i j h))

/-- **The original total coefficient comparison as a complex map.**
The canonical diagonal comparisons commute with the sum of the two
original signed differentials.
-/
def totalCoefficientComparison :
    (mapBicomplex F M).total c₃ ⟶ (F.mapHomologicalComplex c₃).obj (M.total c₃) where
  f n := totalCoefficientComponent F c₃ M n
  comm' n m _ := by
    let N := mapBicomplex F M
    letI : N.HasTotal c₃ := hFM
    let cn := totalCoefficientComponent F c₃ M n
    let cm := totalCoefficientComponent F c₃ M m
    let dM := (M.total c₃).d n m
    let dN := (N.total c₃).d n m
    change cn ≫ F.map dM = dN ≫ cm
    apply total.hom_ext (K := N) (c₁₂ := c₃)
    intro i j h
    let f := M.ιTotal c₃ i j n h
    let g : F.obj ((M.X i).X j) ⟶ (N.total c₃).X n := N.ιTotal c₃ i j n h
    change g ≫ (cn ≫ F.map dM) = g ≫ (dN ≫ cm)
    have hg : g ≫ cn = F.map f := totalCoefficientComponent_injection F c₃ M i j n h
    have hSource : f ≫ dM = M.d₁ c₃ i j m + M.d₂ c₃ i j m :=
      total_injection_d (c₃ := c₃) (M := M) i j n m h
    have hTarget : g ≫ dN = N.d₁ c₃ i j m + N.d₂ c₃ i j m :=
      total_injection_d (c₃ := c₃) (M := N) i j n m h
    have hMapSum : F.map (M.d₁ c₃ i j m + M.d₂ c₃ i j m) =
        F.map (M.d₁ c₃ i j m) + F.map (M.d₂ c₃ i j m) := F.map_add
    have hCompSum : (N.d₁ c₃ i j m + N.d₂ c₃ i j m) ≫ cm =
        (N.d₁ c₃ i j m ≫ cm) + (N.d₂ c₃ i j m ≫ cm) := by
      simp only [Preadditive.add_comp]
    have hSummands : (N.d₁ c₃ i j m ≫ cm) + (N.d₂ c₃ i j m ≫ cm) =
        F.map (M.d₁ c₃ i j m) + F.map (M.d₂ c₃ i j m) :=
      congrArg₂ (fun a b => a + b) (totalCoefficientComponent_d₁ F c₃ M i j m)
        (totalCoefficientComponent_d₂ F c₃ M i j m)
    have hLeft : g ≫ (cn ≫ F.map dM) = F.map (f ≫ dM) :=
      (Category.assoc g cn (F.map dM)).symm.trans
        ((congrArg (fun k => k ≫ F.map dM) hg).trans (F.map_comp f dM).symm)
    have hRight : g ≫ (dN ≫ cm) = (N.d₁ c₃ i j m + N.d₂ c₃ i j m) ≫ cm :=
      (Category.assoc g dN cm).symm.trans (congrArg (fun k => k ≫ cm) hTarget)
    exact ((hLeft.trans (congrArg (fun k => F.map k) hSource)).trans hMapSum).trans
      ((hRight.trans hCompSum).trans hSummands).symm

/-- **The comparison is invertible when the actual fiber coproducts
are preserved.** The hypothesis concerns the original diagrams, and each
component is their canonical coproduct comparison.
-/
def totalCoefficientIso (hF : ∀ n : I₃, PreservesColimit (Discrete.functor (fiber n)) F) :
    (mapBicomplex F M).total c₃ ≅ (F.mapHomologicalComplex c₃).obj (M.total c₃) := by
  letI : ∀ n : I₃, IsIso ((totalCoefficientComparison F c₃ M).f n) := fun n => by
    letI : HasCoproduct (fiber n) := hM n
    letI : HasCoproduct (fun b => F.obj ((fiber n) b)) := hFM n
    letI : PreservesColimit (Discrete.functor (fiber n)) F := hF n
    change IsIso (sigmaComparison F (fiber n))
    infer_instance
  letI : IsIso (totalCoefficientComparison F c₃ M) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (totalCoefficientComparison F c₃ M)

@[simp] lemma totalCoefficientIso_hom
    (hF : ∀ n : I₃, PreservesColimit (Discrete.functor (fiber n)) F) :
    (totalCoefficientIso F c₃ M hF).hom = totalCoefficientComparison F c₃ M := rfl

end HomologicalComplex₂
