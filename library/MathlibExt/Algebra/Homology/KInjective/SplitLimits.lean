/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.Sequential
public import MathlibExt.Algebra.Homology.ShortComplex.KernelSectionSplit
public import MathlibExt.CategoryTheory.Limits.Shapes.SplitSequentialDifference

/-!
# K-injective limits of actually degreewise-split inverse towers

Right sections of the original bonding maps give finite recursive section
rows for the native signed difference in every complex degree. Native
evaluation preserves its product fan and kernel fork. The resulting native
degreewise splittings of the original limit short complex imply K-injectivity
of its actual inverse limit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- Lift the original degreewise bonding sections through the actual evaluated product fan. -/
def sequentialDifferenceDegreeSection (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (s : ∀ (n : ℕ) (q : ℤ), (T.obj (op n)).X q ⟶ (T.obj (op (n + 1))).X q)
    (q : ℤ) : (sequentialProduct T).X q ⟶ (sequentialProduct T).X q :=
  splitSequentialDifferenceSection
    (fun n => (Pi.π (fun n : ℕ => T.obj (op n)) n).f q)
    (isLimitOfHasProductOfPreservesLimit (HomologicalComplex.eval C (.up ℤ) q)
      (fun n : ℕ => T.obj (op n))) (fun n => s n q)

/-- The original signed product-difference formula gives the actual right inverse in each degree. -/
theorem sequentialDifferenceDegreeSection_comp (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (s : ∀ (n : ℕ) (q : ℤ), (T.obj (op n)).X q ⟶ (T.obj (op (n + 1))).X q)
    (hs : ∀ (n : ℕ) (q : ℤ), s n q ≫ (T.map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _)
    (q : ℤ) : sequentialDifferenceDegreeSection T s q ≫ (sequentialDifference T).f q = 𝟙 _ := by
  apply splitSequentialDifferenceSection_comp
    (fun n => (Pi.π (fun n : ℕ => T.obj (op n)) n).f q)
    (isLimitOfHasProductOfPreservesLimit (HomologicalComplex.eval C (.up ℤ) q)
      (fun n : ℕ => T.obj (op n))) ((sequentialDifference T).f q)
    (fun n => (T.map (homOfLE (Nat.le_succ n)).op).f q) (fun n => s n q)
    (fun n => hs n q)
  intro n
  let projection (m : ℕ) : sequentialProduct T ⟶ T.obj (op m) :=
    Pi.π (fun k : ℕ => T.obj (op k)) m
  let difference : sequentialProduct T ⟶ sequentialProduct T := sequentialDifference T
  let bond : T.obj (op (n + 1)) ⟶ T.obj (op n) := T.map (homOfLE (Nat.le_succ n)).op
  have differenceProjection :
      difference ≫ projection n = projection n - (projection (n + 1) ≫ bond) :=
    sequentialDifference_π T n
  have evaluated :
      (difference ≫ projection n).f q = (projection n - (projection (n + 1) ≫ bond)).f q :=
    congrArg (fun f : sequentialProduct T ⟶ T.obj (op n) => HomologicalComplex.Hom.f f q)
      differenceProjection
  have rightProjection :
      (projection n - (projection (n + 1) ≫ bond)).f q =
        (projection n).f q - ((projection (n + 1)).f q ≫ bond.f q) :=
    (HomologicalComplex.sub_f_apply (projection n) (projection (n + 1) ≫ bond) q).trans
      (congrArg (fun f => (projection n).f q - f)
        (HomologicalComplex.comp_f (projection (n + 1)) bond q))
  change difference.f q ≫ (projection n).f q =
    (projection n).f q - ((projection (n + 1)).f q ≫ bond.f q)
  exact (HomologicalComplex.comp_f difference (projection n) q).symm.trans
    (evaluated.trans rightProjection)

/-- The original limit kernel and the computed degree section give its native graded splitting. -/
def sequentialLimitDegreeSplitting (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
    (s : ∀ (n : ℕ) (q : ℤ), (T.obj (op n)).X q ⟶ (T.obj (op (n + 1))).X q)
    (hs : ∀ (n : ℕ) (q : ℤ), s n q ≫ (T.map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _)
    (q : ℤ) : ((sequentialLimitShortComplex T).map
      (HomologicalComplex.eval C (.up ℤ) q)).Splitting := by
  let S := sequentialLimitShortComplex T
  let G := HomologicalComplex.eval C (.up ℤ) q
  letI : Mono S.f := by
    change Mono (sequentialLimitToProduct T)
    infer_instance
  have hf : IsLimit (KernelFork.ofι S.f S.zero) :=
    (sequentialLimitShortComplex_exact T).fIsKernel
  have mappedZero : G.map S.f ≫ G.map S.g = 0 := (S.map G).zero
  have hq : IsLimit (KernelFork.ofι (S.map G).f (S.map G).zero) := by
    change IsLimit (KernelFork.ofι (G.map S.f) mappedZero)
    exact isLimitForkMapOfIsLimit' (HomologicalComplex.eval C (.up ℤ) q) S.zero hf
  exact ShortComplex.splittingOfKernelSection (S.map G) hq
    (sequentialDifferenceDegreeSection T s q) (sequentialDifferenceDegreeSection_comp T s hs q)

/-- Actual degreewise sections of the bonding maps suffice for K-injectivity of the chosen limit. -/
theorem isKInjective_limit_of_bondingSections (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
    [∀ n : ℕ, (T.obj (op n)).IsKInjective]
    (s : ∀ (n : ℕ) (q : ℤ), (T.obj (op n)).X q ⟶ (T.obj (op (n + 1))).X q)
    (hs : ∀ (n : ℕ) (q : ℤ), s n q ≫ (T.map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _) :
    (limit T).IsKInjective :=
  isKInjective_limit_of_degreewiseSplit T (sequentialLimitDegreeSplitting T s hs)

end CochainComplex
