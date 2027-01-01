/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivation
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Images of iterated inclusions in an exact couple

After `n` derivations, the `D` term in degree `x` is the image of the
`n` successive initial `iUp` maps into the initial `D` at `x`. The
comparison is compatible with the `iUp` maps of the derived stage.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple.Stage

open CategoryTheory.Limits

universe uC vC

/-- Starting degree of the composite of `n` successive inclusions into degree `x`. -/
def iterateIUpSource {κ : Type*} [Add κ] (s : κ) : ℕ → κ → κ
  | 0, x => x
  | n + 1, x => iterateIUpSource s n (x + s)

lemma iterateIUpSource_eq_add_nsmul {κ : Type*} [AddCommGroup κ] (s : κ) (n : ℕ) (x : κ) :
    iterateIUpSource s n x = x + n • s := by
  induction n generalizing x with
  | zero => simp [iterateIUpSource]
  | succ n ih =>
    change iterateIUpSource s n (x + s) = x + (n + 1) • s
    rw [ih, add_nsmul, one_nsmul, add_assoc, add_comm s (n • s)]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {κ : Type*} [AddCommGroup κ] {s a : κ} (S : Stage (C := C) s a)

/-- Composite of the successive initial inclusions into `S.D x`. -/
def iterateIUp : (n : ℕ) → (x : κ) → S.D (iterateIUpSource s n x) ⟶ S.D x
  | 0, x => 𝟙 (S.D x)
  | n + 1, x => iterateIUp n (x + s) ≫ S.iUp x

/-- Embed the actual derived `D` term into the corresponding initial `D`. -/
def iterateDInclusion : (n : ℕ) → (x : κ) → (S.iterate n).D x ⟶ S.D x
  | 0, x => 𝟙 (S.D x)
  | n + 1, x => ((S.iterate n).row x).iCycles ≫ iterateDInclusion n x

theorem iterateDInclusion_mono (n : ℕ) (x : κ) : Mono (S.iterateDInclusion n x) := by
  induction n with
  | zero =>
    change Mono (𝟙 (S.D x))
    infer_instance
  | succ n ih =>
    let T := S.iterate n
    let cyclesInclusion : (T.row x).cycles ⟶ T.D x := (T.row x).iCycles
    let inclusion : T.D x ⟶ S.D x := S.iterateDInclusion n x
    have hCycles : Mono cyclesInclusion := (inferInstance : Mono (T.row x).iCycles)
    have hInclusion : Mono inclusion := ih
    change Mono (cyclesInclusion ≫ inclusion)
    exact mono_comp' hCycles hInclusion

/-- The derived `iUp` maps agree with the initial `iUp` maps on the embedded objects. -/
@[reassoc]
lemma iterateDInclusion_iUp (n : ℕ) (x : κ) :
    (S.iterate n).iUp x ≫ S.iterateDInclusion n x =
      S.iterateDInclusion n (x + s) ≫ S.iUp x := by
  induction n with
  | zero =>
    change S.iUp x ≫ 𝟙 (S.D x) = 𝟙 (S.D (x + s)) ≫ S.iUp x
    simp only [Category.comp_id, Category.id_comp]
  | succ n ih =>
    let T := S.iterate n
    let cyclesInclusion : (T.row x).cycles ⟶ T.D x := (T.row x).iCycles
    let shiftedCyclesInclusion : (T.row (x + s)).cycles ⟶ T.D (x + s) :=
      (T.row (x + s)).iCycles
    let nextUp : (T.row (x + s)).cycles ⟶ (T.row x).cycles := T.nextIUp x
    let up : T.D (x + s) ⟶ T.D x := T.iUp x
    let inclusion : T.D x ⟶ S.D x := S.iterateDInclusion n x
    let shiftedInclusion : T.D (x + s) ⟶ S.D (x + s) := S.iterateDInclusion n (x + s)
    change nextUp ≫ (cyclesInclusion ≫ inclusion) =
      (shiftedCyclesInclusion ≫ shiftedInclusion) ≫ S.iUp x
    have h : nextUp ≫ cyclesInclusion = shiftedCyclesInclusion ≫ up := by
      change T.nextIUp x ≫ (T.row x).iCycles = (T.row (x + s)).iCycles ≫ T.iUp x
      unfold Stage.nextIUp
      exact (T.row x).liftCycles_i _ _
    have hDerived : up ≫ inclusion = shiftedInclusion ≫ S.iUp x := ih
    calc
      nextUp ≫ (cyclesInclusion ≫ inclusion) = (nextUp ≫ cyclesInclusion) ≫ inclusion :=
        (Category.assoc nextUp cyclesInclusion inclusion).symm
      _ = (shiftedCyclesInclusion ≫ up) ≫ inclusion :=
        congrArg (fun f => f ≫ inclusion) h
      _ = shiftedCyclesInclusion ≫ (up ≫ inclusion) :=
        Category.assoc shiftedCyclesInclusion up inclusion
      _ = shiftedCyclesInclusion ≫ (shiftedInclusion ≫ S.iUp x) :=
        congrArg (fun f => shiftedCyclesInclusion ≫ f) hDerived
      _ = (shiftedCyclesInclusion ≫ shiftedInclusion) ≫ S.iUp x :=
        (Category.assoc shiftedCyclesInclusion shiftedInclusion (S.iUp x)).symm

/-- The source of the iterated inclusion maps onto the derived `D` term. -/
def iterateDFactor : (n : ℕ) → (x : κ) →
    S.D (iterateIUpSource s n x) ⟶ (S.iterate n).D x
  | 0, x => 𝟙 (S.D x)
  | n + 1, x => iterateDFactor n (x + s) ≫ ((S.iterate n).row x).toCycles

theorem iterateDFactor_epi (n : ℕ) (x : κ) : Epi (S.iterateDFactor n x) := by
  induction n generalizing x with
  | zero =>
    change Epi (𝟙 (S.D x))
    infer_instance
  | succ n ih =>
    let T := S.iterate n
    let factor : S.D (iterateIUpSource s n (x + s)) ⟶ T.D (x + s) :=
      S.iterateDFactor n (x + s)
    let toCycles : T.D (x + s) ⟶ (T.row x).cycles := (T.row x).toCycles
    have hFactor : Epi factor := ih (x + s)
    have hCycles : Epi toCycles := (T.row_exact x).epi_toCycles
    change Epi (factor ≫ toCycles)
    exact epi_comp' hFactor hCycles

@[reassoc]
lemma iterateDFactor_comp_inclusion (n : ℕ) (x : κ) :
    S.iterateDFactor n x ≫ S.iterateDInclusion n x = S.iterateIUp n x := by
  induction n generalizing x with
  | zero =>
    change 𝟙 (S.D x) ≫ 𝟙 (S.D x) = 𝟙 (S.D x)
    exact Category.id_comp _
  | succ n ih =>
    let T := S.iterate n
    let factor : S.D (iterateIUpSource s n (x + s)) ⟶ T.D (x + s) :=
      S.iterateDFactor n (x + s)
    let toCycles : T.D (x + s) ⟶ (T.row x).cycles := (T.row x).toCycles
    let cyclesInclusion : (T.row x).cycles ⟶ T.D x := (T.row x).iCycles
    let up : T.D (x + s) ⟶ T.D x := T.iUp x
    let inclusion : T.D x ⟶ S.D x := S.iterateDInclusion n x
    let shiftedInclusion : T.D (x + s) ⟶ S.D (x + s) := S.iterateDInclusion n (x + s)
    change (factor ≫ toCycles) ≫ (cyclesInclusion ≫ inclusion) =
      S.iterateIUp n (x + s) ≫ S.iUp x
    have hCycles : toCycles ≫ cyclesInclusion = up := (T.row x).toCycles_i
    have hDerived : up ≫ inclusion = shiftedInclusion ≫ S.iUp x :=
      S.iterateDInclusion_iUp n x
    have hFactor : factor ≫ shiftedInclusion = S.iterateIUp n (x + s) := ih (x + s)
    calc
      (factor ≫ toCycles) ≫ (cyclesInclusion ≫ inclusion) =
          factor ≫ (toCycles ≫ (cyclesInclusion ≫ inclusion)) :=
        Category.assoc factor toCycles (cyclesInclusion ≫ inclusion)
      _ = factor ≫ ((toCycles ≫ cyclesInclusion) ≫ inclusion) :=
        congrArg (fun f => factor ≫ f) (Category.assoc toCycles cyclesInclusion inclusion).symm
      _ = factor ≫ (up ≫ inclusion) :=
        congrArg (fun f => factor ≫ (f ≫ inclusion)) hCycles
      _ = factor ≫ (shiftedInclusion ≫ S.iUp x) :=
        congrArg (fun f => factor ≫ f) hDerived
      _ = (factor ≫ shiftedInclusion) ≫ S.iUp x :=
        (Category.assoc factor shiftedInclusion (S.iUp x)).symm
      _ = S.iterateIUp n (x + s) ≫ S.iUp x :=
        congrArg (fun f => f ≫ S.iUp x) hFactor

/-- The derived `D` term is the native image of the composite of the initial inclusions. -/
def iterateDIsoImage (n : ℕ) (x : κ) :
    (S.iterate n).D x ≅ image (S.iterateIUp n x) := by
  letI := S.iterateDInclusion_mono n x
  letI := S.iterateDFactor_epi n x
  letI : StrongEpi (S.iterateDFactor n x) := strongEpi_of_epi _
  exact image.isoStrongEpiMono _ _ (S.iterateDFactor_comp_inclusion n x)

@[reassoc]
lemma iterateDIsoImage_hom_ι (n : ℕ) (x : κ) :
    (S.iterateDIsoImage n x).hom ≫ image.ι (S.iterateIUp n x) = S.iterateDInclusion n x := by
  let := S.iterateDInclusion_mono n x
  let := S.iterateDFactor_epi n x
  have : StrongEpi (S.iterateDFactor n x) := strongEpi_of_epi _
  exact image.isoStrongEpiMono_hom_comp_ι _ _ (S.iterateDFactor_comp_inclusion n x)

/-- Compatibility of the image comparison with `iUp`, read in the original codomain. -/
lemma iterateDIsoImage_iUp_hom_ι (n : ℕ) (x : κ) :
    (S.iterate n).iUp x ≫ (S.iterateDIsoImage n x).hom ≫ image.ι (S.iterateIUp n x) =
      (S.iterateDIsoImage n (x + s)).hom ≫ image.ι (S.iterateIUp n (x + s)) ≫ S.iUp x := by
  rw [S.iterateDIsoImage_hom_ι, S.iterateDIsoImage_hom_ι_assoc, S.iterateDInclusion_iUp]

end CategoryTheory.CohomologicalCouple.Stage
