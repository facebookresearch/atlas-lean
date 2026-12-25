/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SBISequence.Coefficients

/-!
# Iterated periodicity in SBI diagrams

The original periodicity arrows compose along every even degree interval. These
composites commute with SBI morphisms and coefficient transformations. Equality
transport identifies the concatenation of two such intervals with the direct one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace CategoryTheory.NatSBIDiagram

open CategoryTheory.Limits

/-- The degree reached after `k` successive two-degree periodicity steps. -/
def evenDegree (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => evenDegree n k + 2

/-- The recursive degree is the original degree plus twice the number of steps. -/
lemma evenDegree_eq (n k : ℕ) : evenDegree n k = n + 2 * k := by
  induction k with
  | zero => simp [evenDegree]
  | succ k ih => simp [evenDegree, ih, Nat.mul_succ, Nat.add_assoc]

/-- Concatenated even intervals have the same original final degree. -/
lemma evenDegree_add (n k l : ℕ) :
    evenDegree n (k + l) = evenDegree (evenDegree n k) l := by
  induction l with
  | zero => simp [evenDegree]
  | succ l ih =>
    change evenDegree n (k + l) + 2 = evenDegree (evenDegree n k) l + 2
    exact congrArg (fun m : ℕ => m + 2) ih

/-- Moving the initial degree by two retains the same even interval endpoint. -/
lemma evenDegree_add_two (n k : ℕ) : evenDegree (n + 2) k = evenDegree n (k + 1) := by
  rw [evenDegree_eq, evenDegree_eq, Nat.mul_succ]
  omega

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The composite of the original periodicity arrows along `k` even steps. -/
def iteratedS (X : NatSBIDiagram (A := C)) (n : ℕ) :
    (k : ℕ) → X.HC (evenDegree n k) ⟶ X.HC n
  | 0 => 𝟙 _
  | k + 1 => X.S (evenDegree n k) ≫ iteratedS X n k

variable (X : NatSBIDiagram (A := C))

/-- An interval with no periodicity step retains the identity of its original object. -/
@[simp]
lemma iteratedS_zero (n : ℕ) : X.iteratedS n 0 = 𝟙 (X.HC n) := rfl

/-- Extending the interval adds the original top periodicity arrow. -/
lemma iteratedS_succ (n k : ℕ) :
    X.iteratedS n (k + 1) = X.S (evenDegree n k) ≫ X.iteratedS n k := rfl

/-- One periodicity step is the original SBI arrow. -/
@[simp]
lemma iteratedS_one (n : ℕ) : X.iteratedS n 1 = X.S n := by
  change X.S n ≫ 𝟙 (X.HC n) = X.S n
  exact Category.comp_id (X.S n)

/-- Equality of degrees transports the original periodicity square. -/
@[reassoc]
lemma S_cast {a b : ℕ} (h : a = b) :
    eqToHom (congrArg X.HC (congrArg (fun i => i + 2) h)) ≫ X.S b =
      X.S a ≫ eqToHom (congrArg X.HC h) := by
  subst b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Concatenation retains the direct composite of all original periodicity arrows. -/
lemma iteratedS_add (n k l : ℕ) :
    X.iteratedS n (k + l) =
      eqToHom (congrArg X.HC (evenDegree_add n k l)) ≫
        X.iteratedS (evenDegree n k) l ≫ X.iteratedS n k := by
  induction l with
  | zero =>
    change X.iteratedS n k =
      𝟙 (X.HC (evenDegree n k)) ≫ 𝟙 (X.HC (evenDegree n k)) ≫ X.iteratedS n k
    simp only [Category.id_comp]
  | succ l ih =>
    let a := evenDegree n (k + l)
    let b := evenDegree (evenDegree n k) l
    let h : a = b := evenDegree_add n k l
    let transport := eqToHom (congrArg X.HC (congrArg (fun i : ℕ => i + 2) h))
    let tail := X.iteratedS (evenDegree n k) l ≫ X.iteratedS n k
    change X.S a ≫ X.iteratedS n (k + l) =
      transport ≫ (X.S b ≫ X.iteratedS (evenDegree n k) l) ≫ X.iteratedS n k
    calc
      _ = X.S a ≫ eqToHom (congrArg X.HC h) ≫ tail :=
        congrArg (fun f : X.HC a ⟶ X.HC n => X.S a ≫ f) ih
      _ = transport ≫ X.S b ≫ tail := (X.S_cast_assoc h tail).symm
      _ = _ := congrArg (fun f : X.HC (b + 2) ⟶ X.HC n => transport ≫ f)
        (Category.assoc (X.S b) (X.iteratedS (evenDegree n k) l) (X.iteratedS n k)).symm

/-- Every SBI morphism retains the complete original even-interval square. -/
@[reassoc]
lemma iteratedS_naturality {Y : NatSBIDiagram (A := C)} (f : X ⟶ Y) (n k : ℕ) :
    X.iteratedS n k ≫ f.hcMap n =
      f.hcMap (evenDegree n k) ≫ Y.iteratedS n k := by
  induction k with
  | zero => simp only [iteratedS, evenDegree, Category.id_comp, Category.comp_id]
  | succ k ih =>
    change (X.S (evenDegree n k) ≫ X.iteratedS n k) ≫ f.hcMap n =
      f.hcMap (evenDegree n k + 2) ≫
        (Y.S (evenDegree n k) ≫ Y.iteratedS n k)
    rw [Category.assoc, ih, ← Category.assoc, f.S_naturality, Category.assoc]

/-- The original iterated arrows form a natural transformation of degree evaluations. -/
def iteratedSNatTrans (n k : ℕ) :
    evalHC (A := C) (evenDegree n k) ⟶ evalHC (A := C) n where
  app X := X.iteratedS n k
  naturality {Y Z} f := (iteratedS_naturality Y f n k).symm

/-- The ordinary inclusion at a nonempty interval endpoint is killed by periodicity. -/
@[reassoc (attr := simp)]
lemma I_comp_iteratedS_succ (n k : ℕ) :
    X.I (evenDegree n (k + 1)) ≫ X.iteratedS n (k + 1) = 0 := by
  change X.I (evenDegree n k + 2) ≫ (X.S (evenDegree n k) ≫ X.iteratedS n k) = 0
  rw [← Category.assoc, X.I_comp_S, zero_comp]

/-- A nonempty periodicity interval is killed by its original connecting arrow. -/
@[reassoc (attr := simp)]
lemma iteratedS_succ_comp_B (n k : ℕ) : X.iteratedS n (k + 1) ≫ X.B n = 0 := by
  induction k with
  | zero =>
    change X.iteratedS n 1 ≫ X.B n = 0
    exact (congrArg (fun g : X.HC (n + 2) ⟶ X.HC n => g ≫ X.B n)
      (X.iteratedS_one n)).trans (X.S_comp_B n)
  | succ k ih =>
    let m := evenDegree n (k + 1)
    change (X.S m ≫ X.iteratedS n (k + 1)) ≫ X.B n = 0
    calc
      _ = X.S m ≫ (X.iteratedS n (k + 1) ≫ X.B n) := Category.assoc _ _ _
      _ = X.S m ≫ (0 : X.HC m ⟶ X.H (n + 1)) :=
        congrArg (fun g : X.HC m ⟶ X.H (n + 1) => X.S m ≫ g) ih
      _ = _ := comp_zero

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Coefficients retain the actual composite along every original even interval. -/
lemma mapCoefficientObj_iteratedS (n k : ℕ) :
    (mapCoefficientObj F X).iteratedS n k = F.map (X.iteratedS n k) := by
  induction k with
  | zero =>
    change 𝟙 (F.obj (X.HC n)) = F.map (𝟙 (X.HC n))
    exact (F.map_id (X.HC n)).symm
  | succ k ih =>
    change F.map (X.S (evenDegree n k)) ≫ (mapCoefficientObj F X).iteratedS n k =
      F.map (X.S (evenDegree n k) ≫ X.iteratedS n k)
    calc
      _ = F.map (X.S (evenDegree n k)) ≫ F.map (X.iteratedS n k) :=
        congrArg (fun f : F.obj (X.HC (evenDegree n k)) ⟶ F.obj (X.HC n) =>
          F.map (X.S (evenDegree n k)) ≫ f) ih
      _ = _ := (F.map_comp (X.S (evenDegree n k)) (X.iteratedS n k)).symm

/-- Coefficient transformations commute with the original iterated periodicity map. -/
lemma coefficient_iteratedS_naturality (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (n k : ℕ) :
    F.map (X.iteratedS n k) ≫ α.app (X.HC n) =
      α.app (X.HC (evenDegree n k)) ≫ G.map (X.iteratedS n k) :=
  α.naturality (X.iteratedS n k)

/-- The mapped ordinary endpoint still has zero composite with every nonempty interval. -/
lemma map_I_comp_iteratedS_succ (n k : ℕ) :
    F.map (X.I (evenDegree n (k + 1))) ≫ F.map (X.iteratedS n (k + 1)) = 0 := by
  rw [← F.map_comp, X.I_comp_iteratedS_succ, F.map_zero]

/-- The mapped connecting endpoint still kills every nonempty interval. -/
lemma map_iteratedS_succ_comp_B (n k : ℕ) :
    F.map (X.iteratedS n (k + 1)) ≫ F.map (X.B n) = 0 := by
  rw [← F.map_comp, X.iteratedS_succ_comp_B, F.map_zero]

end CategoryTheory.NatSBIDiagram
