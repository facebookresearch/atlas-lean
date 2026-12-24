/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTailPrefixCorrections
public meta import Lean.Elab.Tactic.Omega

/-!
# Coordinates of a product total

Each column is itself a cochain complex indexed by total degree. In each
column, the coordinate of the product differential is the sum of that column's
differential and a map from the immediately preceding column.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AddCommGrpCat

universe u

namespace CochainComplex

/-- A chosen product chart in each degree with the coordinates of the differential
in those same charts. Negative columns are zero. -/
structure ProductTotalCoordinates (K : CochainComplex AddCommGrpCat.{u} ℤ) where
  column : ℤ → CochainComplex AddCommGrpCat.{u} ℤ
  column_zero : ∀ p : ℤ, p < 0 → ∀ n : ℤ, IsZero ((column p).X n)
  chart : (n : ℤ) → K.X n ≅ ∏ᶜ (fun p : ℕ => (column (p : ℤ)).X n)
  vertical : (p p' : ℤ) → p + 1 = p' → (i j : ℤ) → i + 1 = j →
    ((column p).X i ⟶ (column p').X j)
  d_coordinate : ∀ (p p' : ℤ) (hp : p' + 1 = p) (i j : ℤ) (hij : i + 1 = j) (x : K.X i),
    productChartCoordinate (fun k => (column k).X j) (chart j) p ((K.d i j).hom x) =
      ((column p).d i j).hom (productChartCoordinate (fun k => (column k).X i) (chart i) p x) +
        (vertical p' p hp i j hij).hom (productChartCoordinate (fun k => (column k).X i) (chart i) p' x)

namespace ProductTotalCoordinates

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (P : ProductTotalCoordinates K)

abbrev coordinate (n p : ℤ) : K.X n →+ (P.column p).X n :=
  productChartCoordinate (fun k => (P.column k).X n) (P.chart n) p

abbrev tail (n : ℤ) : ℤ → AddSubgroup (K.X n) :=
  productTailFiltration (fun p : ℕ => (P.column (p : ℤ)).X n) (P.chart n)

theorem mem_tail_iff (n s : ℤ) (x : K.X n) :
    x ∈ P.tail n s ↔ ∀ p : ℤ, p < s → P.coordinate n p x = 0 :=
  mem_productTailFiltration_iff_integer_coordinates (fun p => (P.column p).X n) (P.chart n) s x

/-- Write the same product chart as a function of the nonnegative column index. -/
def pointwiseIso (n : ℤ) :
    K.X n ≅ AddCommGrpCat.of ((p : ℕ) → (P.column (p : ℤ)).X n) :=
  P.chart n ≪≫ piIsoPi (fun p : ℕ => (P.column (p : ℤ)).X n)

theorem pointwiseIso_hom_apply (n : ℤ) (p : ℕ) (x : K.X n) :
    ((P.pointwiseIso n).hom.hom x) p = P.coordinate n (p : ℤ) x := by
  let A := fun p : ℕ => (P.column (p : ℤ)).X n
  let y : ↥(∏ᶜ A : AddCommGrpCat.{u}) := (P.chart n).hom.hom x
  let e := piIsoPi A
  have he : e.inv.hom (e.hom.hom y) = y := ConcreteCategory.congr_hom e.hom_inv_id y
  exact (piIsoPi_inv_apply A (e.hom.hom y) p).symm.trans
    (congrArg (fun z => (Pi.π A p).hom z) he)

theorem eq_of_nat_coordinates (n : ℤ) {x y : K.X n}
    (h : ∀ p : ℕ, P.coordinate n (p : ℤ) x = P.coordinate n (p : ℤ) y) : x = y := by
  apply (AddCommGrpCat.mono_iff_injective (P.pointwiseIso n).hom).mp inferInstance
  funext p
  change ((P.pointwiseIso n).hom.hom x) p = ((P.pointwiseIso n).hom.hom y) p
  exact (P.pointwiseIso_hom_apply n p x).trans
    ((h p).trans (P.pointwiseIso_hom_apply n p y).symm)

theorem exists_nat_coordinates (n : ℤ) (a : (p : ℕ) → (P.column (p : ℤ)).X n) :
    ∃ x : K.X n, ∀ p : ℕ, P.coordinate n (p : ℤ) x = a p := by
  let e := P.pointwiseIso n
  let x : K.X n := e.inv.hom a
  have h : e.hom.hom x = a := ConcreteCategory.congr_hom e.inv_hom_id a
  exact ⟨x, fun p => (P.pointwiseIso_hom_apply n p x).symm.trans (congrFun h p)⟩

/-- The signed charts in three adjacent degrees feed the product-tail correction API. -/
def atDegree (n : ℤ) : (K.sc' (n - 1) n (n + 1)).ProductTailCoordinates n where
  column := P.column
  column_zero := P.column_zero
  vertical := P.vertical
  χ₁ := P.chart (n - 1)
  χ₂ := P.chart n
  χ₃ := P.chart (n + 1)
  f_coordinate p p' h x := P.d_coordinate p p' h (n - 1) n (by omega) x
  g_coordinate p p' h x := P.d_coordinate p p' h n (n + 1) rfl x

/-- A cochain map with its actual same-column readout in the two supplied product charts. -/
structure Columnwise (Q : ProductTotalCoordinates L) (f : K ⟶ L) where
  component : (p : ℤ) → P.column p ⟶ Q.column p
  coordinate_map : ∀ (i p : ℤ) (x : K.X i),
    Q.coordinate i p ((f.f i).hom x) = ((component p).f i).hom (P.coordinate i p x)

variable {P} {Q : ProductTotalCoordinates L} {f : K ⟶ L}

theorem Columnwise.map_tail (F : P.Columnwise Q f) (n s : ℤ) {x : K.X n}
    (hx : x ∈ P.tail n s) : (f.f n).hom x ∈ Q.tail n s := by
  apply (Q.mem_tail_iff n s _).mpr
  intro p hp
  rw [F.coordinate_map, (P.mem_tail_iff n s x).mp hx p hp, map_zero]

end ProductTotalCoordinates

end CochainComplex
