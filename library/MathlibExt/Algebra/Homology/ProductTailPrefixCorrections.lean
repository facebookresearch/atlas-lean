/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTailCompleteFilteredExactness
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Logic.Function.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Successive corrections from exact horizontal-homology rows

In a product total of adjacent columns, suppose that every three-term row of
horizontal homology is exact. A cocycle in the product tail from column `s` then
differs from the image of an element of the tail from column `s - 1` by an element
of the tail from column `s + 1` (`ProductTailCoordinates.one_step`). The equations
in columns `s - 1` and `s` are solved in `exists_two_column_correction`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace AddCommGrpCat

variable {X : AddCommGrpCat.{u}} (A : ℤ → AddCommGrpCat.{u})
  (χ : X ≅ ∏ᶜ (fun i : ℕ => A (i : ℤ)))

/-- The coordinate in the given chart, extended by zero to negative indices. -/
def productChartCoordinate : (i : ℤ) → X →+ A i
  | .ofNat i => (χ.hom ≫ Pi.π (fun j : ℕ => A (j : ℤ)) i).hom
  | .negSucc _ => 0

theorem mem_productTailFiltration_iff_integer_coordinates (s : ℤ) (x : X) :
    x ∈ productTailFiltration (fun i : ℕ => A (i : ℤ)) χ s ↔
      ∀ i : ℤ, i < s → productChartCoordinate A χ i x = 0 := by
  rw [mem_productTailFiltration_iff]
  constructor
  · intro h i hi
    cases i with
    | ofNat i =>
        change (i : ℤ) < s at hi
        exact h i (by omega)
    | negSucc i => rfl
  · intro h i hi
    exact h (i : ℤ) (by omega)

/-- Every family of coordinates in the zero-extended chart specifies a product point. -/
theorem exists_productChartPoint (hA : ∀ i : ℤ, i < 0 → IsZero (A i))
    (a : (i : ℤ) → A i) :
    ∃ x : X, ∀ i : ℤ, productChartCoordinate A χ i x = a i := by
  let B : ℕ → AddCommGrpCat.{u} := fun i => A (i : ℤ)
  let t : (i : ℕ) → B i := fun i => a (i : ℤ)
  let b : ↥(∏ᶜ B : AddCommGrpCat.{u}) := (piIsoPi B).inv.hom t
  refine ⟨χ.inv.hom b, ?_⟩
  intro i
  cases i with
  | ofNat i =>
      change (Pi.π B i).hom (χ.hom.hom (χ.inv.hom b)) = t i
      have h : χ.hom.hom (χ.inv.hom b) = b := ConcreteCategory.congr_hom χ.inv_hom_id b
      exact (congrArg (fun w => (Pi.π B i).hom w) h).trans (piIsoPi_inv_apply B t i)
  | negSucc i =>
      have e : 𝟙 (A (Int.negSucc i)) = 0 := (hA _ (by omega)).eq_of_src _ _
      exact (ConcreteCategory.congr_hom e (a (Int.negSucc i))).symm

end AddCommGrpCat

namespace CategoryTheory.ShortComplex

open AddCommGrpCat

private theorem exists_preimage_of_homologyπ_eq_zero
    (S : ShortComplex AddCommGrpCat.{u}) (z : S.cycles) (hz : S.homologyπ.hom z = 0) :
    ∃ y : S.X₁, S.toCycles.hom y = z := by
  let T := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
  have hT : T.Exact := T.exact_of_g_is_cokernel S.homologyIsCokernel
  exact T.ab_exact_iff.mp hT z hz

/-- Solve the horizontal and preceding-column equations using exactness of the three
horizontal homology terms. If `M.g z = 0` and `N.f zNext + right.τ₂ z = 0`, then
`M.f y + left.τ₂ w = z` for some `y` and some `w` with `L.g w = 0`. -/
theorem exists_two_column_correction {L M N : ShortComplex AddCommGrpCat.{u}}
    (left : L ⟶ M) (right : M ⟶ N)
    (hzero : homologyMap left ≫ homologyMap right = 0)
    (hex : (ShortComplex.mk (homologyMap left) (homologyMap right) hzero).Exact)
    (z : M.X₂) (zNext : N.X₁) (hz : M.g.hom z = 0)
    (hnext : N.f.hom zNext + right.τ₂.hom z = 0) :
    ∃ w : L.X₂, ∃ y : M.X₁, L.g.hom w = 0 ∧ M.f.hom y + left.τ₂.hom w = z := by
  let c : M.cycles := M.abCyclesIso.inv.hom ⟨z, hz⟩
  have hc : M.iCycles.hom c = z := M.abCyclesIso_inv_apply_iCycles ⟨z, hz⟩
  have hnext' : right.τ₂.hom z = -N.f.hom zNext := by
    have h := congrArg (fun t : N.X₂ => t - N.f.hom zNext) hnext
    simpa only [add_sub_cancel_left, zero_sub] using h
  have hboundary : (cyclesMap right).hom c = N.toCycles.hom (-zNext) := by
    apply (AddCommGrpCat.mono_iff_injective N.iCycles).mp inferInstance
    calc
      _ = right.τ₂.hom (M.iCycles.hom c) := ConcreteCategory.congr_hom (cyclesMap_i right) c
      _ = N.f.hom (-zNext) := by rw [hc, hnext', map_neg]
      _ = N.iCycles.hom (N.toCycles.hom (-zNext)) :=
        (ConcreteCategory.congr_hom N.toCycles_i (-zNext)).symm
  have hclass : (homologyMap right).hom (M.homologyπ.hom c) = 0 := by
    calc
      _ = N.homologyπ.hom ((cyclesMap right).hom c) :=
        ConcreteCategory.congr_hom (homologyπ_naturality right) c
      _ = N.homologyπ.hom (N.toCycles.hom (-zNext)) := congrArg N.homologyπ.hom hboundary
      _ = 0 := ConcreteCategory.congr_hom N.toCycles_comp_homologyπ (-zNext)
  obtain ⟨b, hb⟩ := (ShortComplex.mk (homologyMap left) (homologyMap right) hzero).ab_exact_iff.mp
    hex (M.homologyπ.hom c) hclass
  obtain ⟨w, hw⟩ := (AddCommGrpCat.epi_iff_surjective L.homologyπ).mp inferInstance b
  have hmap : M.homologyπ.hom ((cyclesMap left).hom w) = M.homologyπ.hom c := by
    calc
      _ = (homologyMap left).hom (L.homologyπ.hom w) :=
        (ConcreteCategory.congr_hom (homologyπ_naturality left) w).symm
      _ = _ := (congrArg (homologyMap left).hom hw).trans hb
  obtain ⟨y, hy⟩ := exists_preimage_of_homologyπ_eq_zero M
    (c - (cyclesMap left).hom w) (by rw [map_sub, hmap, sub_self])
  have hread : M.iCycles.hom ((cyclesMap left).hom w) = left.τ₂.hom (L.iCycles.hom w) :=
    ConcreteCategory.congr_hom (cyclesMap_i left) w
  have hprim : M.f.hom y = z - left.τ₂.hom (L.iCycles.hom w) := by
    calc
      _ = M.iCycles.hom (M.toCycles.hom y) := (ConcreteCategory.congr_hom M.toCycles_i y).symm
      _ = M.iCycles.hom (c - (cyclesMap left).hom w) := congrArg M.iCycles.hom hy
      _ = _ := by rw [map_sub, hc, hread]
  exact ⟨L.iCycles.hom w, y, ConcreteCategory.congr_hom L.iCycles_g w,
    (sub_eq_iff_eq_add.mp hprim.symm).symm⟩

/-- Three consecutive terms of a product total. The column complexes are indexed by
total degree, and `vertical` is a family of maps between adjacent columns. -/
structure ProductTailCoordinates (S : ShortComplex AddCommGrpCat.{u}) (n : ℤ) where
  column : ℤ → CochainComplex AddCommGrpCat.{u} ℤ
  column_zero : ∀ p : ℤ, p < 0 → ∀ j : ℤ, IsZero ((column p).X j)
  vertical : (p p' : ℤ) → p + 1 = p' → (i j : ℤ) → i + 1 = j →
    ((column p).X i ⟶ (column p').X j)
  χ₁ : S.X₁ ≅ ∏ᶜ (fun p : ℕ => (column (p : ℤ)).X (n - 1))
  χ₂ : S.X₂ ≅ ∏ᶜ (fun p : ℕ => (column (p : ℤ)).X n)
  χ₃ : S.X₃ ≅ ∏ᶜ (fun p : ℕ => (column (p : ℤ)).X (n + 1))
  f_coordinate : ∀ (p p' : ℤ) (hp : p' + 1 = p) (x : S.X₁),
    productChartCoordinate (fun i => (column i).X n) χ₂ p (S.f.hom x) =
      ((column p).d (n - 1) n).hom
          (productChartCoordinate (fun i => (column i).X (n - 1)) χ₁ p x) +
        (vertical p' p hp (n - 1) n (by omega)).hom
          (productChartCoordinate (fun i => (column i).X (n - 1)) χ₁ p' x)
  g_coordinate : ∀ (p p' : ℤ) (hp : p' + 1 = p) (x : S.X₂),
    productChartCoordinate (fun i => (column i).X (n + 1)) χ₃ p (S.g.hom x) =
      ((column p).d n (n + 1)).hom (productChartCoordinate (fun i => (column i).X n) χ₂ p x) +
        (vertical p' p hp n (n + 1) rfl).hom
          (productChartCoordinate (fun i => (column i).X n) χ₂ p' x)

namespace ProductTailCoordinates

variable {S : ShortComplex AddCommGrpCat.{u}} {n : ℤ} (P : S.ProductTailCoordinates n)

abbrev coordinate₁ (p : ℤ) : S.X₁ →+ (P.column p).X (n - 1) :=
  productChartCoordinate (fun i => (P.column i).X (n - 1)) P.χ₁ p

abbrev coordinate₂ (p : ℤ) : S.X₂ →+ (P.column p).X n :=
  productChartCoordinate (fun i => (P.column i).X n) P.χ₂ p

abbrev coordinate₃ (p : ℤ) : S.X₃ →+ (P.column p).X (n + 1) :=
  productChartCoordinate (fun i => (P.column i).X (n + 1)) P.χ₃ p

abbrev tail₁ : ℤ → AddSubgroup S.X₁ :=
  productTailFiltration (fun p : ℕ => (P.column (p : ℤ)).X (n - 1)) P.χ₁

abbrev tail₂ : ℤ → AddSubgroup S.X₂ :=
  productTailFiltration (fun p : ℕ => (P.column (p : ℤ)).X n) P.χ₂

/-- The preceding, current and following horizontal short complexes in one row,
together with their row maps. Their middle components are the maps `vertical`
between adjacent columns. -/
structure HorizontalRow (s : ℤ) where
  left : (P.column (s - 1)).sc' (n - 2) (n - 1) n ⟶ (P.column s).sc' (n - 1) n (n + 1)
  right : (P.column s).sc' (n - 1) n (n + 1) ⟶ (P.column (s + 1)).sc' n (n + 1) (n + 2)
  left_τ₂ : left.τ₂ = P.vertical (s - 1) s (by omega) (n - 1) n (by omega)
  right_τ₂ : right.τ₂ = P.vertical s (s + 1) rfl n (n + 1) rfl
  zero : homologyMap left ≫ homologyMap right = 0

variable {P} in
/-- The original row on horizontal homology. -/
abbrev HorizontalRow.homologyShortComplex {s : ℤ} (R : P.HorizontalRow s) :=
  ShortComplex.mk (homologyMap R.left) (homologyMap R.right) R.zero

/-- The one-step product-tail correction. If all rows are exact on horizontal homology,
every cocycle `z` in the tail from column `s` has an element `x` of the tail from column
`s - 1` such that `z - S.f x` lies in the tail from column `s + 1`. -/
theorem one_step (rows : ∀ s : ℤ, P.HorizontalRow s)
    (hex : ∀ s : ℤ, (rows s).homologyShortComplex.Exact)
    (s : ℤ) (z : S.X₂) (hz : z ∈ P.tail₂ s) (hdz : S.g.hom z = 0) :
    ∃ x ∈ P.tail₁ (s - 1), z - S.f.hom x ∈ P.tail₂ (s + 1) := by
  have hzBefore : ∀ p : ℤ, p < s → P.coordinate₂ p z = 0 :=
    (mem_productTailFiltration_iff_integer_coordinates (fun i => (P.column i).X n) P.χ₂ s z).mp hz
  have hcycle : ((P.column s).d n (n + 1)).hom (P.coordinate₂ s z) = 0 := by
    have h := P.g_coordinate s (s - 1) (by omega) z
    simpa only [hdz, map_zero, hzBefore (s - 1) (by omega), add_zero] using h.symm
  have hnext :
      ((P.column (s + 1)).sc' n (n + 1) (n + 2)).f.hom (P.coordinate₂ (s + 1) z) +
        (rows s).right.τ₂.hom (P.coordinate₂ s z) = 0 := by
    rw [(rows s).right_τ₂]
    change ((P.column (s + 1)).d n (n + 1)).hom (P.coordinate₂ (s + 1) z) +
      (P.vertical s (s + 1) rfl n (n + 1) rfl).hom (P.coordinate₂ s z) = 0
    have h := P.g_coordinate (s + 1) s rfl z
    simpa only [hdz, map_zero] using h.symm
  obtain ⟨w, y, hw, hy⟩ := exists_two_column_correction
    (rows s).left (rows s).right (rows s).zero (hex s)
    (P.coordinate₂ s z) (P.coordinate₂ (s + 1) z) hcycle hnext
  let a : (p : ℤ) → (P.column p).X (n - 1) :=
    Function.update (Function.update (fun _ => 0) s y) (s - 1) w
  obtain ⟨x, hx⟩ := exists_productChartPoint (fun p => (P.column p).X (n - 1)) P.χ₁
    (fun p hp => P.column_zero p hp (n - 1)) a
  have hxBefore (p : ℤ) (hp : p < s - 1) : P.coordinate₁ p x = 0 := by
    rw [hx]
    simp only [a, Function.update_of_ne (show p ≠ s - 1 by omega),
      Function.update_of_ne (show p ≠ s by omega)]
  have hxPrev : P.coordinate₁ (s - 1) x = w := by
    simpa only [a, Function.update_self] using hx (s - 1)
  have hxAt : P.coordinate₁ s x = y := by
    rw [hx]
    simp only [a, Function.update_of_ne (show s ≠ s - 1 by omega), Function.update_self]
  have hw' : ((P.column (s - 1)).d (n - 1) n).hom w = 0 := hw
  have hy' : ((P.column s).d (n - 1) n).hom y +
      (P.vertical (s - 1) s (by omega) (n - 1) n (by omega)).hom w = P.coordinate₂ s z := by
    rw [(rows s).left_τ₂] at hy
    change ((P.column s).d (n - 1) n).hom y +
      (P.vertical (s - 1) s (by omega) (n - 1) n (by omega)).hom w = P.coordinate₂ s z at hy
    exact hy
  refine ⟨x, (mem_productTailFiltration_iff_integer_coordinates
    (fun i => (P.column i).X (n - 1)) P.χ₁ (s - 1) x).mpr hxBefore, ?_⟩
  apply (mem_productTailFiltration_iff_integer_coordinates
    (fun i => (P.column i).X n) P.χ₂ (s + 1) (z - S.f.hom x)).mpr
  intro p hp
  rcases lt_trichotomy p (s - 1) with h | rfl | h
  · simp only [map_sub, P.f_coordinate p (p - 1) (by omega) x, hxBefore p h,
      hxBefore (p - 1) (by omega), hzBefore p (by omega), map_zero, zero_add, sub_zero]
  · simp only [map_sub, P.f_coordinate (s - 1) (s - 1 - 1) (by omega) x, hxPrev,
      hxBefore (s - 1 - 1) (by omega), hzBefore (s - 1) (by omega), hw', map_zero,
      zero_add, sub_zero]
  · have e : p = s := by omega
    subst p
    simp only [map_sub, P.f_coordinate s (s - 1) (by omega) x, hxAt, hxPrev, hy', sub_self]

/-- The original differential preserves the product tails by its two coordinate readouts. -/
theorem map_tail (s : ℤ) {x : S.X₁} (hx : x ∈ P.tail₁ s) :
    S.f.hom x ∈ P.tail₂ s := by
  have hxBefore : ∀ p : ℤ, p < s → P.coordinate₁ p x = 0 :=
    (mem_productTailFiltration_iff_integer_coordinates (fun i => (P.column i).X (n - 1))
      P.χ₁ s x).mp hx
  apply (mem_productTailFiltration_iff_integer_coordinates
    (fun i => (P.column i).X n) P.χ₂ s (S.f.hom x)).mpr
  intro p hp
  simp only [P.f_coordinate p (p - 1) (by omega) x, hxBefore p hp,
    hxBefore (p - 1) (by omega), map_zero, add_zero]

/-- Completeness and separatedness of the product tails turn the one-step
corrections into exactness. -/
theorem exact_of_horizontal_rows (rows : ∀ s : ℤ, P.HorizontalRow s)
    (hex : ∀ s : ℤ, (rows s).homologyShortComplex.Exact) : S.Exact :=
  S.ab_exact_of_complete_filtered_corrections P.tail₁ P.tail₂
    (productTailFiltration_antitone _ P.χ₁) (productTailFiltration_antitone _ P.χ₂)
    (fun s _ hx => P.map_tail s hx) (productTailFiltration_isComplete _ P.χ₁)
    (productTailFiltration_iInf _ P.χ₂) (productTailFiltration_exhaustive _ P.χ₂)
    (P.one_step rows hex)

end ProductTailCoordinates

end CategoryTheory.ShortComplex
