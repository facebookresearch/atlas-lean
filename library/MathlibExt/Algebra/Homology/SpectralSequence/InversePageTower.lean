/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Functor.OfSequence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialEventuallyConstant

/-!
# Inverse towers of actual spectral-sequence pages

When the incoming differential at a position vanishes, the successor page
embeds into the previous page through its actual cycles. These embeddings
form an inverse sequence. If outgoing differentials also vanish eventually,
the sequence has a limit and the corresponding stable-stage projection is
an isomorphism.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v w

namespace CategoryTheory.SpectralSequence

variable {D : Type u} [Category.{v} D] [Abelian D]
variable {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
variable (S : SpectralSequence D c r₀)

/-- The native successor-page object maps into the previous page's cycles
when the incoming differential vanishes. -/
def inversePageOfIncomingZero (r r' : ℤ) (i : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (hin : ((S.page r hr).sc i).f = 0) :
    (S.page r' (by omega)).X i ⟶ (S.page r hr).X i :=
  (S.iso r r' i hrr' hr).inv ≫
    (((S.page r hr).sc i).asIsoHomologyπ hin).inv ≫ (S.page r hr).iCycles i

/-- The inverse-page map preserves the original cycle inclusion through the
native page-homology and successor identifications. -/
@[reassoc]
theorem homologyπ_iso_inversePageOfIncomingZero (r r' : ℤ) (i : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (hin : ((S.page r hr).sc i).f = 0) :
    (S.page r hr).homologyπ i ≫ (S.iso r r' i hrr' hr).hom ≫
        S.inversePageOfIncomingZero r r' i hrr' hr hin =
      (S.page r hr).iCycles i := by
  dsimp only [inversePageOfIncomingZero]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change (((S.page r hr).sc i).asIsoHomologyπ hin).hom ≫
    (((S.page r hr).sc i).asIsoHomologyπ hin).inv ≫
      (S.page r hr).iCycles i = _
  exact Iso.hom_inv_id_assoc _ _

/-- The inverse-page map of a vanishing incoming differential is a monomorphism. -/
instance inversePageOfIncomingZero_mono (r r' : ℤ) (i : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (hin : ((S.page r hr).sc i).f = 0) :
    Mono (S.inversePageOfIncomingZero r r' i hrr' hr hin) := by
  dsimp only [inversePageOfIncomingZero]
  infer_instance

/-- If both adjacent differentials vanish, the actual inverse-page map is an isomorphism. -/
theorem isIso_inversePageOfIncomingZero (r r' : ℤ) (i : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (hin : ((S.page r hr).sc i).f = 0)
    (hout : ((S.page r hr).sc i).g = 0) :
    IsIso (S.inversePageOfIncomingZero r r' i hrr' hr hin) := by
  let _ : IsIso ((S.page r hr).iCycles i) :=
    ShortComplex.isIso_iCycles ((S.page r hr).sc i) hout
  dsimp only [inversePageOfIncomingZero]
  infer_instance

variable {S}
variable {T : SpectralSequence D c r₀}

/-- Actual spectral-sequence morphisms commute with the inverse-page embeddings. -/
@[reassoc]
theorem inversePageOfIncomingZero_naturality (φ : S ⟶ T) (r r' : ℤ) (i : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (hinS : ((S.page r hr).sc i).f = 0)
    (hinT : ((T.page r hr).sc i).f = 0) :
    S.inversePageOfIncomingZero r r' i hrr' hr hinS ≫ (φ.hom r hr).f i =
      (φ.hom r' (by omega)).f i ≫
        T.inversePageOfIncomingZero r r' i hrr' hr hinT := by
  apply (cancel_epi (S.iso r r' i hrr' hr).hom).1
  apply (cancel_epi ((S.page r hr).homologyπ i)).1
  rw [S.homologyπ_iso_inversePageOfIncomingZero_assoc r r' i hrr' hr hinS,
    ← φ.comm_assoc r r' i hrr' hr,
    HomologicalComplex.homologyπ_naturality_assoc,
    T.homologyπ_iso_inversePageOfIncomingZero r r' i hrr' hr hinT]
  exact (HomologicalComplex.cyclesMap_i (φ.hom r hr) i).symm

variable (S)

/-- The inverse sequence of actual pages, starting at `a`, at one position. -/
def inversePageTower (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0) : ℕᵒᵖ ⥤ D :=
  Functor.ofOpSequence (X := fun k : ℕ => (S.page (a + k) (by omega)).X i)
    (fun k => S.inversePageOfIncomingZero (a + k) (a + (k + 1 : ℕ)) i
      (by omega) (by omega) (hin k))

/-- The transition map of the inverse page tower from stage `k + 1` to stage `k` is the inverse-page
map at page `a + k`. -/
@[simp]
theorem inversePageTower_map_succ (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0) (k : ℕ) :
    (S.inversePageTower a ha i hin).map (homOfLE (Nat.le_succ k)).op =
      S.inversePageOfIncomingZero (a + k) (a + (k + 1 : ℕ)) i
        (by omega) (by omega) (hin k) := by
  exact Functor.ofOpSequence_map_homOfLE_succ _ k

/-- A genuine map of spectral sequences induces the corresponding inverse-page-tower map. -/
def inversePageTowerMap (φ : S ⟶ T) (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hinS : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (hinT : ∀ k : ℕ, ((T.page (a + k) (by omega)).sc i).f = 0) :
    S.inversePageTower a ha i hinS ⟶ T.inversePageTower a ha i hinT :=
  NatTrans.ofOpSequence (fun k => (φ.hom (a + k) (by omega)).f i) (fun k => by
    rw [inversePageTower_map_succ, inversePageTower_map_succ]
    exact inversePageOfIncomingZero_naturality φ (a + k) (a + (k + 1 : ℕ)) i
      (by omega) (by omega) (hinS k) (hinT k))

/-- The identity of a spectral sequence induces the identity of its inverse page tower. -/
@[simp]
theorem inversePageTowerMap_id (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0) :
    S.inversePageTowerMap (𝟙 S) a ha i hin hin = 𝟙 _ := by
  ext k
  rfl

/-- The inverse-page-tower map of a composite is the composite of the inverse-page-tower maps. -/
@[reassoc]
theorem inversePageTowerMap_comp {U : SpectralSequence D c r₀}
    (φ : S ⟶ T) (ψ : T ⟶ U) (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hinS : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (hinT : ∀ k : ℕ, ((T.page (a + k) (by omega)).sc i).f = 0)
    (hinU : ∀ k : ℕ, ((U.page (a + k) (by omega)).sc i).f = 0) :
    S.inversePageTowerMap (φ ≫ ψ) a ha i hinS hinU =
      S.inversePageTowerMap φ a ha i hinS hinT ≫
        T.inversePageTowerMap ψ a ha i hinT hinU := by
  ext k
  rfl

/-- Eventual outgoing vanishing gives a limit of the actual inverse page tower. -/
theorem inversePageTower_hasLimit (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (N : ℕ) (hout : ∀ k : ℕ, N ≤ k → ((S.page (a + k) (by omega)).sc i).g = 0) :
    HasLimit (S.inversePageTower a ha i hin) :=
  Functor.hasLimit_of_eventually_transition_iso (S.inversePageTower a ha i hin) N
    (fun k hk => by
      rw [inversePageTower_map_succ]
      exact S.isIso_inversePageOfIncomingZero (a + k) (a + (k + 1 : ℕ)) i
        (by omega) (by omega) (hin k) (hout k hk))

/-- The infinity term is the chosen limit of the actual inverse page tower. -/
abbrev inversePageInfinity (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    [HasLimit (S.inversePageTower a ha i hin)] : D :=
  limit (S.inversePageTower a ha i hin)

/-- Actual infinity projections commute with the actual inverse-page embeddings. -/
@[reassoc]
theorem inversePageInfinity_π_succ (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    [HasLimit (S.inversePageTower a ha i hin)] (k : ℕ) :
    limit.π (S.inversePageTower a ha i hin) (op (k + 1)) ≫
        S.inversePageOfIncomingZero (a + k) (a + (k + 1 : ℕ)) i
          (by omega) (by omega) (hin k) =
      limit.π (S.inversePageTower a ha i hin) (op k) := by
  rw [← S.inversePageTower_map_succ a ha i hin k]
  exact limit.w (S.inversePageTower a ha i hin) (homOfLE (Nat.le_succ k)).op

/-- A stable-stage projection identifies that actual infinity term with the actual page. -/
def inversePageInfinityIsoAt (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (N : ℕ) (hout : ∀ k : ℕ, N ≤ k → ((S.page (a + k) (by omega)).sc i).g = 0)
    [HasLimit (S.inversePageTower a ha i hin)] :
    S.inversePageInfinity a ha i hin ≅ (S.page (a + N) (by omega)).X i :=
  Functor.sequentialLimitIsoAtOfEventuallyTransitionIso (S.inversePageTower a ha i hin) N
    (fun k hk => by
      rw [inversePageTower_map_succ]
      exact S.isIso_inversePageOfIncomingZero (a + k) (a + (k + 1 : ℕ)) i
        (by omega) (by omega) (hin k) (hout k hk))

/-- The forward map of `inversePageInfinityIsoAt` is the limit projection to stage `N`. -/
@[simp]
theorem inversePageInfinityIsoAt_hom (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (N : ℕ) (hout : ∀ k : ℕ, N ≤ k → ((S.page (a + k) (by omega)).sc i).g = 0)
    [HasLimit (S.inversePageTower a ha i hin)] :
    (S.inversePageInfinityIsoAt a ha i hin N hout).hom =
      limit.π (S.inversePageTower a ha i hin) (op N) := rfl

/-- The infinity map is the native limit map induced by the actual page maps. -/
def inversePageInfinityMap (φ : S ⟶ T) (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hinS : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (hinT : ∀ k : ℕ, ((T.page (a + k) (by omega)).sc i).f = 0)
    [HasLimit (S.inversePageTower a ha i hinS)]
    [HasLimit (T.inversePageTower a ha i hinT)] :
    S.inversePageInfinity a ha i hinS ⟶ T.inversePageInfinity a ha i hinT :=
  limMap (S.inversePageTowerMap φ a ha i hinS hinT)

/-- Stable-stage projections commute with the genuine infinity map. -/
@[reassoc]
theorem inversePageInfinityIsoAt_naturality (φ : S ⟶ T) (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hinS : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (hinT : ∀ k : ℕ, ((T.page (a + k) (by omega)).sc i).f = 0)
    (N : ℕ)
    (houtS : ∀ k : ℕ, N ≤ k → ((S.page (a + k) (by omega)).sc i).g = 0)
    (houtT : ∀ k : ℕ, N ≤ k → ((T.page (a + k) (by omega)).sc i).g = 0)
    [HasLimit (S.inversePageTower a ha i hinS)]
    [HasLimit (T.inversePageTower a ha i hinT)] :
    S.inversePageInfinityMap φ a ha i hinS hinT ≫
        (T.inversePageInfinityIsoAt a ha i hinT N houtT).hom =
      (S.inversePageInfinityIsoAt a ha i hinS N houtS).hom ≫ (φ.hom (a + N) (by omega)).f i := by
  dsimp only [inversePageInfinityMap, inversePageInfinityIsoAt]
  rw [Functor.sequentialLimitIsoAtOfEventuallyTransitionIso_hom,
    Functor.sequentialLimitIsoAtOfEventuallyTransitionIso_hom]
  have h := limMap_π (S.inversePageTowerMap φ a ha i hinS hinT) (op N)
  have hcomponent : (S.inversePageTowerMap φ a ha i hinS hinT).app (op N) =
      (φ.hom (a + N) (by omega)).f i := rfl
  rw [hcomponent] at h
  exact h

end CategoryTheory.SpectralSequence

end
