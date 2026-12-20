/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.PositiveDiskPairSingle
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Positive-degree disk-pair deformation

The first exterior inclusion and second exterior projection give a chain homotopy from
the identity to the interior projector. The complete product decomposition supplies the
middle equation; the two extreme equations and zero high degrees supply the others.

\(E_d(K)\simeq G_d(M,N)[1]\), for \(d>0\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (d : ℕ) [NeZero d] (M N : ModuleCat.{uM} R)

local notation "E" => positiveExteriorDiskPair R d M N

private def positiveDiskPairDeformationComponent (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel j i) : E.X i ⟶ E.X j := by
  change i + 1 = j at hij
  subst j
  cases i with
  | zero => exact positiveDiskPairOutgoingSection R d M N
  | succ i =>
    cases i with
    | zero => exact positiveDiskPairBoundaryRetraction R d M N
    | succ i => exact 0

private theorem positiveDiskPair_nullHomotopicMap_eq :
    Homotopy.nullHomotopicMap' (positiveDiskPairDeformationComponent R d M N) =
      𝟙 E - positiveDiskPairChainProjector R d M N := by
  apply HomologicalComplex.hom_ext
  intro i
  change (Homotopy.nullHomotopicMap' (positiveDiskPairDeformationComponent R d M N)).f i =
    𝟙 (E.X i) - (positiveDiskPairChainProjector R d M N).f i
  cases i with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
      (by intro l h; change l + 1 = 0 at h; omega),
      positiveDiskPairChainProjector_f_of_ne R d M N 0 (by decide)]
    simpa only [positiveDiskPairDeformationComponent, sub_zero] using
      positiveDiskPairOutgoingSection_d R d M N
  | succ i =>
    cases i with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f
        (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
        (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
        positiveDiskPairChainProjector_f_one]
      change E.d 1 0 ≫ positiveDiskPairOutgoingSection R d M N +
          positiveDiskPairBoundaryRetraction R d M N ≫ E.d 2 1 =
        𝟙 (E.X 1) -
          (positiveDiskPairInteriorReadout R d M N ≫ positiveDiskPairInteriorPoint R d M N)
      apply (eq_sub_iff_add_eq).2
      exact positiveDiskPair_middle_decomposition R d M N
    | succ i =>
      cases i with
      | zero =>
        rw [Homotopy.nullHomotopicMap'_f
          (show (ComplexShape.down ℕ).Rel 3 2 from rfl)
          (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
          positiveDiskPairChainProjector_f_of_ne R d M N 2 (by decide)]
        simpa only [positiveDiskPairDeformationComponent, zero_comp, add_zero, sub_zero] using
          positiveDiskPair_d_boundaryRetraction R d M N
      | succ n =>
        rw [Homotopy.nullHomotopicMap'_f
          (show (ComplexShape.down ℕ).Rel (n + 4) (n + 3) from rfl)
          (show (ComplexShape.down ℕ).Rel (n + 3) (n + 2) from rfl),
          positiveDiskPairChainProjector_f_of_ne R d M N (n + 3) (by omega)]
        simp only [positiveDiskPairDeformationComponent, comp_zero, zero_comp,
          add_zero, sub_zero]
        exact (positiveExteriorDiskPair_isZero_high R d M N n).eq_of_src _ _

/-- The exterior disk-pair identity is homotopic to the mixed chain projector.

\(\mathrm{id}_{E(K)}\simeq Q\).

Source: derived here. -/
def positiveDiskPairDeformation : Homotopy (𝟙 E) (positiveDiskPairChainProjector R d M N) :=
  (Homotopy.equivSubZero).symm (by
    rw [← positiveDiskPair_nullHomotopicMap_eq R d M N]
    exact Homotopy.nullHomotopy' (positiveDiskPairDeformationComponent R d M N))

/-- The exterior disk pair is chain-homotopy equivalent to its interior module in
degree one.

\(E(K)\simeq G_d[1]\).

Source: derived here. -/
def positiveDiskPairDeformationEquiv :
    HomotopyEquiv E (positiveDiskPairSingle R d M N) where
  hom := positiveDiskPairToSingle R d M N
  inv := positiveDiskPairFromSingle R d M N
  homotopyHomInvId := (positiveDiskPairDeformation R d M N).symm
  homotopyInvHomId := Homotopy.ofEq (positiveDiskPairFromSingle_toSingle R d M N)

end exteriorPower
