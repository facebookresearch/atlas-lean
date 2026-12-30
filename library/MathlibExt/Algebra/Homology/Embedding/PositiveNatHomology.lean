/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Embedding.PositiveNat
public import MathlibExt.Algebra.Homology.ChainComplex.HomologyZero
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Homology of a positive chain restriction

Restrict a nonnegative chain complex by n↦n+1. In every positive
restricted degree, homology is the original homology one degree higher.
At restricted degree zero this identification requires the original
outgoing differential d_1 : K_1→K_0 to vanish.
The results only need zero morphisms and homology in the category;
the abelian case is a special case.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  (K : ChainComplex C ℕ)

/-- For a chain complex `K` with `K.d 1 0 = 0` in a category with zero morphisms and homology
(for instance an abelian category), homology data on `K₂ → K₁ → K₀` have cycle object `K₁`,
homology object `H₀(K restricted along n ↦ n+1)` and quotient map given by the restriction's
degree-zero class map. -/
def positiveRestrictionZeroData (h : K.d 1 0 = 0) :
    (K.sc' 2 1 0).LeftHomologyData := by
  let P := K.restriction ChainComplex.kernelTailEmbedding
  exact ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork (K.sc' 2 1 0) h
    (homologyZeroCofork P) (homologyZeroCoforkIsColimit P)

/-- For a chain complex `K` indexed by `ℕ` with `K.d 1 0 = 0` in a category with zero morphisms
and homology (for instance an abelian category),
`H₀(K restricted along n ↦ n+1)` is canonically isomorphic to `H₁(K)`. -/
def positiveRestrictionHomologyZeroIso (h : K.d 1 0 = 0) :
    (K.restriction ChainComplex.kernelTailEmbedding).homology 0 ≅ K.homology 1 :=
  (positiveRestrictionZeroData K h).homologyIso.symm ≪≫
    (K.homologyIsoSc' 2 1 0 (by simp) (by simp)).symm

/--
Let K be a nonnegative chain complex in a category C with zero morphisms and homology (for
instance an abelian category) and let e(n)=n+1 be the positive-degree embedding. For every n∈ℕ,
H_{n+1}(K.restriction e) ≅ H_{n+2}(K). These degrees retain both adjacent differentials of K, so
no condition on K.d 1 0 is required.
-/
def positiveRestrictionHomologySuccIso (n : ℕ) :
    (K.restriction ChainComplex.kernelTailEmbedding).homology (n + 1) ≅ K.homology (n + 2) :=
  K.restrictionHomologyIso ChainComplex.kernelTailEmbedding
    (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl))
    (show ChainComplex.kernelTailEmbedding.f (n + 2) = n + 3 from rfl)
    (show ChainComplex.kernelTailEmbedding.f (n + 1) = n + 2 from rfl)
    (show ChainComplex.kernelTailEmbedding.f n = n + 1 from rfl)
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 3) (n + 2) from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))

/--
Let K be a nonnegative chain complex in a category C with zero morphisms and homology (for
instance an abelian category) and let e(n)=n+1 be the positive-degree embedding. If K.d 1 0 = 0,
the positive restriction shifts all homology degrees by one: Hₙ(K.restriction e) ≅ H_{n+1}(K)
for every n∈ℕ, including n=0.
-/
def positiveRestrictionHomologyIso (h : K.d 1 0 = 0) : ∀ n : ℕ,
    (K.restriction ChainComplex.kernelTailEmbedding).homology n ≅ K.homology (n + 1)
  | 0 => positiveRestrictionHomologyZeroIso K h
  | n + 1 => positiveRestrictionHomologySuccIso K n

/-- For a chain complex `K` with `K.d 1 0 = 0` in a category with zero morphisms and homology
(for instance an abelian category), the positive restriction's zero cycles are canonically
isomorphic to `Z₁(K)`. -/
def positiveRestrictionCyclesZeroIso (h : K.d 1 0 = 0) :
    (K.restriction ChainComplex.kernelTailEmbedding).cycles 0 ≅ K.cycles 1 :=
  ChainComplex.cycles₀Iso (K.restriction kernelTailEmbedding) ≪≫
    (positiveRestrictionZeroData K h).cyclesIso.symm ≪≫
      (K.cyclesIsoSc' 2 1 0 (by simp) (by simp)).symm

/-- For a chain complex `K` with `K.d 1 0 = 0` in a category with zero morphisms and homology
(for instance an abelian category), restriction along `n ↦ n+1` gives
`Zₙ(K restricted) ≅ Z_{n+1}(K)` for every `n : ℕ`, including zero. -/
def positiveRestrictionCyclesIso (h : K.d 1 0 = 0) : ∀ n : ℕ,
    (K.restriction ChainComplex.kernelTailEmbedding).cycles n ≅ K.cycles (n + 1)
  | 0 => positiveRestrictionCyclesZeroIso K h
  | n + 1 =>
      K.restrictionCyclesIso ChainComplex.kernelTailEmbedding (n + 1) n (by simp)
        (show ChainComplex.kernelTailEmbedding.f (n + 1) = n + 2 from rfl)
        (show ChainComplex.kernelTailEmbedding.f n = n + 1 from rfl) (by simp)

/-- For a chain complex `K` with `K.d 1 0 = 0` in a category with zero morphisms and homology
(for instance an abelian category), the comparison `Zₙ(K restricted along n ↦ n+1) ≅ Z_{n+1}(K)`
commutes with inclusions into `K_{n+1}`. -/
@[reassoc]
theorem positiveRestrictionCyclesIso_i (h : K.d 1 0 = 0) (n : ℕ) :
    (positiveRestrictionCyclesIso K h n).hom ≫ K.iCycles (n + 1) =
      (K.restriction ChainComplex.kernelTailEmbedding).iCycles n := by
  cases n with
  | zero =>
      let P := K.restriction ChainComplex.kernelTailEmbedding
      let D := positiveRestrictionZeroData K h
      let e := K.cyclesIsoSc' 2 1 0 (by simp) (by simp)
      let a : P.cycles 0 ⟶ K.X 1 := (ChainComplex.cycles₀Iso P).hom
      have he : e.inv ≫ K.iCycles 1 = (K.sc' 2 1 0).iCycles :=
        HomologicalComplex.cyclesIsoSc'_inv_iCycles K 2 1 0 (by simp) (by simp)
      have hD : D.cyclesIso.inv ≫ (K.sc' 2 1 0).iCycles = 𝟙 (K.X 1) :=
        D.cyclesIso_inv_comp_iCycles
      change (a ≫ (D.cyclesIso.inv ≫ e.inv)) ≫ K.iCycles 1 = P.iCycles 0
      have h₁ : (a ≫ (D.cyclesIso.inv ≫ e.inv)) ≫ K.iCycles 1 =
          a ≫ ((D.cyclesIso.inv ≫ e.inv) ≫ K.iCycles 1) :=
        Category.assoc a (D.cyclesIso.inv ≫ e.inv) (K.iCycles 1)
      have h₂ : a ≫ ((D.cyclesIso.inv ≫ e.inv) ≫ K.iCycles 1) =
          a ≫ (D.cyclesIso.inv ≫ (e.inv ≫ K.iCycles 1)) :=
        congrArg (fun z => a ≫ z) (Category.assoc D.cyclesIso.inv e.inv (K.iCycles 1))
      have h₃ : a ≫ (D.cyclesIso.inv ≫ (e.inv ≫ K.iCycles 1)) =
          a ≫ (D.cyclesIso.inv ≫ (K.sc' 2 1 0).iCycles) :=
        congrArg (fun z => a ≫ (D.cyclesIso.inv ≫ z)) he
      have h₄ : a ≫ (D.cyclesIso.inv ≫ (K.sc' 2 1 0).iCycles) = a ≫ 𝟙 (K.X 1) :=
        congrArg (fun z => a ≫ z) hD
      have h₅ : a ≫ 𝟙 (K.X 1) = a := Category.comp_id a
      have h₆ : a = (show P.cycles 0 ⟶ K.X 1 from P.iCycles 0) := rfl
      exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))
  | succ n =>
      have hn := K.restrictionCyclesIso_hom_iCycles ChainComplex.kernelTailEmbedding
        (n + 1) n (by simp)
        (show ChainComplex.kernelTailEmbedding.f (n + 1) = n + 2 from rfl)
        (show ChainComplex.kernelTailEmbedding.f n = n + 1 from rfl) (by simp)
      change (K.restrictionCyclesIso ChainComplex.kernelTailEmbedding (n + 1) n (by simp)
        (show ChainComplex.kernelTailEmbedding.f (n + 1) = n + 2 from rfl)
        (show ChainComplex.kernelTailEmbedding.f n = n + 1 from rfl) (by simp)).hom ≫
          K.iCycles (n + 2) =
        (K.restriction ChainComplex.kernelTailEmbedding).iCycles (n + 1) ≫ 𝟙 (K.X (n + 2)) at hn
      exact hn.trans (Category.comp_id _)

private theorem cycles₀_homologyZeroClass (P : ChainComplex C ℕ) :
    (ChainComplex.cycles₀Iso P).hom ≫ homologyZeroClass P = P.homologyπ 0 := by
  change P.iCycles 0 ≫ (P.pOpcycles 0 ≫ P.isoHomologyι₀.inv) = P.homologyπ 0
  rw [← Category.assoc, ← P.homology_π_ι 0]
  change (P.homologyπ 0 ≫ P.isoHomologyι₀.hom) ≫ P.isoHomologyι₀.inv = P.homologyπ 0
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For a chain complex `K` with `K.d 1 0 = 0` in a category with zero morphisms and homology
(for instance an abelian category), the cycle and homology comparisons for restriction along
`n ↦ n+1` commute with the quotient maps `Zₙ(K restricted) → Hₙ(K restricted)` and
`Z_{n+1}(K) → H_{n+1}(K)`. -/
@[reassoc]
theorem positiveRestrictionHomologyIso_π (h : K.d 1 0 = 0) (n : ℕ) :
    (positiveRestrictionCyclesIso K h n).hom ≫ K.homologyπ (n + 1) =
      (K.restriction ChainComplex.kernelTailEmbedding).homologyπ n ≫
        (positiveRestrictionHomologyIso K h n).hom := by
  cases n with
  | zero =>
      let P := K.restriction ChainComplex.kernelTailEmbedding
      let S := K.sc' 2 1 0
      let D := positiveRestrictionZeroData K h
      let eC := K.cyclesIsoSc' 2 1 0 (by simp) (by simp)
      let eH := K.homologyIsoSc' 2 1 0 (by simp) (by simp)
      have h₁ : eC.inv ≫ K.homologyπ 1 = S.homologyπ ≫ eH.inv :=
        (HomologicalComplex.π_homologyIsoSc'_inv K 2 1 0 (by simp) (by simp)).symm
      have h₂ : D.cyclesIso.inv ≫ S.homologyπ = D.π ≫ D.homologyIso.inv :=
        D.π_comp_homologyIso_inv.symm
      have h₃ : (ChainComplex.cycles₀Iso P).hom ≫ D.π = P.homologyπ 0 := by
        change (ChainComplex.cycles₀Iso P).hom ≫ homologyZeroClass P = P.homologyπ 0
        exact cycles₀_homologyZeroClass P
      let a := (ChainComplex.cycles₀Iso P).hom
      change (a ≫ (D.cyclesIso.inv ≫ eC.inv)) ≫ K.homologyπ 1 =
        P.homologyπ 0 ≫ (D.homologyIso.inv ≫ eH.inv)
      calc
        _ = a ≫ ((D.cyclesIso.inv ≫ eC.inv) ≫ K.homologyπ 1) :=
          Category.assoc a _ _
        _ = a ≫ (D.cyclesIso.inv ≫ (eC.inv ≫ K.homologyπ 1)) :=
          congrArg (fun z => a ≫ z) (Category.assoc _ _ _)
        _ = a ≫ (D.cyclesIso.inv ≫ (S.homologyπ ≫ eH.inv)) :=
          congrArg (fun z => a ≫ (D.cyclesIso.inv ≫ z)) h₁
        _ = a ≫ ((D.cyclesIso.inv ≫ S.homologyπ) ≫ eH.inv) :=
          congrArg (fun z => a ≫ z) (Category.assoc _ _ _).symm
        _ = a ≫ ((D.π ≫ D.homologyIso.inv) ≫ eH.inv) :=
          congrArg (fun z => a ≫ (z ≫ eH.inv)) h₂
        _ = a ≫ (D.π ≫ (D.homologyIso.inv ≫ eH.inv)) :=
          congrArg (fun z => a ≫ z) (Category.assoc _ _ _)
        _ = (a ≫ D.π) ≫ (D.homologyIso.inv ≫ eH.inv) :=
          (Category.assoc _ _ _).symm
        _ = P.homologyπ 0 ≫ (D.homologyIso.inv ≫ eH.inv) :=
          congrArg (fun z => z ≫ (D.homologyIso.inv ≫ eH.inv)) h₃
  | succ n =>
      simpa only [positiveRestrictionCyclesIso, positiveRestrictionHomologyIso,
        positiveRestrictionHomologySuccIso] using
        (K.homologyπ_restrictionHomologyIso_hom ChainComplex.kernelTailEmbedding
          (n + 2) (n + 1) n (by simp) (by simp)
          (show ChainComplex.kernelTailEmbedding.f (n + 2) = n + 3 from rfl)
          (show ChainComplex.kernelTailEmbedding.f (n + 1) = n + 2 from rfl)
          (show ChainComplex.kernelTailEmbedding.f n = n + 1 from rfl)
          (by simp) (by simp)).symm

/-- A chain map `f : K → L` between complexes with zero differentials `K.d 1 0` and `L.d 1 0`,
in a category with zero morphisms and homology (for instance an abelian category), commutes with
the positive-restriction isomorphisms `Zₙ(K restricted) ≅ Z_{n+1}(K)` and
`Zₙ(L restricted) ≅ Z_{n+1}(L)`. -/
theorem positiveRestrictionCyclesIso_naturality {K L : ChainComplex C ℕ}
    (f : K ⟶ L) (hK : K.d 1 0 = 0) (hL : L.d 1 0 = 0) (n : ℕ) :
    HomologicalComplex.cyclesMap (HomologicalComplex.restrictionMap f kernelTailEmbedding) n ≫
        (positiveRestrictionCyclesIso L hL n).hom =
      (positiveRestrictionCyclesIso K hK n).hom ≫ HomologicalComplex.cyclesMap f (n + 1) := by
  apply (cancel_mono (L.iCycles (n + 1))).mp
  let T := HomologicalComplex.restrictionMap f kernelTailEmbedding
  have hLeft := (Category.assoc _ _ _).trans
    ((congrArg (fun z => HomologicalComplex.cyclesMap T n ≫ z)
      (positiveRestrictionCyclesIso_i L hL n)).trans
        (HomologicalComplex.cyclesMap_i T n))
  have hRight := (Category.assoc _ _ _).trans
    ((congrArg (fun z => (positiveRestrictionCyclesIso K hK n).hom ≫ z)
      (HomologicalComplex.cyclesMap_i f (n + 1))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun z => z ≫ f.f (n + 1))
            (positiveRestrictionCyclesIso_i K hK n))))
  exact hLeft.trans hRight.symm

/-- A chain map `f : K → L` between complexes with zero differentials `K.d 1 0` and `L.d 1 0`,
in a category with zero morphisms and homology (for instance an abelian category), commutes with
the positive-restriction isomorphisms `Hₙ(K restricted) ≅ H_{n+1}(K)` and
`Hₙ(L restricted) ≅ H_{n+1}(L)`. -/
theorem positiveRestrictionHomologyIso_naturality {K L : ChainComplex C ℕ}
    (f : K ⟶ L) (hK : K.d 1 0 = 0) (hL : L.d 1 0 = 0) (n : ℕ) :
    HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap f kernelTailEmbedding) n ≫
        (positiveRestrictionHomologyIso L hL n).hom =
      (positiveRestrictionHomologyIso K hK n).hom ≫ HomologicalComplex.homologyMap f (n + 1) := by
  apply (cancel_epi ((K.restriction kernelTailEmbedding).homologyπ n)).mp
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
    ← positiveRestrictionHomologyIso_π, ← Category.assoc,
    positiveRestrictionCyclesIso_naturality, Category.assoc,
    ← HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    positiveRestrictionHomologyIso_π, Category.assoc]

end ChainComplex
