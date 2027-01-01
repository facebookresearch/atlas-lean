/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public meta import Mathlib.Tactic

/-!
# Signed degree-lowering maps of nonnegative chain complexes

A family K_(n+1)→L_n whose two boundary composites sum to zero
defines a degree-one cocycle after the native embedding n↦−n.
The native cocycle/shift equivalence then supplies K→L[1], and
the native homology shift sequence supplies the degree-lowering
homology map.

This is a transfer of an already proved boundary equation. It
uses the existing extension, shift and homology constructors;
the input chain complexes and their differentials are retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex.HomComplex

universe u v

namespace ChainComplex.SignedLowering

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (K L : ChainComplex C ℕ) (f : ∀ n : ℕ, K.X (n + 1) ⟶ L.X n)

local notation "e" => ComplexShape.embeddingDownNat
local notation "K'" => K.extend e
local notation "L'" => L.extend e

/-- The native extension places homological degree n in cohomological degree −n. -/
abbrev cochainModel : CochainComplex C ℤ := K'

/-- The actual degree-one cochain, with zero components outside the positive chain degrees. -/
def cochain : Cochain K' L' 1 := by
  classical
  exact Cochain.mk fun p q hpq =>
    if h : ∃ n : ℕ, (ComplexShape.embeddingDownNat).f (n + 1) = p then
      let n : ℕ := Classical.choose h
      have hp : (ComplexShape.embeddingDownNat).f (n + 1) = p := Classical.choose_spec h
      have hq : (ComplexShape.embeddingDownNat).f n = q := by
        change -((n + 1 : ℕ) : ℤ) = p at hp
        change -(n : ℤ) = q
        omega
      (K.extendXIso e hp).hom ≫ f n ≫ (L.extendXIso e hq).inv
    else 0

/-- In each actual chain degree, the cochain component is precisely the supplied map. -/
theorem cochain_v (n : ℕ) {p q : ℤ}
    (hp : (ComplexShape.embeddingDownNat).f (n + 1) = p)
    (hq : (ComplexShape.embeddingDownNat).f n = q)
    (hpq : p + 1 = q) :
    (cochain K L f).v p q hpq =
      (K.extendXIso e hp).hom ≫ f n ≫ (L.extendXIso e hq).inv := by
  classical
  have h : ∃ m : ℕ, (ComplexShape.embeddingDownNat).f (m + 1) = p := ⟨n, hp⟩
  dsimp only [cochain, Cochain.mk_v]
  rw [dite_eq_left h]
  have hIndex : Classical.choose h + 1 = n + 1 :=
    (ComplexShape.embeddingDownNat).injective_f ((Classical.choose_spec h).trans hp.symm)
  have hn : n = Classical.choose h := (Nat.succ.inj hIndex).symm
  subst n
  rfl

/-- The cochain has zero components wherever no positive chain degree is represented. -/
theorem cochain_v_zero {p q : ℤ} (hpq : p + 1 = q)
    (hp : ∀ n : ℕ, (ComplexShape.embeddingDownNat).f (n + 1) ≠ p) :
    (cochain K L f).v p q hpq = 0 := by
  dsimp only [cochain, Cochain.mk_v]
  rw [dite_eq_right (not_exists.mpr hp)]

/-- The native cochain differential vanishes when the supplied degree-lowering maps
anticommute with b. -/
theorem cochain_closed
    (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ L.d (n + 1) n = 0) :
    δ 1 2 (cochain K L f) = 0 := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_v]
  by_cases hp : ∃ n : ℕ, (ComplexShape.embeddingDownNat).f (n + 2) = p
  · obtain ⟨n, hn⟩ := hp
    have hmid : (ComplexShape.embeddingDownNat).f (n + 1) = p + 1 := by
      change -((n + 2 : ℕ) : ℤ) = p at hn
      change -((n + 1 : ℕ) : ℤ) = p + 1
      omega
    have hq : (ComplexShape.embeddingDownNat).f n = q := by
      change -((n + 2 : ℕ) : ℤ) = p at hn
      change -(n : ℤ) = q
      omega
    rw [δ_v 1 2 rfl _ p q hpq (p + 1) (p + 1) (by omega) rfl]
    have hs : (2 : ℤ).negOnePow = 1 := by decide
    rw [hs, one_smul, cochain_v K L f (n + 1) hn hmid,
      cochain_v K L f n hmid hq, K.extend_d_eq e hn hmid, L.extend_d_eq e hmid hq]
    have hsum : f (n + 1) ≫ L.d (n + 1) n + K.d (n + 2) (n + 1) ≫ f n = 0 := by
      simpa only [add_comm] using hf n
    have h := congrArg (fun g => (K.extendXIso e hn).hom ≫ g ≫ (L.extendXIso e hq).inv) hsum
    simpa only [comp_add, add_comp, Category.assoc, Iso.inv_hom_id_assoc,
      zero_comp, comp_zero] using h
  · have hq : 0 < q := by
      by_contra hq
      let n : ℕ := (-p - 2).toNat
      have hn : (n : ℤ) = -p - 2 := by dsimp [n]; omega
      apply hp
      refine ⟨n, ?_⟩
      change -((n + 2 : ℕ) : ℤ) = p
      omega
    exact (L.isZero_extend_X e q (fun n hn => by
      change -(n : ℤ) = q at hn
      omega)).eq_of_tgt _ _

/-- The native degree-one cocycle earned by the proved chain boundary equation. -/
def cocycle
    (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ L.d (n + 1) n = 0) :
    Cocycle K' L' 1 :=
  Cocycle.mk (cochain K L f) 2 rfl (cochain_closed K L f hf)

/-- The actual signed shifted chain map, obtained from the native cocycle/shift equivalence. -/
def shiftedMap
    (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ L.d (n + 1) n = 0) :
    K' ⟶ L'⟦(1 : ℤ)⟧ :=
  Cocycle.equivHomShift.symm (cocycle K L f hf)

/-- The native shifted-map comparison has the actual degree-one cocycle, without an extra
operator sign. -/
theorem shiftedMap_cocycle
    (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ L.d (n + 1) n = 0) :
    Cocycle.equivHomShift (shiftedMap K L f hf) = cocycle K L f hf :=
  Cocycle.equivHomShift.apply_symm_apply _

section Homology

variable [CategoryWithHomology C]

/-- The degree-lowering map on the actual chain homology objects, through the native extension
and shift comparisons. -/
def homologyMap
    (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ L.d (n + 1) n = 0)
    (n : ℕ) : K.homology (n + 1) ⟶ L.homology n :=
  (K.extendHomologyIso e
    (show (ComplexShape.embeddingDownNat).f (n + 1) = -((n + 1 : ℕ) : ℤ) from rfl)).inv ≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (shiftedMap K L f hf) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) ≫
    (L.extendHomologyIso e (show (ComplexShape.embeddingDownNat).f n = -(n : ℤ) from rfl)).hom

end Homology

end ChainComplex.SignedLowering
