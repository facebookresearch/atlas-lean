/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.SignedLoweringNaturality

/-!
# Commutators of actual signed degree-lowering maps

An earned component commutator with a chain endomorphism transfers
to native degree-one cocycles, signed shifted maps, and the original
homology objects. This packages an already proved component equation;
it does not prescribe a Cartan identity for a new operator.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex.HomComplex

universe u v

namespace ChainComplex.SignedLowering

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {K : ChainComplex C ℕ}
  (f g : ∀ n : ℕ, K.X (n + 1) ⟶ K.X n)
  (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ K.d (n + 1) n = 0)
  (hg : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ g n + g (n + 1) ≫ K.d (n + 1) n = 0)
  (φ : K ⟶ K)
  (hcomm : ∀ n : ℕ, f n ≫ φ.f n - φ.f (n + 1) ≫ f n = g n)

local notation "e" => ComplexShape.embeddingDownNat

include hcomm

/-- The actual component commutator is the same commutator of the native cocycles. -/
theorem cocycle_commutator :
    (cocycle K K f hf).postcomp (HomologicalComplex.extendMap φ e) -
      (cocycle K K f hf).precomp (HomologicalComplex.extendMap φ e) = cocycle K K g hg := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  change (((cochain K K f).comp (Cochain.ofHom (HomologicalComplex.extendMap φ e))
      (add_zero (1 : ℤ))) -
    ((Cochain.ofHom (HomologicalComplex.extendMap φ e)).comp (cochain K K f)
      (zero_add (1 : ℤ)))).v p q hpq = (cochain K K g).v p q hpq
  rw [Cochain.sub_v, Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v]
  by_cases hp : ∃ n : ℕ, (ComplexShape.embeddingDownNat).f (n + 1) = p
  · obtain ⟨n, hn⟩ := hp
    have hq : (ComplexShape.embeddingDownNat).f n = q := by
      change -((n + 1 : ℕ) : ℤ) = p at hn
      change -(n : ℤ) = q
      omega
    rw [cochain_v K K f n hn hq, cochain_v K K g n hn hq,
      HomologicalComplex.extendMap_f φ e hn, HomologicalComplex.extendMap_f φ e hq]
    have h := congrArg (fun z => (K.extendXIso e hn).hom ≫ z ≫ (K.extendXIso e hq).inv)
      (hcomm n)
    simpa only [comp_sub, sub_comp, Category.assoc, Iso.inv_hom_id_assoc] using h
  · rw [cochain_v_zero K K f hpq (not_exists.mp hp),
      cochain_v_zero K K g hpq (not_exists.mp hp), zero_comp, comp_zero, sub_self]

/-- The native shifted-map equivalence preserves the earned signed commutator. -/
theorem shiftedMap_commutator :
    shiftedMap K K f hf ≫ (HomologicalComplex.extendMap φ e)⟦(1 : ℤ)⟧' -
      HomologicalComplex.extendMap φ e ≫ shiftedMap K K f hf = shiftedMap K K g hg := by
  have h := congrArg Cocycle.equivHomShift.symm (cocycle_commutator f g hf hg φ hcomm)
  simpa only [map_sub, Cocycle.equivHomShift_symm_postcomp,
    Cocycle.equivHomShift_symm_precomp, shiftedMap] using h

section Homology

variable [CategoryWithHomology C]

/-- The original degree-lowering homology maps retain the actual commutator with φ. -/
theorem homologyMap_commutator (n : ℕ) :
    homologyMap K K f hf n ≫ HomologicalComplex.homologyMap φ n -
      HomologicalComplex.homologyMap φ (n + 1) ≫ homologyMap K K f hf n =
        homologyMap K K g hg n := by
  let p : ℤ := -((n + 1 : ℕ) : ℤ)
  let q : ℤ := -(n : ℤ)
  have hp : (ComplexShape.embeddingDownNat).f (n + 1) = p := rfl
  have hq : (ComplexShape.embeddingDownNat).f n = q := rfl
  have hDegree : (1 : ℤ) + p = q := by
    dsimp [p, q]
    omega
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  let a := K.extendHomologyIso e hp
  let b := K.extendHomologyIso e hq
  let shiftF : (K.extend e).homology p ⟶ (K.extend e).homology q :=
    H.shiftMap (shiftedMap K K f hf) p q hDegree
  let shiftG : (K.extend e).homology p ⟶ (K.extend e).homology q :=
    H.shiftMap (shiftedMap K K g hg) p q hDegree
  let φeP := HomologicalComplex.homologyMap (HomologicalComplex.extendMap φ e) p
  let φeQ := HomologicalComplex.homologyMap (HomologicalComplex.extendMap φ e) q
  let φHP := HomologicalComplex.homologyMap φ (n + 1)
  let φHQ := HomologicalComplex.homologyMap φ n
  have hsub (x y : K.extend e ⟶ (K.extend e)⟦(1 : ℤ)⟧) :
      H.shiftMap (x - y) p q hDegree =
        H.shiftMap x p q hDegree - H.shiftMap y p q hDegree := by
    simp only [Functor.shiftMap, Functor.map_sub, sub_comp]
  have hshift := congrArg
    (fun z : K.extend e ⟶ (K.extend e)⟦(1 : ℤ)⟧ => H.shiftMap z p q hDegree)
    (shiftedMap_commutator f g hf hg φ hcomm)
  rw [hsub, Functor.shiftMap_comp, Functor.shiftMap_comp'] at hshift
  have hShift : shiftF ≫ φeQ - φeP ≫ shiftF = shiftG := hshift
  have hTarget : φeQ ≫ b.hom = b.hom ≫ φHQ :=
    HomologicalComplex.extendHomologyIso_hom_naturality φ e hq
  have hSource : φeP ≫ a.hom ≫ a.inv ≫ shiftF ≫ b.hom =
      a.hom ≫ φHP ≫ a.inv ≫ shiftF ≫ b.hom :=
    HomologicalComplex.extendHomologyIso_hom_naturality_assoc φ e hp
      (a.inv ≫ shiftF ≫ b.hom)
  have hPost : a.hom ≫ (a.inv ≫ shiftF ≫ b.hom) ≫ φHQ = (shiftF ≫ φeQ) ≫ b.hom := by
    calc
      a.hom ≫ (a.inv ≫ shiftF ≫ b.hom) ≫ φHQ = shiftF ≫ b.hom ≫ φHQ := by
        rw [Category.assoc a.inv (shiftF ≫ b.hom) φHQ, Iso.hom_inv_id_assoc,
          Category.assoc shiftF b.hom φHQ]
      _ = (shiftF ≫ φeQ) ≫ b.hom :=
        (congrArg (fun z => shiftF ≫ z) hTarget.symm).trans
          (Category.assoc shiftF φeQ b.hom).symm
  have hPre : a.hom ≫ φHP ≫ a.inv ≫ shiftF ≫ b.hom = (φeP ≫ shiftF) ≫ b.hom :=
    hSource.symm.trans
      ((congrArg (fun z => φeP ≫ z) (Iso.hom_inv_id_assoc a (shiftF ≫ b.hom))).trans
        (Category.assoc φeP shiftF b.hom).symm)
  change (a.inv ≫ shiftF ≫ b.hom) ≫ φHQ -
    φHP ≫ a.inv ≫ shiftF ≫ b.hom = a.inv ≫ shiftG ≫ b.hom
  apply (cancel_epi a.hom).1
  rw [comp_sub, hPost, hPre, ← sub_comp, hShift, Iso.hom_inv_id_assoc]

end Homology

end ChainComplex.SignedLowering
