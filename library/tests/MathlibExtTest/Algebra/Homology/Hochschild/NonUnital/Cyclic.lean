/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Cyclic
import MathlibExt.Algebra.Homology.Hochschild.OuterWord
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integral matrix clients for the nonunital cyclic complex

The matrix units `E₁₂,E₂₁` in `M₂(ℤ)` have products `E₁₁` and `E₂₂` in the two orders.
Entry functionals on the raw tensor words detect signed rotation, the difference between
`b` and `b′`, and the odd-column vertical sign. An alternating entry functional descends
through the degree-one Connes quotient and reads `1` on its independently formed class.
The canonical cyclic-to-Connes map preserves that column-zero class and kills a nonzero
later-column input. The two outer-word endpoint tests retain the order of multiplication.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild (hochschildMulAdjacent outerWord mulAdjacent_outerWord)
open ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators

namespace MathlibExtTest.Algebra.Homology.Hochschild.NonUnital

abbrev A := Matrix (Fin 2) (Fin 2) ℤ

abbrev E₁₁ : A := Matrix.single 0 0 1
abbrev E₁₂ : A := Matrix.single 0 1 1
abbrev E₂₁ : A := Matrix.single 1 0 1
abbrev E₂₂ : A := Matrix.single 1 1 1

lemma E₁₂_mul_E₂₁ : E₁₂ * E₂₁ = E₁₁ := by
  simp [E₁₂, E₂₁, E₁₁, Matrix.single_mul_single_same]

lemma E₂₁_mul_E₁₂ : E₂₁ * E₁₂ = E₂₂ := by
  simp [E₂₁, E₁₂, E₂₂, Matrix.single_mul_single_same]

def emptyWord : Fin 0 → A := Fin.elim0

def word₀ (m : A) : chainLevel ℤ A A 0 :=
  m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ emptyWord

def word₁ (m a : A) : chainLevel ℤ A A 1 :=
  m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)

/-- An entry of a matrix, as an integral linear functional. -/
def entry (i j : Fin 2) : A →ₗ[ℤ] ℤ where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Products of chosen entries in the tensor factors. -/
def tailEntries (n : ℕ) (indices : Fin n → Fin 2 × Fin 2) :
    TensorPower ℤ n A →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin n) ℤ).compLinearMap
      (fun i => entry (indices i).1 (indices i).2))

def tensorEntry (n : ℕ) (i j : Fin 2) (indices : Fin n → Fin 2 × Fin 2) :
    (chainLevel ℤ A A n) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (entry i j) (tailEntries n indices))

lemma tensorEntry_tprod (n : ℕ) (i j : Fin 2) (indices : Fin n → Fin 2 × Fin 2)
    (m : A) (a : Fin n → A) :
    tensorEntry n i j indices (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) =
      m i j * ∏ s, a s (indices s).1 (indices s).2 := by
  simp [tensorEntry, tailEntries, entry, smul_eq_mul]

def detect₀ (i j : Fin 2) : (chainLevel ℤ A A 0) →ₗ[ℤ] ℤ :=
  tensorEntry 0 i j (fun s => Fin.elim0 s)

def detect₁ (i j k l : Fin 2) : (chainLevel ℤ A A 1) →ₗ[ℤ] ℤ :=
  tensorEntry 1 i j (fun _ => (k, l))

@[simp]
lemma detect₀_word₀ (i j : Fin 2) (m : A) : detect₀ i j (word₀ m) = m i j := by
  simp [detect₀, word₀, tensorEntry_tprod]

@[simp]
lemma detect₁_word₁ (i j k l : Fin 2) (m a : A) :
    detect₁ i j k l (word₁ m a) = m i j * a k l := by
  simp [detect₁, word₁, tensorEntry_tprod, Fin.prod_univ_one]

lemma word₀_E₁₁_ne_zero : word₀ E₁₁ ≠ 0 := by
  intro h
  have hv := congrArg (detect₀ 0 0) h
  norm_num [E₁₁] at hv

lemma word₁_E₁₂_E₂₁_ne_zero : word₁ E₁₂ E₂₁ ≠ 0 := by
  intro h
  have hv := congrArg (detect₁ 0 1 1 0) h
  norm_num [E₁₂, E₂₁] at hv

lemma cyclicMap_zero : cyclicMap ℤ A 0 = 𝟙 (chainLevel ℤ A A 0) := by
  apply ModuleCat.hom_ext
  change TensorPower.consCyclicOperator ℤ A 0 = 1
  exact TensorPower.consCyclicOperator_zero ℤ A

lemma normMap_zero : normMap ℤ A 0 = 𝟙 (chainLevel ℤ A A 0) := by
  apply ModuleCat.hom_ext
  change TensorPower.consNorm ℤ A 0 = 1
  exact TensorPower.consNorm_zero ℤ A

/-- Both degree-zero operators are identities on a detected nonzero raw tensor. -/
example : cyclicMap ℤ A 0 = 𝟙 (chainLevel ℤ A A 0) ∧
    normMap ℤ A 0 = 𝟙 (chainLevel ℤ A A 0) ∧
    detect₀ 0 0 ((cyclicMap ℤ A 0).hom (word₀ E₁₁)) = 1 ∧
    detect₀ 0 0 ((normMap ℤ A 0).hom (word₀ E₁₁)) = 1 ∧ word₀ E₁₁ ≠ 0 := by
  refine ⟨cyclicMap_zero, normMap_zero, ?_, ?_, word₀_E₁₁_ne_zero⟩
  · simp [cyclicMap_zero, E₁₁]
  · simp [normMap_zero, E₁₁]

lemma row_zero_map : ((cyclicBicomplex ℤ A).d 1 0).f 0 = 0 := by
  rw [cyclicBicomplex_horizontal]
  simp [cyclicMap_zero]

lemma row_zero_next_map :
    ((cyclicBicomplex ℤ A).d 2 1).f 0 = 𝟙 (chainLevel ℤ A A 0) := by
  have hp : ¬ Even (1 : ℕ) := by decide
  rw [cyclicBicomplex_horizontal]
  simp [hp, normMap_zero]

/-- The bottom row starts with zero and identity, with the latter reading `1`. -/
example : ((cyclicBicomplex ℤ A).d 1 0).f 0 = 0 ∧
    ((cyclicBicomplex ℤ A).d 2 1).f 0 = 𝟙 (chainLevel ℤ A A 0) ∧
    detect₀ 0 0 ((((cyclicBicomplex ℤ A).d 2 1).f 0).hom (word₀ E₁₁)) = 1 := by
  refine ⟨row_zero_map, row_zero_next_map, ?_⟩
  simp [row_zero_next_map, E₁₁]

lemma signed_rotation (m a : A) :
    (cyclicMap ℤ A 1).hom (word₁ m a) = -word₁ a m := by
  let w : Fin 2 → A := Fin.cons m (fun _ : Fin 1 => a)
  have ht : Fin.tail w = (fun _ : Fin 1 => a) := by
    funext i
    fin_cases i
    rfl
  have hi : (fun i : Fin 1 => w i.castSucc) = (fun _ : Fin 1 => m) := by
    funext i
    fin_cases i
    rfl
  have hfirst : w 0 = m := rfl
  have hlast : w (Fin.last 1) = a := rfl
  have h := TensorPower.consCyclicOperator_tmul ℤ A 1 w
  rw [ht, hi, hfirst, hlast] at h
  simpa only [cyclicMap, word₁, pow_one, neg_one_smul] using h

/-- Signed rotation reads `-1`; unsigned rotation would read `1`. -/
example : (cyclicMap ℤ A 1).hom (word₁ E₁₂ E₂₁) = -word₁ E₂₁ E₁₂ ∧
    detect₁ 1 0 0 1 ((cyclicMap ℤ A 1).hom (word₁ E₁₂ E₂₁)) = -1 ∧
    (cyclicMap ℤ A 1).hom (word₁ E₁₂ E₂₁) ≠ word₁ E₂₁ E₁₂ ∧
    word₁ E₁₂ E₂₁ ≠ 0 := by
  refine ⟨signed_rotation _ _, ?_, ?_, word₁_E₁₂_E₂₁_ne_zero⟩
  · simp [signed_rotation, E₁₂, E₂₁]
  · intro h
    have hv := congrArg (detect₁ 1 0 0 1) h
    norm_num [signed_rotation, E₁₂, E₂₁] at hv

lemma prime_boundary (m a : A) :
    ((bPrimeComplex ℤ A).d 1 0).hom (word₁ m a) = word₀ (m * a) := by
  have he : (fun i : Fin 0 => (fun _ : Fin 1 => a) i.succ) = emptyWord := by
    funext i
    exact Fin.elim0 i
  simpa only [word₁, word₀, he] using
    bPrimeComplex_d_one_tprod ℤ A m (fun _ : Fin 1 => a)

lemma last_face (m a : A) :
    (regularFace ℤ A 0 (Fin.last 1)).hom (word₁ m a) = word₀ (a * m) := by
  have he : hochschildDropLast (fun _ : Fin 1 => a) = emptyWord := by
    funext i
    exact Fin.elim0 i
  simpa only [word₁, word₀, he] using
    regularFace_last_tprod ℤ A 0 m (fun _ : Fin 1 => a)

lemma full_boundary (m a : A) :
    ((bComplex ℤ A).d 1 0).hom (word₁ m a) = word₀ (m * a) - word₀ (a * m) := by
  have hd : (bComplex ℤ A).d 1 0 =
      (bPrimeComplex ℤ A).d 1 0 - regularFace ℤ A 0 (Fin.last 1) := by
    simpa only [pow_one, neg_one_zsmul, sub_eq_add_neg] using
      bComplex_d_eq_bPrime_add_last ℤ A 0
  rw [hd]
  change ((bPrimeComplex ℤ A).d 1 0).hom (word₁ m a) -
      (regularFace ℤ A 0 (Fin.last 1)).hom (word₁ m a) = _
  rw [prime_boundary, last_face]

/-- On the same noncommuting word, `b` reads `E₁₁-E₂₂` and `b′` reads `E₁₁`. -/
example : ((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) = word₀ E₁₁ - word₀ E₂₂ ∧
    ((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) = word₀ E₁₁ ∧
    detect₀ 1 1 (((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = -1 ∧
    detect₀ 1 1 (((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = 0 ∧
    ((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) ≠
      ((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [full_boundary, E₁₂_mul_E₂₁, E₂₁_mul_E₁₂]
  · rw [prime_boundary, E₁₂_mul_E₂₁]
  · simp [full_boundary, E₁₂_mul_E₂₁, E₂₁_mul_E₁₂, E₁₁, E₂₂]
  · simp [prime_boundary, E₁₂_mul_E₂₁, E₁₁]
  · intro h
    have hv := congrArg (detect₀ 1 1) h
    norm_num [full_boundary, prime_boundary, E₁₂_mul_E₂₁, E₂₁_mul_E₁₂, E₁₁, E₂₂] at hv

/-- The stored odd vertical map reads `1`, while the total-complex map reads `-1`. -/
example : signedVertical ℤ A 1 0 = -(bPrimeComplex ℤ A).d 1 0 ∧
    detect₀ 0 0 ((signedVertical ℤ A 1 0).hom (word₁ E₁₂ E₂₁)) = -1 ∧
    detect₀ 0 0 ((((cyclicBicomplex ℤ A).X 1).d 1 0).hom (word₁ E₁₂ E₂₁)) = 1 := by
  have hp : ¬ Even (1 : ℕ) := by decide
  have hs : signedVertical ℤ A 1 0 = -(bPrimeComplex ℤ A).d 1 0 := by
    simpa [hp] using signedVertical_eq ℤ A 1 0
  have hv : ((cyclicBicomplex ℤ A).X 1).d 1 0 = (bPrimeComplex ℤ A).d 1 0 := by
    simpa [hp] using cyclicBicomplex_vertical ℤ A 1 0
  refine ⟨hs, ?_, ?_⟩
  · simp [hs, prime_boundary, E₁₂_mul_E₂₁, E₁₁]
  · simp [hv, prime_boundary, E₁₂_mul_E₂₁, E₁₁]

/-- The alternating entry functional, formed independently of the quotient map. -/
def alternatingEntry : (chainLevel ℤ A A 1) →ₗ[ℤ] ℤ :=
  detect₁ 0 1 1 0 - detect₁ 1 0 0 1

@[simp]
lemma alternatingEntry_word₁ (m a : A) :
    alternatingEntry (word₁ m a) = m 0 1 * a 1 0 - m 1 0 * a 0 1 := by
  simp [alternatingEntry]

lemma alternatingEntry_rotation (x : chainLevel ℤ A A 1) :
    alternatingEntry ((cyclicMap ℤ A 1).hom x) = alternatingEntry x := by
  induction x using TensorProduct.inductionOn with
  | tmul m y =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      have ha : a = (fun _ : Fin 1 => a 0) := by
        funext i
        fin_cases i
        rfl
      rw [ha, TensorProduct.tmul_smul]
      simp only [map_smul]
      congr 1
      change alternatingEntry ((cyclicMap ℤ A 1).hom (word₁ m (a 0))) =
        alternatingEntry (word₁ m (a 0))
      rw [signed_rotation, map_neg, alternatingEntry_word₁, alternatingEntry_word₁]
      ring
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

abbrev incoming₁ := ((cyclicBicomplex ℤ A).d 1 0).f 1

lemma incoming_alternatingEntry : incoming₁ ≫ ModuleCat.ofHom alternatingEntry = 0 := by
  have hp : Even (0 : ℕ) := by decide
  rw [cyclicBicomplex_horizontal, if_pos hp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change alternatingEntry (x - (cyclicMap ℤ A 1).hom x) = 0
  rw [map_sub, alternatingEntry_rotation, sub_self]

/-- A raw quotient class, formed using the native cokernel projection. -/
def quotientClass₁ : (cokernel incoming₁ : ModuleCat ℤ) :=
  (cokernel.π incoming₁).hom (word₁ E₁₂ E₂₁)

def quotientDetector : cokernel incoming₁ ⟶ ModuleCat.of ℤ ℤ :=
  cokernel.desc incoming₁ (ModuleCat.ofHom alternatingEntry) incoming_alternatingEntry

lemma quotientDetector_π (x : chainLevel ℤ A A 1) :
    quotientDetector.hom ((cokernel.π incoming₁).hom x) = alternatingEntry x := by
  change ((cokernel.π incoming₁) ≫ quotientDetector).hom x = alternatingEntry x
  simp [quotientDetector, cokernel.π_desc]

lemma quotientDetector_class : quotientDetector.hom quotientClass₁ = 1 := by
  simp [quotientClass₁, quotientDetector_π, E₁₂, E₂₁]

abbrev connesπ₁ := (cokernel.π ((cyclicBicomplex ℤ A).d 1 0)).f 1

lemma connesπ₁_compare :
    connesπ₁ ≫ (connesComplexXIsoCokernel ℤ A 1).hom = cokernel.π incoming₁ := by
  have hc : cokernel.π incoming₁ ≫ (connesComplexXIsoCokernel ℤ A 1).inv = connesπ₁ := by
    change cokernel.π incoming₁ ≫ cokernelComparison ((cyclicBicomplex ℤ A).d 1 0)
        (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) 1) =
      (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) 1).map
        (cokernel.π ((cyclicBicomplex ℤ A).d 1 0))
    exact π_comp_cokernelComparison _ _
  calc
    connesπ₁ ≫ (connesComplexXIsoCokernel ℤ A 1).hom =
        (cokernel.π incoming₁ ≫ (connesComplexXIsoCokernel ℤ A 1).inv) ≫
          (connesComplexXIsoCokernel ℤ A 1).hom := by
      exact congrArg (fun f : chainLevel ℤ A A 1 ⟶ (connesComplex ℤ A).X 1 =>
        f ≫ (connesComplexXIsoCokernel ℤ A 1).hom) hc.symm
    _ = cokernel.π incoming₁ := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

def connesClass₁ : (connesComplex ℤ A).X 1 := connesπ₁.hom (word₁ E₁₂ E₂₁)

def connesDetector : (connesComplex ℤ A).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  (connesComplexXIsoCokernel ℤ A 1).hom ≫ quotientDetector

lemma connesDetector_class : connesDetector.hom connesClass₁ = 1 := by
  change (connesπ₁ ≫ (connesComplexXIsoCokernel ℤ A 1).hom ≫ quotientDetector).hom
    (word₁ E₁₂ E₂₁) = 1
  rw [← Category.assoc, connesπ₁_compare]
  exact quotientDetector_class

def columnZeroWord : (cyclicTotal ℤ A).X 1 :=
  ((cyclicBicomplex ℤ A).ιTotal (ComplexShape.down ℕ) 0 1 1 (by decide)).hom
    (word₁ E₁₂ E₂₁)

lemma columnZero_value : ((cyclicToConnes ℤ A).f 1).hom columnZeroWord = connesClass₁ := by
  simpa only [columnZeroWord, connesClass₁, ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : chainLevel ℤ A A 1 ⟶ (connesComplex ℤ A).X 1 =>
      f.hom (word₁ E₁₂ E₂₁)) (cyclicToConnes_ι_zero ℤ A 1)

/-- Column zero maps to the independently formed quotient class, which reads `1`. -/
example : ((cyclicToConnes ℤ A).f 1).hom columnZeroWord = connesClass₁ ∧
    connesDetector.hom (((cyclicToConnes ℤ A).f 1).hom columnZeroWord) = 1 ∧
    ((cyclicToConnes ℤ A).f 1).hom columnZeroWord ≠ 0 := by
  refine ⟨columnZero_value, ?_, ?_⟩
  · rw [columnZero_value]
    exact connesDetector_class
  · intro h
    have hv := connesDetector_class
    rw [← columnZero_value, h, map_zero] at hv
    exact zero_ne_one hv

def laterColumnWord : (cyclicTotal ℤ A).X 1 :=
  ((cyclicBicomplex ℤ A).ιTotal (ComplexShape.down ℕ) 1 0 1 (by decide)).hom (word₀ E₁₁)

/-- A total-module functional obtained from its raw summand functionals. -/
def totalZeroDetector : (cyclicTotal ℤ A).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  (cyclicBicomplex ℤ A).totalDesc (fun _ q _ =>
    if hq : q = 0 then
      eqToHom (congrArg (chainLevel ℤ A A) hq) ≫ ModuleCat.ofHom (detect₀ 0 0)
    else 0)

lemma totalZeroDetector_later : totalZeroDetector.hom laterColumnWord = 1 := by
  change (((cyclicBicomplex ℤ A).ιTotal (ComplexShape.down ℕ) 1 0 1 (by decide)) ≫
    totalZeroDetector).hom (word₀ E₁₁) = 1
  simp [totalZeroDetector, HomologicalComplex₂.ι_totalDesc, E₁₁]

/-- The later-column input is independently nonzero, and its Connes image is zero. -/
example : laterColumnWord ≠ 0 ∧ ((cyclicToConnes ℤ A).f 1).hom laterColumnWord = 0 := by
  constructor
  · intro h
    have hv := totalZeroDetector_later
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  · simpa only [laterColumnWord, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      congrArg (fun f : chainLevel ℤ A A 0 ⟶ (connesComplex ℤ A).X 1 =>
        f.hom (word₀ E₁₁)) (cyclicToConnes_ι_succ ℤ A 0 0 1 (by decide))

def endpointWord : Fin 3 → A := ![E₂₁, E₁₂, E₂₁]

lemma endpointWord_outer : outerWord 1 E₁₂ E₁₂ endpointWord = ![E₁₁, E₁₂, E₂₂] := by
  decide

/-- The first endpoint multiplies on the left: the surviving entries are `E₁₂,E₂₂`. -/
example : hochschildMulAdjacent (0 : Fin 2) (outerWord 1 E₁₂ E₁₂ endpointWord) =
      outerWord 0 E₁₂ E₁₂ (hochschildMulAdjacent (0 : Fin 2) endpointWord) ∧
    hochschildMulAdjacent (0 : Fin 2) (outerWord 1 E₁₂ E₁₂ endpointWord) = ![E₁₂, E₂₂] ∧
    (hochschildMulAdjacent (0 : Fin 2) (outerWord 1 E₁₂ E₁₂ endpointWord)) 0 0 1 = 1 := by
  refine ⟨mulAdjacent_outerWord 0 0 E₁₂ E₁₂ endpointWord, ?_, ?_⟩
  · decide
  · decide

/-- The last endpoint multiplies on the right: the surviving entries are `E₁₁,E₁₂`. -/
example : hochschildMulAdjacent (1 : Fin 2) (outerWord 1 E₁₂ E₁₂ endpointWord) =
      outerWord 0 E₁₂ E₁₂ (hochschildMulAdjacent (1 : Fin 2) endpointWord) ∧
    hochschildMulAdjacent (1 : Fin 2) (outerWord 1 E₁₂ E₁₂ endpointWord) = ![E₁₁, E₁₂] ∧
    (hochschildMulAdjacent (1 : Fin 2) (outerWord 1 E₁₂ E₁₂ endpointWord)) 1 0 1 = 1 := by
  refine ⟨mulAdjacent_outerWord 0 1 E₁₂ E₁₂ endpointWord, ?_, ?_⟩
  · decide
  · decide

end MathlibExtTest.Algebra.Homology.Hochschild.NonUnital
