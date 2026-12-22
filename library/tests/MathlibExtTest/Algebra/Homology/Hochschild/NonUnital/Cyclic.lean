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
  change (TensorProduct.lid ℤ ℤ)
    (TensorProduct.map (entry i j) (tailEntries n indices)
      (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  simp only [tailEntries, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, smul_eq_mul] <;> rfl

def detect₀ (i j : Fin 2) : (chainLevel ℤ A A 0) →ₗ[ℤ] ℤ :=
  tensorEntry 0 i j (fun s => Fin.elim0 s)

def detect₁ (i j k l : Fin 2) : (chainLevel ℤ A A 1) →ₗ[ℤ] ℤ :=
  tensorEntry 1 i j (fun _ => (k, l))

@[simp]
lemma detect₀_word₀ (i j : Fin 2) (m : A) : detect₀ i j (word₀ m) = m i j := by
  change tensorEntry 0 i j (fun s => Fin.elim0 s)
    (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ emptyWord) = m i j
  rw [tensorEntry_tprod, Fin.prod_univ_zero, mul_one]

@[simp]
lemma detect₁_word₁ (i j k l : Fin 2) (m a : A) :
    detect₁ i j k l (word₁ m a) = m i j * a k l := by
  change tensorEntry 1 i j (fun _ => (k, l))
    (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) = m i j * a k l
  rw [tensorEntry_tprod, Fin.prod_univ_one]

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
  · rw [cyclicMap_zero, ModuleCat.hom_id, LinearMap.id_apply, detect₀_word₀] <;> simp [E₁₁]
  · rw [normMap_zero, ModuleCat.hom_id, LinearMap.id_apply, detect₀_word₀] <;> simp [E₁₁]

lemma row_zero_map : ((cyclicBicomplex ℤ A).d 1 0).f 0 = 0 := by
  rw [cyclicBicomplex_horizontal]
  simp [cyclicMap_zero] <;> rfl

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
  let readMap : (chainLevel ℤ A A 0 ⟶ chainLevel ℤ A A 0) → ℤ :=
    fun d => detect₀ 0 0 (d.hom (word₀ E₁₁))
  have hid : readMap (𝟙 (chainLevel ℤ A A 0)) = 1 := by
    have hword :
        ModuleCat.Hom.hom
          (𝟙 (chainLevel ℤ A A 0) : chainLevel ℤ A A 0 ⟶ chainLevel ℤ A A 0)
          (word₀ E₁₁) = word₀ E₁₁ :=
      ModuleCat.id_apply (chainLevel ℤ A A 0) (word₀ E₁₁)
    calc
      _ = detect₀ 0 0 (word₀ E₁₁) := congrArg (detect₀ 0 0) hword
      _ = 1 := by rw [detect₀_word₀] <;> simp [E₁₁]
  exact (congrArg readMap row_zero_next_map).trans hid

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
  change TensorPower.consCyclicOperator ℤ A 1 (word₁ m a) = -word₁ a m
  simpa only [word₁, pow_one, neg_one_smul] using h

/-- Signed rotation reads `-1`; unsigned rotation would read `1`. -/
example : (cyclicMap ℤ A 1).hom (word₁ E₁₂ E₂₁) = -word₁ E₂₁ E₁₂ ∧
    detect₁ 1 0 0 1 ((cyclicMap ℤ A 1).hom (word₁ E₁₂ E₂₁)) = -1 ∧
    (cyclicMap ℤ A 1).hom (word₁ E₁₂ E₂₁) ≠ word₁ E₂₁ E₁₂ ∧
    word₁ E₁₂ E₂₁ ≠ 0 := by
  refine ⟨signed_rotation _ _, ?_, ?_, word₁_E₁₂_E₂₁_ne_zero⟩
  · rw [signed_rotation, map_neg, detect₁_word₁] <;> simp [E₂₁, E₁₂]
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
  have he : ModuleCat.Algebra.Hochschild.hochschildDropLast (n := 0)
      (fun _ : Fin 1 => a) = emptyWord := by
    funext i
    exact Fin.elim0 i
  have h := regularFace_last_tprod ℤ A 0 m (fun _ : Fin 1 => a)
  rw [he] at h
  exact h

lemma full_boundary (m a : A) :
    ((bComplex ℤ A).d 1 0).hom (word₁ m a) = word₀ (m * a) - word₀ (a * m) := by
  let d' : chainLevel ℤ A A 1 ⟶ chainLevel ℤ A A 0 :=
    ModuleCat.ofHom (R := ℤ) (X := A ⊗[ℤ] TensorPower ℤ 1 A)
      (Y := A ⊗[ℤ] TensorPower ℤ 0 A) ((bPrimeComplex ℤ A).d 1 0).hom
  let dlast : chainLevel ℤ A A 1 ⟶ chainLevel ℤ A A 0 := regularFace ℤ A 0 (Fin.last 1)
  let eval : (chainLevel ℤ A A 1 ⟶ chainLevel ℤ A A 0) → chainLevel ℤ A A 0 :=
    fun d => d.hom (word₁ m a)
  have hprime : eval d' = word₀ (m * a) := by
    change ((bPrimeComplex ℤ A).d 1 0).hom (word₁ m a) = word₀ (m * a)
    exact prime_boundary m a
  have hlast : eval dlast = word₀ (a * m) := last_face m a
  have hsign : (-1 : ℤ) ^ (0 + 1 : ℕ) = -1 := by norm_num
  calc
    _ = eval (d' + (-1 : ℤ) ^ (0 + 1 : ℕ) • dlast) :=
      congrArg eval (bComplex_d_eq_bPrime_add_last ℤ A 0)
    _ = eval (d' + -dlast) := by rw [hsign, neg_one_zsmul]
    _ = eval d' + -eval dlast := by
      simp only [eval, ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply, LinearMap.neg_apply]
    _ = _ := by rw [hprime, hlast, sub_eq_add_neg]

/-- On the same noncommuting word, `b` reads `E₁₁-E₂₂` and `b′` reads `E₁₁`. -/
example : ((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) = word₀ E₁₁ - word₀ E₂₂ ∧
    ((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) = word₀ E₁₁ ∧
    detect₀ 1 1 (((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = -1 ∧
    detect₀ 1 1 (((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = 0 ∧
    ((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) ≠
      ((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) := by
  have hb : ((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) = word₀ E₁₁ - word₀ E₂₂ := by
    rw [full_boundary, E₁₂_mul_E₂₁, E₂₁_mul_E₁₂]
  have hb' : ((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁) = word₀ E₁₁ := by
    rw [prime_boundary, E₁₂_mul_E₂₁]
  have hread : detect₀ 1 1 (((bComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = -1 := by
    rw [hb, map_sub, detect₀_word₀, detect₀_word₀] <;> simp [E₁₁, E₂₂, Matrix.single]
  have hread' : detect₀ 1 1 (((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = 0 := by
    rw [hb', detect₀_word₀] <;> simp [E₁₁, Matrix.single]
  refine ⟨hb, hb', hread, hread', ?_⟩
  intro h
  exact (by decide : (-1 : ℤ) ≠ 0)
    (hread.symm.trans ((congrArg (detect₀ 1 1) h).trans hread'))

/-- The stored odd vertical map reads `1`, while the total-complex map reads `-1`. -/
example : signedVertical ℤ A 1 0 = -(bPrimeComplex ℤ A).d 1 0 ∧
    detect₀ 0 0 ((signedVertical ℤ A 1 0).hom (word₁ E₁₂ E₂₁)) = -1 ∧
    detect₀ 0 0 ((((cyclicBicomplex ℤ A).X 1).d 1 0).hom (word₁ E₁₂ E₂₁)) = 1 := by
  have hp : ¬ Even (1 : ℕ) := by decide
  have hs : signedVertical ℤ A 1 0 = -(bPrimeComplex ℤ A).d 1 0 := by
    simpa [hp] using signedVertical_eq ℤ A 1 0
  have hv : ((cyclicBicomplex ℤ A).X 1).d 1 0 = (bPrimeComplex ℤ A).d 1 0 := by
    simpa [hp] using cyclicBicomplex_vertical ℤ A 1 0
  let d' : chainLevel ℤ A A 1 ⟶ chainLevel ℤ A A 0 := (bPrimeComplex ℤ A).d 1 0
  let readBoundary : (chainLevel ℤ A A 1 ⟶ chainLevel ℤ A A 0) → ℤ :=
    fun g => detect₀ 0 0 (g.hom (word₁ E₁₂ E₂₁))
  have hread : readBoundary d' = 1 := by
    change detect₀ 0 0 (((bPrimeComplex ℤ A).d 1 0).hom (word₁ E₁₂ E₂₁)) = 1
    rw [prime_boundary, E₁₂_mul_E₂₁, detect₀_word₀] <;> simp [E₁₁]
  refine ⟨hs, ?_, ?_⟩
  · calc
      _ = readBoundary (-d') := congrArg readBoundary hs
      _ = -readBoundary d' := by
        simp only [readBoundary, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg]
      _ = -1 := congrArg Neg.neg hread
  · exact (congrArg readBoundary hv).trans hread

/-- The alternating entry functional, formed independently of the quotient map. -/
def alternatingEntry : (chainLevel ℤ A A 1) →ₗ[ℤ] ℤ :=
  detect₁ 0 1 1 0 - detect₁ 1 0 0 1

@[simp]
lemma alternatingEntry_word₁ (m a : A) :
    alternatingEntry (word₁ m a) = m 0 1 * a 1 0 - m 1 0 * a 0 1 := by
  change detect₁ 0 1 1 0 (word₁ m a) - detect₁ 1 0 0 1 (word₁ m a) = _
  rw [detect₁_word₁, detect₁_word₁]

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
      have hw : alternatingEntry ((cyclicMap ℤ A 1).hom (word₁ m (a 0))) =
          alternatingEntry (word₁ m (a 0)) := by
        calc
          _ = alternatingEntry (-word₁ (a 0) m) :=
            congrArg (fun z : chainLevel ℤ A A 1 => alternatingEntry z)
              (signed_rotation m (a 0))
          _ = -alternatingEntry (word₁ (a 0) m) := map_neg _ _
          _ = -((a 0) 0 1 * m 1 0 - (a 0) 1 0 * m 0 1) :=
            congrArg (fun z : ℤ => -z) (alternatingEntry_word₁ (a 0) m)
          _ = (a 0) 1 0 * m 0 1 - (a 0) 0 1 * m 1 0 := Int.neg_sub _ _
          _ = m 0 1 * (a 0) 1 0 - m 1 0 * (a 0) 0 1 :=
            congrArg₂ (fun x y : ℤ => x - y)
              (mul_comm ((a 0) 1 0) (m 0 1)) (mul_comm ((a 0) 0 1) (m 1 0))
          _ = alternatingEntry (word₁ m (a 0)) := (alternatingEntry_word₁ m (a 0)).symm
      have hword : (m ⊗ₜ[ℤ] (r • PiTensorProduct.tprod ℤ a) : chainLevel ℤ A A 1) =
          r • word₁ m (a 0) := by
        calc
          _ = (r • m) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a :=
            (TensorProduct.smul_tmul r m (PiTensorProduct.tprod ℤ a)).symm
          _ = r • (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) :=
            (TensorProduct.smul_tmul' r m (PiTensorProduct.tprod ℤ a)).symm
          _ = r • word₁ m (a 0) :=
            congrArg (fun w : Fin 1 → A => r • (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ w)) ha
      have hscaled : alternatingEntry ((cyclicMap ℤ A 1).hom (r • word₁ m (a 0))) =
          alternatingEntry (r • word₁ m (a 0)) := by
        let C := chainLevel ℤ A A 1
        let rot : C →ₗ[ℤ] C := (cyclicMap ℤ A 1).hom
        let det : C →ₗ[ℤ] ℤ := alternatingEntry
        let w : C := word₁ m (a 0)
        change det (rot (r • w)) = det (r • w)
        have hr : rot (r • w) = r • rot w := map_smul rot r w
        have hd : det (r • rot w) = r • det (rot w) := map_smul det r (rot w)
        have hs : det (r • w) = r • det w := map_smul det r w
        calc
          _ = det (r • rot w) := congrArg (fun z : C => det z) hr
          _ = r • det (rot w) := hd
          _ = r • det w := congrArg (fun z : ℤ => r • z) hw
          _ = _ := hs.symm
      exact (congrArg (fun z : chainLevel ℤ A A 1 =>
        alternatingEntry ((cyclicMap ℤ A 1).hom z)) hword).trans
          (hscaled.trans (congrArg (fun z : chainLevel ℤ A A 1 => alternatingEntry z) hword).symm)
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

abbrev incoming₁ := ((cyclicBicomplex ℤ A).d 1 0).f 1

lemma incoming_alternatingEntry : incoming₁ ≫ ModuleCat.ofHom alternatingEntry = 0 := by
  let C := chainLevel ℤ A A 1
  let f : C ⟶ C := incoming₁
  let t : C ⟶ C := cyclicMap ℤ A 1
  have h : f = if Even (0 : ℕ) then (𝟙 C : C ⟶ C) - t else normMap ℤ A 1 :=
    cyclicBicomplex_horizontal ℤ A 0 1
  have hf : f = (𝟙 C : C ⟶ C) - t := h.trans (if_pos (by decide))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : C := x
  let z : C := t.hom y
  have hx := congrArg (fun g : C ⟶ C => (g.hom y : C)) hf
  change (f.hom y : C) = y - z at hx
  have ht : alternatingEntry z = alternatingEntry y := alternatingEntry_rotation y
  change alternatingEntry (f.hom y) = (0 : ℤ)
  calc
    _ = alternatingEntry (y - z) := congrArg (fun v : C => alternatingEntry v) hx
    _ = alternatingEntry y - alternatingEntry z := map_sub alternatingEntry y z
    _ = alternatingEntry y - alternatingEntry y :=
      congrArg (fun v : ℤ => alternatingEntry y - v) ht
    _ = 0 := sub_self _

/-- A raw quotient class, formed using the native cokernel projection. -/
def quotientClass₁ : (cokernel incoming₁ : ModuleCat ℤ) :=
  (cokernel.π incoming₁).hom (word₁ E₁₂ E₂₁)

def quotientDetector : cokernel incoming₁ ⟶ ModuleCat.of ℤ ℤ :=
  cokernel.desc incoming₁ (ModuleCat.ofHom alternatingEntry) incoming_alternatingEntry

lemma quotientDetector_π (x : chainLevel ℤ A A 1) :
    quotientDetector.hom ((cokernel.π incoming₁).hom x) = alternatingEntry x := by
  let f : chainLevel ℤ A A 1 ⟶ chainLevel ℤ A A 1 := incoming₁
  let e : chainLevel ℤ A A 1 ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (R := ℤ) (X := A ⊗[ℤ] TensorPower ℤ 1 A) (Y := ℤ) alternatingEntry
  have he : f ≫ e = 0 := incoming_alternatingEntry
  have hp : cokernel.π f ≫ quotientDetector = e :=
    cokernel.π_desc f e he
  have hv := congrArg (fun g : chainLevel ℤ A A 1 ⟶ ModuleCat.of ℤ ℤ => g.hom x) hp
  change quotientDetector.hom ((cokernel.π incoming₁).hom x) = alternatingEntry x at hv
  exact hv

lemma quotientDetector_class : quotientDetector.hom quotientClass₁ = 1 := by
  change quotientDetector.hom ((cokernel.π incoming₁).hom (word₁ E₁₂ E₂₁)) = 1
  exact (quotientDetector_π (word₁ E₁₂ E₂₁)).trans (by
    rw [alternatingEntry_word₁]
    decide)

abbrev connesπ₁ := (cokernel.π ((cyclicBicomplex ℤ A).d 1 0)).f 1

lemma connesπ₁_compare :
    connesπ₁ ≫ (connesComplexXIsoCokernel ℤ A 1).hom = cokernel.π incoming₁ := by
  let D := cyclicBicomplex ℤ A
  let X : ChainComplex (ModuleCat ℤ) ℕ := D.X 1
  let Y : ChainComplex (ModuleCat ℤ) ℕ := D.X 0
  let f : X ⟶ Y := D.d 1 0
  let E : ChainComplex (ModuleCat ℤ) ℕ ⥤ ModuleCat ℤ :=
    HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) 1
  let g : E.obj X ⟶ E.obj Y := E.map f
  let e : cokernel g ≅ E.obj (cokernel f) := asIso (cokernelComparison f E)
  let p : E.obj Y ⟶ cokernel g := cokernel.π g
  let q : E.obj Y ⟶ E.obj (cokernel f) := E.map (cokernel.π f)
  have h : p ≫ e.hom = q := π_comp_cokernelComparison f E
  change q ≫ e.inv = p
  calc
    _ = (p ≫ e.hom) ≫ e.inv :=
      congrArg (fun a : E.obj Y ⟶ E.obj (cokernel f) => a ≫ e.inv) h.symm
    _ = p ≫ (e.hom ≫ e.inv) := Category.assoc _ _ _
    _ = p ≫ 𝟙 (cokernel g) :=
      congrArg (fun a : cokernel g ⟶ cokernel g => p ≫ a) e.hom_inv_id
    _ = p := Category.comp_id p

def connesClass₁ : (connesComplex ℤ A).X 1 := connesπ₁.hom (word₁ E₁₂ E₂₁)

def connesDetector : (connesComplex ℤ A).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  (connesComplexXIsoCokernel ℤ A 1).hom ≫ quotientDetector

lemma connesDetector_class : connesDetector.hom connesClass₁ = 1 := by
  let e : (connesComplex ℤ A).X 1 ⟶ cokernel incoming₁ :=
    (connesComplexXIsoCokernel ℤ A 1).hom
  have h : connesπ₁ ≫ e = cokernel.π incoming₁ := connesπ₁_compare
  have hv := congrArg
    (fun f : chainLevel ℤ A A 1 ⟶ cokernel incoming₁ => f.hom (word₁ E₁₂ E₂₁)) h
  change e.hom connesClass₁ = quotientClass₁ at hv
  change quotientDetector.hom (e.hom connesClass₁) = 1
  exact (congrArg (fun x : (cokernel incoming₁ : ModuleCat ℤ) =>
    quotientDetector.hom x) hv).trans quotientDetector_class

def columnZeroWord : (cyclicTotal ℤ A).X 1 :=
  ((cyclicBicomplex ℤ A).ιTotal (ComplexShape.down ℕ) 0 1 1 (by decide)).hom
    (word₁ E₁₂ E₂₁)

lemma columnZero_value : ((cyclicToConnes ℤ A).f 1).hom columnZeroWord = connesClass₁ := by
  let i : chainLevel ℤ A A 1 ⟶ (cyclicTotal ℤ A).X 1 :=
    (cyclicBicomplex ℤ A).ιTotal (ComplexShape.down ℕ) 0 1 1 (by decide)
  have h : i ≫ (cyclicToConnes ℤ A).f 1 = connesπ₁ :=
    cyclicToConnes_ι_zero ℤ A 1
  have hv := congrArg
    (fun f : chainLevel ℤ A A 1 ⟶ (connesComplex ℤ A).X 1 => f.hom (word₁ E₁₂ E₂₁)) h
  change ((cyclicToConnes ℤ A).f 1).hom columnZeroWord = connesClass₁ at hv
  exact hv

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
  let D := cyclicBicomplex ℤ A
  let s := ComplexShape.down ℕ
  let f : ∀ (p q : ℕ), ComplexShape.π s s s (p, q) = 1 →
      ((D.X p).X q ⟶ ModuleCat.of ℤ ℤ) := fun _ q _ =>
    if hq : q = 0 then
      eqToHom (congrArg (chainLevel ℤ A A) hq) ≫ ModuleCat.ofHom (detect₀ 0 0)
    else 0
  let i : chainLevel ℤ A A 0 ⟶ (cyclicTotal ℤ A).X 1 := D.ιTotal s 1 0 1 (by decide)
  have h : i ≫ totalZeroDetector = f 1 0 (by decide) :=
    HomologicalComplex₂.ι_totalDesc (K := D) (c₁₂ := s) (i₁₂ := 1) f 1 0 (by decide)
  have hf : f 1 0 (by decide) =
      (ModuleCat.ofHom (detect₀ 0 0) : chainLevel ℤ A A 0 ⟶ ModuleCat.of ℤ ℤ) := by
    let d : chainLevel ℤ A A 0 ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (detect₀ 0 0)
    let e : chainLevel ℤ A A 0 ⟶ chainLevel ℤ A A 0 :=
      eqToHom (congrArg (chainLevel ℤ A A) (rfl : (0 : ℕ) = 0))
    have hp : f 1 0 (by decide) = e ≫ d := dite_eq_left (rfl : (0 : ℕ) = 0)
    have he : e = 𝟙 (chainLevel ℤ A A 0) := rfl
    exact hp.trans ((congrArg (fun g : chainLevel ℤ A A 0 ⟶ chainLevel ℤ A A 0 =>
      g ≫ d) he).trans (Category.id_comp d))
  have hv := congrArg
    (fun g : chainLevel ℤ A A 0 ⟶ ModuleCat.of ℤ ℤ => g.hom (word₀ E₁₁)) (h.trans hf)
  change totalZeroDetector.hom laterColumnWord = detect₀ 0 0 (word₀ E₁₁) at hv
  exact hv.trans (by
    rw [detect₀_word₀]
    decide)

/-- The later-column input is independently nonzero, and its Connes image is zero. -/
example : laterColumnWord ≠ 0 ∧ ((cyclicToConnes ℤ A).f 1).hom laterColumnWord = 0 := by
  constructor
  · intro h
    have hv := totalZeroDetector_later
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  · let i : chainLevel ℤ A A 0 ⟶ (cyclicTotal ℤ A).X 1 :=
      (cyclicBicomplex ℤ A).ιTotal (ComplexShape.down ℕ) 1 0 1 (by decide)
    have h : i ≫ (cyclicToConnes ℤ A).f 1 =
        (0 : chainLevel ℤ A A 0 ⟶ (connesComplex ℤ A).X 1) :=
      cyclicToConnes_ι_succ ℤ A 0 0 1 (by decide)
    have hv := congrArg
      (fun f : chainLevel ℤ A A 0 ⟶ (connesComplex ℤ A).X 1 => f.hom (word₀ E₁₁)) h
    change ((cyclicToConnes ℤ A).f 1).hom laterColumnWord = 0 at hv
    exact hv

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
