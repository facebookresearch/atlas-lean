/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.StateCircuitDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Sets
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Output distributions of shallow circuits do not concentrate on two distant sets

This module proves `shallow_circuit_two_set_bound`.
-/

@[expose] public section

namespace Cslib.ShallowCircuitConcentrationWanted

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open scoped BigOperators

set_option autoImplicit false

/-- The product-basis vector labelled by `x`, with the columns of `B i` giving the
orthonormal basis of qubit `i`. Computational indices use the existing low-order-bit layout. -/
noncomputable def productBasisVector {n : ℕ}
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (x : Fin n → Fin 2) :
    Fin (2 ^ n) → ℂ :=
  fun s => ∏ i : Fin n, (B i : Matrix (Fin 2) (Fin 2) ℂ) (qBit i.val s.val) (x i)

/-- The Born-rule probability of outcomes in `S` when the density matrix `ρ` is measured
in the product basis `B`: the sum of `⟨b_x|ρ|b_x⟩` over `x ∈ S`. -/
noncomputable def productBasisMass {n : ℕ}
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (S : Set (Fin n → Fin 2)) : ℝ := by
  classical
  exact ∑ x ∈ S.toFinset,
    (star (productBasisVector B x) ⬝ᵥ ρ.mulVec (productBasisVector B x)).re

open scoped Matrix Kronecker

private abbrev Bits (ι : Type*) := ι → Fin 2

private abbrev Operator (ι : Type*) := Matrix (Bits ι) (Bits ι) ℂ

private def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits (Fin n) :=
  finFunctionFinEquiv.symm

private theorem bitsEquiv_apply {n : ℕ} (s : Fin (2 ^ n)) (i : Fin n) :
    bitsEquiv n s i = qBit i.val s.val := by
  rfl

private theorem index_of_bits {n : ℕ} (x : Bits (Fin n)) :
    ((bitsEquiv n).symm x).val = ∑ i, (x i).val * 2 ^ i.val :=
  finFunctionFinEquiv_apply x

private theorem bitsEquiv_zero (n : ℕ) :
    bitsEquiv n ⟨0, Nat.two_pow_pos n⟩ = 0 := by
  ext i
  simp [bitsEquiv_apply, qBit]

private theorem bitsEquiv_setBits {N : ℕ} (g : TwoQubitGate N) (s : Fin (2 ^ N))
    (b : Fin 2 × Fin 2) :
    bitsEquiv N (setBits N s.val g.i g.j b) =
      Function.update (Function.update (bitsEquiv N s) ⟨g.i, g.i_lt_j.trans g.j_lt⟩ b.1)
        ⟨g.j, g.j_lt⟩ b.2 := by
  let i : Fin N := ⟨g.i, g.i_lt_j.trans g.j_lt⟩
  let j : Fin N := ⟨g.j, g.j_lt⟩
  have hij : i ≠ j := fun h => g.i_lt_j.ne (congrArg Fin.val h)
  let x := bitsEquiv N s
  let y := Function.update (Function.update x i b.1) j b.2
  change bitsEquiv N (setBits N s.val g.i g.j b) = y
  apply (bitsEquiv N).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  let R := ∑ k ∈ (Finset.univ.erase i).erase j, (x k).val * 2 ^ k.val
  have split (z : Bits (Fin N)) :
      (∑ k, (z k).val * 2 ^ k.val) =
        (∑ k ∈ (Finset.univ.erase i).erase j, (z k).val * 2 ^ k.val) +
          (z j).val * 2 ^ j.val + (z i).val * 2 ^ i.val := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hs : s.val = R + (x j).val * 2 ^ j.val + (x i).val * 2 ^ i.val := by
    conv_lhs => rw [← (bitsEquiv N).symm_apply_apply s, index_of_bits, split x]
  have hy : ((bitsEquiv N).symm y).val =
      R + b.2.val * 2 ^ j.val + b.1.val * 2 ^ i.val := by
    rw [index_of_bits, split y]
    have hR : (∑ k ∈ (Finset.univ.erase i).erase j, (y k).val * 2 ^ k.val) = R := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [y, Function.update_of_ne (Finset.mem_erase.mp hk).1,
        Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hR]
    simp [y, Function.update_of_ne hij]
  have hlt := ((bitsEquiv N).symm y).isLt
  change (s.val - (x i).val * 2 ^ i.val - (x j).val * 2 ^ j.val +
    b.1.val * 2 ^ i.val + b.2.val * 2 ^ j.val) % 2 ^ N = ((bitsEquiv N).symm y).val
  have he : s.val - (x i).val * 2 ^ i.val - (x j).val * 2 ^ j.val +
      b.1.val * 2 ^ i.val + b.2.val * 2 ^ j.val = ((bitsEquiv N).symm y).val := by
    omega
  rw [he, Nat.mod_eq_of_lt hlt]

section LocalOperators

variable {ι : Type*} [Fintype ι]

private def tensor (A : ι → Matrix (Fin 2) (Fin 2) ℂ) : Operator ι :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_mul [DecidableEq ι] (A B : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (b : Fin 2) => A i (x i) b * B i b (y i))).symm

private theorem tensor_star (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensor A)ᴴ = tensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply, star_prod]

private theorem tensor_one : tensor (fun _ : ι => 1) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · simp [tensor, h, Matrix.one_apply]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Operators that act as the identity outside the given set of wires. -/
private def localSpace (S : Finset ι) : Submodule ℂ (Operator ι) :=
  Submodule.span ℂ {M | ∃ A : ι → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i ∉ S, A i = 1) ∧ tensor A = M}

private theorem tensor_mem_localSpace {S : Finset ι} {A : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i ∉ S, A i = 1) : tensor A ∈ localSpace S :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private theorem localSpace_mono {S T : Finset ι} (h : S ⊆ T) :
    localSpace S ≤ localSpace T := by
  apply Submodule.span_mono
  rintro M ⟨A, hA, rfl⟩
  exact ⟨A, fun i hi => hA i (fun hs => hi (h hs)), rfl⟩

private theorem localSpace_mul [DecidableEq ι] {S : Finset ι} {A B : Operator ι}
    (hA : A ∈ localSpace S) (hB : B ∈ localSpace S) :
    A * B ∈ localSpace S := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨a, ha, rfl⟩ := hA
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨b, hb, rfl⟩ := hB
      rw [tensor_mul]
      exact tensor_mem_localSpace (fun i hi => by rw [ha i hi, hb i hi, mul_one])
    | zero => simp
    | add B C _ _ hB hC => simpa [mul_add] using (localSpace S).add_mem hB hC
    | smul r B _ hB => simpa [Matrix.mul_smul] using (localSpace S).smul_mem r hB
  | zero => simp
  | add A C _ _ hA hC => simpa [add_mul] using (localSpace S).add_mem hA hC
  | smul r A _ hA => simpa [Matrix.smul_mul] using (localSpace S).smul_mem r hA

private theorem localSpace_star {S : Finset ι} {A : Operator ι} (hA : A ∈ localSpace S) :
    Aᴴ ∈ localSpace S := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨a, ha, rfl⟩ := hA
    rw [tensor_star]
    exact tensor_mem_localSpace (fun i hi => by simp [ha i hi])
  | zero => simp
  | add A B _ _ hA hB => simpa using (localSpace S).add_mem hA hB
  | smul r A _ hA => simpa using (localSpace S).smul_mem (star r) hA

private theorem localSpace_commute [DecidableEq ι] {S T : Finset ι} (h : Disjoint S T)
    {A B : Operator ι}
    (hA : A ∈ localSpace S) (hB : B ∈ localSpace T) : Commute A B := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨a, ha, rfl⟩ := hA
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨b, hb, rfl⟩ := hB
      change tensor a * tensor b = tensor b * tensor a
      rw [tensor_mul, tensor_mul]
      congr 1
      funext i
      by_cases hi : i ∈ S
      · simp [hb i (Finset.disjoint_left.mp h hi)]
      · simp [ha i hi]
    | zero => exact Commute.zero_right _
    | add B C _ _ hB hC => exact hB.add_right hC
    | smul r B _ hB => exact hB.smul_right r
  | zero => exact Commute.zero_left _
  | add A C _ _ hA hC => exact hA.add_left hC
  | smul r A _ hA => exact hA.smul_left r

private theorem localSpace_apply_eq_zero {S : Finset ι} {A : Operator ι}
    (hA : A ∈ localSpace S) {x y : Bits ι} {i : ι} (hi : i ∉ S) (hxy : x i ≠ y i) :
    A x y = 0 := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨a, ha, rfl⟩ := hA
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ha i hi, Matrix.one_apply_ne hxy])
  | zero => rfl
  | add A B _ _ hA hB => simp [hA, hB]
  | smul r A _ hA => simp [hA]

private def restrictBits (S : Finset ι) (x : Bits ι) : Bits {i // i ∈ S} :=
  fun i => x i

private noncomputable def embedOp (S : Finset ι)
    (A : Operator {i // i ∈ S}) : Operator ι :=
  open scoped Classical in
  Matrix.of fun x y => if ∀ i ∉ S, x i = y i then A (restrictBits S x) (restrictBits S y) else 0

private theorem embedOp_mem (S : Finset ι) (A : Operator {i // i ∈ S}) :
    embedOp S A ∈ localSpace S := by
  classical
  let units (u v : Bits {i // i ∈ S}) (i : ι) : Matrix (Fin 2) (Fin 2) ℂ :=
    if h : i ∈ S then Matrix.of (fun a b => if a = u ⟨i, h⟩ ∧ b = v ⟨i, h⟩ then 1 else 0) else 1
  have he : embedOp S A = ∑ u, ∑ v, A u v • tensor (units u v) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : ∀ i ∉ S, x i = y i
    · simp only [embedOp, Matrix.of_apply, ite_eq_left h]
      have hz (u v : Bits {i // i ∈ S}) (hne : u ≠ restrictBits S x ∨ v ≠ restrictBits S y) :
          tensor (units u v) x y = 0 := by
        obtain ⟨i, hi⟩ : ∃ i : {i // i ∈ S}, u i ≠ x i ∨ v i ≠ y i := by
          rcases hne with hu | hv
          · obtain ⟨i, hi⟩ : ∃ i, u i ≠ x i := by
              simpa [funext_iff, restrictBits] using hu
            exact ⟨i, Or.inl hi⟩
          · obtain ⟨i, hi⟩ : ∃ i, v i ≠ y i := by
              simpa [funext_iff, restrictBits] using hv
            exact ⟨i, Or.inr hi⟩
        apply Finset.prod_eq_zero (i := i.val) (Finset.mem_univ _)
        rcases hi with hi | hi
        · simp [units, i.property, Matrix.of_apply, Ne.symm hi]
        · simp [units, i.property, Matrix.of_apply, Ne.symm hi]
      rw [Fintype.sum_eq_single (restrictBits S x)]
      · rw [Fintype.sum_eq_single (restrictBits S y)]
        · suffices tensor (units (restrictBits S x) (restrictBits S y)) x y = 1 by simp [this]
          apply Finset.prod_eq_one
          intro i _
          by_cases hi : i ∈ S
          · simp [units, hi, Matrix.of_apply, restrictBits]
          · simp [units, hi, h i hi]
        · intro v hv
          simp [hz _ _ (Or.inr hv)]
      · intro u hu
        exact Finset.sum_eq_zero (fun v _ => by simp [hz _ _ (Or.inl hu)])
    · push Not at h
      obtain ⟨i, hi, hxy⟩ := h
      have hz (u v : Bits {i // i ∈ S}) : tensor (units u v) x y = 0 := by
        apply Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
        simp [units, hi, Matrix.one_apply_ne hxy]
      simp [embedOp, show ¬ ∀ j ∉ S, x j = y j from fun hh => hxy (hh i hi), hz]
  rw [he]
  exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
    (localSpace S).smul_mem _ (tensor_mem_localSpace fun i hi => by simp [units, hi])

end LocalOperators

section Circuit

variable {N : ℕ}

private def firstWire (g : TwoQubitGate N) : Fin N :=
  ⟨g.i, g.i_lt_j.trans g.j_lt⟩

private def secondWire (g : TwoQubitGate N) : Fin N :=
  ⟨g.j, g.j_lt⟩

private theorem firstWire_ne_secondWire (g : TwoQubitGate N) :
    firstWire g ≠ secondWire g :=
  fun h => g.i_lt_j.ne (congrArg Fin.val h)

private def gateWires (g : TwoQubitGate N) : Finset (Fin N) :=
  {firstWire g, secondWire g}

private def gateSplit (g : TwoQubitGate N) :
    Bits (Fin N) ≃ (Fin 2 × Fin 2) × Bits {k // k ∉ gateWires g} where
  toFun x := ((x (firstWire g), x (secondWire g)), fun i => x i)
  invFun p k := if hi : k = firstWire g then p.1.1 else if hj : k = secondWire g then p.1.2
    else p.2 ⟨k, by simp [gateWires, hi, hj]⟩
  left_inv x := by
    funext k
    by_cases hi : k = firstWire g
    · simp [hi]
    · by_cases hj : k = secondWire g
      · subst k
        simp [hi]
      · simp [hi, hj]
  right_inv p := by
    have h := firstWire_ne_secondWire g
    apply Prod.ext
    · exact Prod.ext (dite_eq_left rfl) (by simp [h.symm])
    · funext ⟨k, hk⟩
      simp [gateWires] at hk
      simp [hk.1, hk.2]

private theorem gateSplit_fill (g : TwoQubitGate N) (x : Bits (Fin N))
    (b : Fin 2 × Fin 2) :
    (gateSplit g).symm (b, (gateSplit g x).2) =
      Function.update (Function.update x (firstWire g) b.1) (secondWire g) b.2 := by
  funext k
  by_cases hi : k = firstWire g
  · subst k
    simp [gateSplit, (firstWire_ne_secondWire g)]
  · by_cases hj : k = secondWire g
    · subst k
      simp [gateSplit, hi]
    · simp [gateSplit, hi, hj]

private noncomputable def gateOp (g : TwoQubitGate N) :
    Matrix.unitaryGroup (Bits (Fin N)) ℂ := by
  let e := Matrix.reindexStarAlgEquiv ℂ ℂ (gateSplit g).symm
  let U := (g.U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  refine ⟨e (U ⊗ₖ 1), Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul,
    ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self g.U,
    Matrix.one_kronecker_one, map_one]

private theorem gateOp_apply (g : TwoQubitGate N) (x y : Bits (Fin N)) :
    (gateOp g : Operator (Fin N)) x y =
      g.U (x (firstWire g), x (secondWire g)) (y (firstWire g), y (secondWire g)) *
        (if (gateSplit g x).2 = (gateSplit g y).2 then 1 else 0) := by
  change _ * (1 : Operator {k // k ∉ gateWires g}) (gateSplit g x).2 (gateSplit g y).2 = _
  rw [Matrix.one_apply, Equiv.symm_symm]
  rfl

private theorem gateOp_local (g : TwoQubitGate N) :
    (gateOp g : Operator (Fin N)) ∈ localSpace (gateWires g) := by
  let evalPair (x : Bits {i // i ∈ gateWires g}) : Fin 2 × Fin 2 :=
    (x ⟨firstWire g, by simp [gateWires]⟩, x ⟨secondWire g, by simp [gateWires]⟩)
  let A : Operator {i // i ∈ gateWires g} := Matrix.of fun x y => g.U (evalPair x) (evalPair y)
  suffices (gateOp g : Operator (Fin N)) = embedOp (gateWires g) A by
    rw [this]
    exact embedOp_mem _ _
  ext x y
  have he : (gateSplit g x).2 = (gateSplit g y).2 ↔ ∀ i ∉ gateWires g, x i = y i := by
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      exact h i i.property
  rw [gateOp_apply]
  by_cases h : ∀ i ∉ gateWires g, x i = y i <;>
    simp [he, h, embedOp, A, evalPair, restrictBits]

private theorem gateOp_mulVec (g : TwoQubitGate N) (ψ : Fin (2 ^ N) → ℂ) :
    (gateOp g : Operator (Fin N)).mulVec (ψ ∘ (bitsEquiv N).symm) =
      g.apply ψ ∘ (bitsEquiv N).symm := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, gateOp_apply]
  rw [← (gateSplit g).symm.sum_comp, Fintype.sum_prod_type]
  unfold TwoQubitGate.apply
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_eq_single (gateSplit g x).2]
  · have h (z : Bits {k // k ∉ gateWires g}) :
        (gateSplit g ((gateSplit g).symm (b, z))).1 = b ∧
          (gateSplit g ((gateSplit g).symm (b, z))).2 = z := by simp
    rw [(h _).2, ite_eq_left rfl, mul_one]
    change g.U (x (firstWire g), x (secondWire g))
        (gateSplit g ((gateSplit g).symm (b, (gateSplit g x).2))).1 * _ = _
    rw [(h _).1, gateSplit_fill]
    have hh := bitsEquiv_setBits g ((bitsEquiv N).symm x) b
    rw [Equiv.apply_symm_apply] at hh
    rw [← show bitsEquiv N (setBits N ((bitsEquiv N).symm x).val g.i g.j b) =
      Function.update (Function.update x (firstWire g) b.1) (secondWire g) b.2 from hh,
      Equiv.symm_apply_apply]
    have hx := Equiv.apply_symm_apply (bitsEquiv N) x
    have hfirst := congrFun hx (firstWire g)
    have hsecond := congrFun hx (secondWire g)
    rw [bitsEquiv_apply] at hfirst hsecond
    change qBit g.i _ = _ at hfirst
    change qBit g.j _ = _ at hsecond
    rw [hfirst, hsecond]
  · intro y hy
    simp [Ne.symm hy]

private noncomputable def gatesOp (L : List (TwoQubitGate N)) :
    Matrix.unitaryGroup (Bits (Fin N)) ℂ :=
  (L.reverse.map gateOp).prod

private theorem gatesOp_cons (g : TwoQubitGate N) (L : List (TwoQubitGate N)) :
    (gatesOp (g :: L) : Operator (Fin N)) = (gatesOp L : Operator (Fin N)) * gateOp g := by
  simp [gatesOp, List.prod_append]

private theorem gatesOp_append (L M : List (TwoQubitGate N)) :
    (gatesOp (L ++ M) : Operator (Fin N)) = (gatesOp M : Operator (Fin N)) * gatesOp L := by
  simp [gatesOp, List.reverse_append, List.prod_append]

private theorem gatesOp_mulVec (L : List (TwoQubitGate N)) (ψ : Fin (2 ^ N) → ℂ) :
    (gatesOp L : Operator (Fin N)).mulVec (ψ ∘ (bitsEquiv N).symm) =
      L.foldl (fun v g => g.apply v) ψ ∘ (bitsEquiv N).symm := by
  induction L generalizing ψ with
  | nil => simp [gatesOp]
  | cons g L ih =>
    rw [gatesOp_cons, ← Matrix.mulVec_mulVec, gateOp_mulVec, ih, List.foldl_cons]

private def neighbors (L : List (TwoQubitGate N)) (i : Fin N) : Finset (Fin N) :=
  match L with
  | [] => {i}
  | g :: tail => if i ∈ gateWires g then gateWires g else neighbors tail i

private theorem mem_neighbors_self (L : List (TwoQubitGate N)) (i : Fin N) :
    i ∈ neighbors L i := by
  induction L with
  | nil => simp [neighbors]
  | cons g L ih => by_cases h : i ∈ gateWires g <;> simp [neighbors, h, ih]

private theorem neighbors_card_le (L : List (TwoQubitGate N)) (i : Fin N) :
    (neighbors L i).card ≤ 2 := by
  induction L with
  | nil => simp [neighbors]
  | cons g L ih =>
    by_cases h : i ∈ gateWires g
    · rw [neighbors, ite_eq_left h]
      simp [gateWires, Finset.card_insert_of_notMem, firstWire_ne_secondWire]
    · simpa [neighbors, h] using ih

private theorem layer_disjoint_cons {g : TwoQubitGate N} {L : List (TwoQubitGate N)}
    (h : IsLayer (g :: L)) {f : TwoQubitGate N} (hf : f ∈ L) :
    Disjoint (gateWires g) (gateWires f) := by
  obtain ⟨hia, hib, hja, hjb⟩ := (List.pairwise_cons.mp h).1 f hf
  simp [gateWires, Finset.disjoint_insert_right,
    firstWire, secondWire, Fin.mk.injEq, hia.symm, hib.symm, hja.symm, hjb.symm]

private theorem neighbors_of_mem {L : List (TwoQubitGate N)} (hL : IsLayer L)
    {g : TwoQubitGate N} (hg : g ∈ L) {i : Fin N} (hi : i ∈ gateWires g) :
    neighbors L i = gateWires g := by
  induction L with
  | nil => simp at hg
  | cons f L ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [neighbors, hi]
    · have hne : i ∉ gateWires f :=
        fun h => Finset.disjoint_left.mp (layer_disjoint_cons hL hg) h hi
      rw [neighbors, ite_eq_right hne, ih (List.pairwise_cons.mp hL).2 hg]

private theorem mem_neighbors_cases {L : List (TwoQubitGate N)} {i j : Fin N}
    (h : j ∈ neighbors L i) :
    j = i ∨ ∃ g ∈ L, i ∈ gateWires g ∧ j ∈ gateWires g := by
  induction L with
  | nil => simpa [neighbors] using h
  | cons g L ih =>
    by_cases hi : i ∈ gateWires g
    · exact Or.inr ⟨g, List.mem_cons_self, hi, by simpa [neighbors, hi] using h⟩
    · rcases ih (by simpa [neighbors, hi] using h) with he | ⟨f, hf, hif, hjf⟩
      · exact Or.inl he
      · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hif, hjf⟩

private def layerCone (L : List (TwoQubitGate N)) (S : Finset (Fin N)) :
    Finset (Fin N) :=
  S.biUnion (neighbors L)

private theorem subset_layerCone (L : List (TwoQubitGate N)) (S : Finset (Fin N)) :
    S ⊆ layerCone L S :=
  fun i hi => Finset.mem_biUnion.mpr ⟨i, hi, mem_neighbors_self L i⟩

private theorem layerCone_card_le (L : List (TwoQubitGate N)) (S : Finset (Fin N)) :
    (layerCone L S).card ≤ 2 * S.card := by
  unfold layerCone
  calc
    _ ≤ ∑ i ∈ S, (neighbors L i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum fun i _ => neighbors_card_le L i
    _ = _ := by simp [mul_comm]

private theorem layerCone_saturated {L : List (TwoQubitGate N)} (hL : IsLayer L)
    {g : TwoQubitGate N} (hg : g ∈ L) (S : Finset (Fin N)) :
    Disjoint (gateWires g) (layerCone L S) ∨ gateWires g ⊆ layerCone L S := by
  classical
  by_cases h : Disjoint (gateWires g) (layerCone L S)
  · exact Or.inl h
  right
  obtain ⟨j, hj, hjS⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hjS
  have hji' : i ∈ neighbors L j := by
    rcases mem_neighbors_cases hji with rfl | ⟨f, hf, hif, hjf⟩
    · exact mem_neighbors_self L j
    · rw [neighbors_of_mem hL hf hjf]
      exact hif
  intro k hk
  have hjn := neighbors_of_mem hL hg hj
  have hig : i ∈ gateWires g := hjn ▸ hji'
  exact Finset.mem_biUnion.mpr ⟨i, hi, (neighbors_of_mem hL hg hig).symm ▸ hk⟩

private def conj (U : Matrix.unitaryGroup (Bits (Fin N)) ℂ) (A : Operator (Fin N)) :
    Operator (Fin N) :=
  (U : Operator (Fin N)) * A * (U : Operator (Fin N))ᴴ

private theorem conj_mul (U V : Matrix.unitaryGroup (Bits (Fin N)) ℂ) (A : Operator (Fin N)) :
    conj (U * V) A = conj U (conj V A) := by
  change (↑U * ↑V : Operator (Fin N)) * A * (↑U * ↑V : Operator (Fin N))ᴴ = _
  simp [conj, Matrix.conjTranspose_mul, mul_assoc]

private theorem conj_gate_local {T : Finset (Fin N)} {g : TwoQubitGate N}
    (hg : Disjoint (gateWires g) T ∨ gateWires g ⊆ T)
    {V : Matrix.unitaryGroup (Bits (Fin N)) ℂ} (hV : (V : Operator (Fin N)) ∈
      localSpace (gateWires g)) {A : Operator (Fin N)} (hA : A ∈ localSpace T) :
    conj V A ∈ localSpace T := by
  rcases hg with hd | hs
  · have hc := localSpace_commute hd hV hA
    have hv : (V : Operator (Fin N)) * (V : Operator (Fin N))ᴴ = 1 := V.property.2
    unfold conj
    rw [hc.eq, mul_assoc, hv, mul_one]
    exact hA
  · have hv := localSpace_mono hs hV
    exact localSpace_mul (localSpace_mul hv hA) (localSpace_star hv)

private theorem conj_gates_local {T : Finset (Fin N)} (L : List (TwoQubitGate N))
    (hL : ∀ g ∈ L, Disjoint (gateWires g) T ∨ gateWires g ⊆ T)
    {A : Operator (Fin N)} (hA : A ∈ localSpace T) :
    conj (gatesOp L) A ∈ localSpace T ∧ conj (gatesOp L)⁻¹ A ∈ localSpace T := by
  induction L generalizing A with
  | nil => simpa [gatesOp, conj] using hA
  | cons g L ih =>
    have he : gatesOp (g :: L) = gatesOp L * gateOp g := Subtype.ext (gatesOp_cons g L)
    have hg := hL g List.mem_cons_self
    have hL' f (hf : f ∈ L) := hL f (List.mem_cons_of_mem _ hf)
    rw [he, conj_mul, mul_inv_rev, conj_mul]
    exact ⟨(ih hL' (conj_gate_local hg (gateOp_local g) hA)).1,
      conj_gate_local hg (localSpace_star (gateOp_local g)) (ih hL' hA).2⟩

private noncomputable def circuitOp (C : List (List (TwoQubitGate N))) :
    Matrix.unitaryGroup (Bits (Fin N)) ℂ :=
  gatesOp C.flatten

private theorem circuitOp_cons (L : List (TwoQubitGate N)) (C : List (List (TwoQubitGate N))) :
    circuitOp (L :: C) = circuitOp C * gatesOp L :=
  Subtype.ext (gatesOp_append L C.flatten)

private theorem forward_local (C : List (List (TwoQubitGate N)))
    (hC : ∀ L ∈ C, IsLayer L) (S : Finset (Fin N)) :
    ∃ T : Finset (Fin N), T.card ≤ 2 ^ C.length * S.card ∧
      ∀ A ∈ localSpace S, conj (circuitOp C) A ∈ localSpace T := by
  induction C generalizing S with
  | nil => exact ⟨S, by simp, by simp [circuitOp, gatesOp, conj]⟩
  | cons L C ih =>
    have hL := hC L List.mem_cons_self
    obtain ⟨T, hT, hA⟩ := ih (fun M hM => hC M (List.mem_cons_of_mem _ hM)) (layerCone L S)
    refine ⟨T, ?_, fun A hAS => ?_⟩
    · simpa [pow_succ, Nat.mul_assoc] using hT.trans
        (Nat.mul_le_mul_left (2 ^ C.length) (layerCone_card_le L S))
    · rw [circuitOp_cons, conj_mul]
      exact hA _ (conj_gates_local L (fun g hg => layerCone_saturated hL hg S)
        (localSpace_mono (subset_layerCone L S) hAS)).1

/-- Pulling an observable back through a layer can at most double its support. -/
private theorem backward_local (C : List (List (TwoQubitGate N)))
    (hC : ∀ L ∈ C, IsLayer L) (S : Finset (Fin N)) :
    ∃ T : Finset (Fin N), S ⊆ T ∧ T.card ≤ 2 ^ C.length * S.card ∧
      ∀ A ∈ localSpace S, conj (circuitOp C)⁻¹ A ∈ localSpace T := by
  induction C with
  | nil => exact ⟨S, le_rfl, by simp, by simp [circuitOp, gatesOp, conj]⟩
  | cons L C ih =>
    have hL := hC L List.mem_cons_self
    obtain ⟨T, hST, hT, hA⟩ := ih (fun M hM => hC M (List.mem_cons_of_mem _ hM))
    refine ⟨layerCone L T, hST.trans (subset_layerCone L T), ?_, fun A hAS => ?_⟩
    · simpa [pow_succ', Nat.mul_assoc] using (layerCone_card_le L T).trans
        (Nat.mul_le_mul_left 2 hT)
    · rw [circuitOp_cons, mul_inv_rev, conj_mul]
      exact (conj_gates_local L (fun g hg => layerCone_saturated hL hg T)
        (localSpace_mono (subset_layerCone L T) (hA _ hAS))).2

end Circuit

section Approximation

open Polynomial Polynomial.Chebyshev

private theorem cheb_lower (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 + (k : ℝ) ^ 2 * t ≤ (T ℝ (k : ℤ)).eval (1 + t) := by
  let a (j : ℕ) := (T ℝ (j : ℤ)).eval (1 + t)
  have step (j : ℕ) : a (j + 2) - a (j + 1) =
      2 * t * a (j + 1) + (a (j + 1) - a j) := by
    simp only [a, Nat.cast_add, Nat.cast_ofNat, T_add_two, eval_sub, eval_mul, eval_ofNat, eval_X]
    ring_nf
  have h (j : ℕ) : 1 + (j : ℝ) ^ 2 * t ≤ a j ∧
      (2 * (j : ℝ) + 1) * t ≤ a (j + 1) - a j := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      push_cast
      have hv : 1 + ((j : ℝ) + 1) ^ 2 * t ≤ a (j + 1) := by
        linarith only [ih.1, ih.2]
      have ha : 1 ≤ a (j + 1) := (le_add_of_nonneg_right (by positivity)).trans hv
      refine ⟨hv, ?_⟩
      rw [show j.succ + 1 = j + 2 by omega, step]
      nlinarith only [ih.2, mul_nonneg ht (sub_nonneg.mpr ha)]
  exact (h k).1

private theorem cheb_mono (k : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (T ℝ (k : ℤ)).eval x ≤ (T ℝ (k : ℤ)).eval y := by
  have hy := hx.trans hxy
  have h := (Real.arcosh_le_arcosh (by linarith : 0 < x) (by linarith : 0 < y)).2 hxy
  rw [← Real.cosh_arcosh hx, ← Real.cosh_arcosh hy, T_real_cosh, T_real_cosh,
    Real.cosh_le_cosh, abs_of_nonneg, abs_of_nonneg]
  · exact mul_le_mul_of_nonneg_left h (by positivity)
  all_goals exact mul_nonneg (by positivity) (Real.arcosh_nonneg (by assumption))

private noncomputable def filterDegree (m i : ℝ) : ℕ :=
  ⌈2 * Real.sqrt (m / i)⌉₊

private noncomputable def filterDenom (m i : ℝ) : ℝ :=
  (T ℝ (filterDegree m i : ℤ)).eval (1 + i / m) - 1

private noncomputable def rootFilter (m i : ℝ) : ℝ[X] :=
  C (filterDenom m i)⁻¹ *
    ((T ℝ (filterDegree m i : ℤ)).comp (C (1 + i / m) - C m⁻¹ * X) - 1)

private theorem filterDenom_ge {m i : ℝ} (hm : 0 < m) (hi : 0 < i) :
    4 ≤ filterDenom m i := by
  have hs := Real.sq_sqrt (show 0 ≤ m / i by positivity)
  have hk : 2 * Real.sqrt (m / i) ≤ (filterDegree m i : ℝ) := Nat.le_ceil _
  have hk2 : 4 * (m / i) ≤ (filterDegree m i : ℝ) ^ 2 := by
    nlinarith only [hs, hk, mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ (filterDegree m i : ℝ) + 2 * Real.sqrt (m / i) by positivity)]
  have h := mul_le_mul_of_nonneg_right hk2 (show 0 ≤ i / m by positivity)
  have he : 4 * (m / i) * (i / m) = 4 := by field_simp
  rw [he] at h
  unfold filterDenom
  linarith only [h, cheb_lower (filterDegree m i) (show 0 ≤ i / m by positivity)]

private theorem rootFilter_eval (m i x : ℝ) :
    (rootFilter m i).eval x =
      ((T ℝ (filterDegree m i : ℤ)).eval (1 + (i - x) / m) - 1) / filterDenom m i := by
  simp only [rootFilter, eval_mul, eval_C, eval_sub, eval_comp, eval_X, eval_one]
  rw [show 1 + i / m - m⁻¹ * x = 1 + (i - x) / m by
    rw [sub_div, div_eq_mul_inv x, mul_comm m⁻¹ x]
    ring]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

private theorem rootFilter_at_zero {m i : ℝ} (hm : 0 < m) (hi : 0 < i) :
    (rootFilter m i).eval 0 = 1 := by
  rw [rootFilter_eval, sub_zero, ← filterDenom, div_self (by linarith [filterDenom_ge hm hi])]

private theorem rootFilter_at_root (m i : ℝ) : (rootFilter m i).eval i = 0 := by
  simp [rootFilter_eval]

private theorem rootFilter_tail {m i x : ℝ} (hm : 0 < m) (hi : 0 < i)
    (hix : i ≤ x) (hxm : x ≤ m) : |(rootFilter m i).eval x| ≤ 1 / 2 := by
  have hdom : 1 + (i - x) / m ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have he : -1 ≤ (i - x) / m := (le_div_iff₀ hm).mpr (by linarith)
      linarith
    · linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hix) hm.le]
  obtain ⟨h₁, h₂⟩ := eval_T_real_mem_Icc (filterDegree m i : ℤ) hdom
  have hd : 0 < filterDenom m i := by linarith [filterDenom_ge hm hi]
  rw [rootFilter_eval, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  apply le_trans (b := 2)
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · linarith [filterDenom_ge hm hi]

private theorem rootFilter_bound {m i x : ℝ} (hm : 0 < m) (hi : 0 < i)
    (hx : 0 ≤ x) (hxm : x ≤ m) : |(rootFilter m i).eval x| ≤ 1 := by
  by_cases hix : i ≤ x
  · exact (rootFilter_tail hm hi hix hxm).trans (by norm_num)
  have h₁ : 1 ≤ 1 + (i - x) / m :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (le_of_not_ge hix)) hm.le)
  have h₂ : 1 + (i - x) / m ≤ 1 + i / m := by gcongr; linarith
  have hl := one_le_eval_T_real (filterDegree m i : ℤ) h₁
  have hu := cheb_mono (filterDegree m i) h₁ h₂
  have hd : 0 < filterDenom m i := by linarith [filterDenom_ge hm hi]
  rw [rootFilter_eval, abs_div, abs_of_pos hd, abs_of_nonneg (sub_nonneg.mpr hl),
    div_le_iff₀ hd, one_mul]
  exact sub_le_sub_right hu 1

private theorem rootFilter_degree (m i : ℝ) :
    (rootFilter m i).natDegree ≤ filterDegree m i := by
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  swap
  · rw [natDegree_one]
    exact Nat.zero_le _
  apply natDegree_comp_le.trans
  rw [natDegree_T, Int.natAbs_natCast]
  have hq : (C (1 + i / m) - C m⁻¹ * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  simpa using Nat.mul_le_mul_left (filterDegree m i) hq

private theorem filterDegree_le {m i : ℝ} (hi : 0 < i) (him : i ≤ m) :
    (filterDegree m i : ℝ) ≤ 3 * Real.sqrt m / Real.sqrt i := by
  have h : 1 ≤ Real.sqrt (m / i) := by
    have hdiv : 1 ≤ m / i := (le_div_iff₀ hi).2 (by simpa using him)
    simpa using Real.sqrt_le_sqrt hdiv
  calc
    _ ≤ 2 * Real.sqrt (m / i) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 3 * Real.sqrt (m / i) := by linarith
    _ = _ := by rw [Real.sqrt_div (hi.le.trans him), mul_div_assoc]

private theorem inv_sqrt_succ_le (j : ℕ) :
    (Real.sqrt ((j : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j) := by
  have ha : 0 < Real.sqrt ((j : ℝ) + 1) := by positivity
  have hb := Real.sqrt_le_sqrt (show (j : ℝ) ≤ (j : ℝ) + 1 by linarith)
  have he : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j) *
      (Real.sqrt ((j : ℝ) + 1) + Real.sqrt j) = 1 := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity),
      Real.sq_sqrt (show 0 ≤ (j : ℝ) by positivity)]
  rw [inv_le_iff_one_le_mul₀ ha]
  nlinarith only [he, sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j)]

private theorem filterDegree_sum_le (m r : ℕ) (hr : r ≤ m) :
    (∑ j ∈ Finset.range r, (filterDegree m (j + 1 : ℕ) : ℝ)) ≤
      6 * Real.sqrt m * Real.sqrt r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hi := ih (by omega)
    have hj := filterDegree_le (m := (m : ℝ)) (i := (r + 1 : ℕ))
      (by positivity) (by exact_mod_cast hr)
    rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] at hj
    linarith only [hi, hj, mul_le_mul_of_nonneg_left (inv_sqrt_succ_le r)
      (show 0 ≤ 3 * Real.sqrt m by positivity)]

/-- Give each of the first `r` positive integer weights a root, then repeat the final
filter to suppress every weight above those roots. -/
private theorem exists_approximation (m r : ℕ) (hr : r ≤ m) :
    ∃ P : ℝ[X], P.eval 0 = 1 ∧ (P.natDegree : ℝ) ≤ 9 * Real.sqrt m * Real.sqrt r ∧
      ∀ j : ℕ, 0 < j → j ≤ m → |P.eval (j : ℝ)| ≤ (1 / 2 : ℝ) ^ r := by
  by_cases h : r = 0
  · subst r
    exact ⟨1, by simp, by simp, by simp⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero h
  have hmpos : (0 : ℝ) < m := hrpos.trans_le (by exact_mod_cast hr)
  let Q := ∏ j ∈ Finset.range r, rootFilter (m : ℝ) (j + 1 : ℕ)
  let R := rootFilter (m : ℝ) (r : ℝ)
  have hQ0 : Q.eval 0 = 1 := by
    simp only [Q, eval_prod]
    exact Finset.prod_eq_one fun j _ => rootFilter_at_zero hmpos (by positivity)
  have hR0 : R.eval 0 = 1 := rootFilter_at_zero hmpos hrpos
  refine ⟨Q * R ^ r, by simp [hQ0, hR0], ?_, ?_⟩
  · have hQ : (Q.natDegree : ℝ) ≤ 6 * Real.sqrt m * Real.sqrt r := by
      apply le_trans _ (filterDegree_sum_le m r hr)
      exact_mod_cast (natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun j _ => rootFilter_degree (m : ℝ) (j + 1 : ℕ))
    have hR : ((R ^ r).natDegree : ℝ) ≤ 3 * Real.sqrt m * Real.sqrt r := by
      have hnd : ((R ^ r).natDegree : ℝ) ≤ (r : ℝ) * filterDegree m r := by
        exact_mod_cast natDegree_pow_le_of_le r (rootFilter_degree (m : ℝ) (r : ℝ))
      have he : (r : ℝ) * (3 * Real.sqrt m / Real.sqrt r) =
          3 * Real.sqrt m * Real.sqrt r := by
        have hs := Real.sq_sqrt hrpos.le
        field_simp
        linarith only [hs]
      rw [← he]
      exact hnd.trans (mul_le_mul_of_nonneg_left (filterDegree_le hrpos (by exact_mod_cast hr))
        hrpos.le)
    have hmul : (↑(Q * R ^ r).natDegree : ℝ) ≤ ↑Q.natDegree + ↑(R ^ r).natDegree := by
      exact_mod_cast natDegree_mul_le
    linarith only [hmul, hQ, hR]
  · intro j hj hjm
    rw [eval_mul, eval_pow, abs_mul, abs_pow]
    by_cases hjr : j ≤ r
    · have hz : Q.eval (j : ℝ) = 0 := by
        rw [show Q.eval (j : ℝ) = ∏ k ∈ Finset.range r,
          (rootFilter (m : ℝ) (k + 1 : ℕ)).eval (j : ℝ) by simp only [Q, eval_prod]]
        apply Finset.prod_eq_zero (i := j - 1) (Finset.mem_range.mpr (by omega))
        rw [show j - 1 + 1 = j by omega]
        exact rootFilter_at_root _ _
      simp [hz]
    · have hQ : |Q.eval (j : ℝ)| ≤ 1 := by
        simp only [Q, eval_prod, Finset.abs_prod]
        apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
        intro k _
        exact rootFilter_bound hmpos (by positivity) (by positivity) (by exact_mod_cast hjm)
      have hR : |R.eval (j : ℝ)| ≤ 1 / 2 :=
        rootFilter_tail hmpos hrpos (by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hjr))
          (by exact_mod_cast hjm)
      calc
        _ ≤ 1 * (1 / 2 : ℝ) ^ r :=
          mul_le_mul hQ (pow_le_pow_left₀ (abs_nonneg _) hR _) (by positivity) zero_le_one
        _ = _ := one_mul _

end Approximation

section Measurement

open MathlibExt.LinearAlgebra.Matrix.PartialTrace

private theorem tensor_conj_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} (U : ι → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ i, U i * (U i)ᴴ = 1)
    {A : Operator ι} (hA : A ∈ localSpace S) :
    tensor U * A * (tensor U)ᴴ ∈ localSpace S := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨a, ha, rfl⟩ := hA
    rw [tensor_star, tensor_mul, tensor_mul]
    exact tensor_mem_localSpace (fun i hi => by rw [ha i hi, mul_one, hU])
  | zero => simp
  | add A B _ _ hA hB => simpa [mul_add, add_mul] using (localSpace S).add_mem hA hB
  | smul r A _ hA => simpa [Matrix.mul_smul, Matrix.smul_mul] using (localSpace S).smul_mem r hA

private theorem diagonal_local {ι : Type*} [Fintype ι]
    (S : Finset ι) (f : Bits {i // i ∈ S} → ℂ) :
    (open scoped Classical in Matrix.diagonal (f ∘ restrictBits S)) ∈ localSpace S := by
  classical
  suffices Matrix.diagonal (f ∘ restrictBits S) = embedOp S (Matrix.diagonal f) by
    rw [this]
    exact embedOp_mem _ _
  ext x y
  by_cases h : ∀ i ∉ S, x i = y i
  · have he : restrictBits S x = restrictBits S y ↔ x = y := by
      refine ⟨fun hr => funext fun i => ?_, fun hxy => congrArg (restrictBits S) hxy⟩
      by_cases hi : i ∈ S
      · exact congrFun hr ⟨i, hi⟩
      · exact h i hi
    simp only [embedOp, Matrix.of_apply, ite_eq_left h, Matrix.diagonal_apply, he,
      Function.comp_apply]
  · have hxy : x ≠ y := fun hxy => h (fun i _ => congrFun hxy i)
    simp only [embedOp, Matrix.of_apply, ite_eq_right h, Matrix.diagonal_apply, ite_eq_right hxy]

private def outBits {n a : ℕ} (x : Bits (Fin (n + a))) : Bits (Fin n) :=
  fun i => x (Fin.castAdd a i)

private def outWires (n a : ℕ) : Finset (Fin (n + a)) :=
  Finset.univ.map (Fin.castAddEmb a)

private theorem outWires_card (n a : ℕ) : (outWires n a).card = n := by
  simp [outWires]

private theorem outBits_hamming_le {n a : ℕ} (x y : Bits (Fin (n + a))) :
    hammingDist (outBits x) (outBits y) ≤ hammingDist x y := by
  let F := Finset.univ.filter (fun i : Fin n => outBits x i ≠ outBits y i)
  change F.card ≤ _
  rw [← Finset.card_map (Fin.castAddEmb a)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

private noncomputable def indicatorOp {α : Type*} [DecidableEq α] (S : Set α) :
    Matrix α α ℂ :=
  open scoped Classical in Matrix.diagonal (fun i => if i ∈ S then 1 else 0)

private theorem indicatorOp_apply {α : Type*} [DecidableEq α] (S : Set α) (i j : α) :
    indicatorOp S i j = (open scoped Classical in if i = j ∧ i ∈ S then 1 else 0) := by
  classical
  by_cases h : i = j
  · subst j
    simp [indicatorOp]
  · simp [indicatorOp, h]

private theorem indicatorOp_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set α) (v : α → ℂ) (i : α) :
    (indicatorOp S).mulVec v i = (open scoped Classical in if i ∈ S then v i else 0) := by
  classical
  by_cases h : i ∈ S <;> simp [indicatorOp, Matrix.mulVec_diagonal, h]

private theorem outputMask_local {n a : ℕ} (S : Set (Bits (Fin n))) :
    indicatorOp (outBits ⁻¹' S : Set (Bits (Fin (n + a)))) ∈ localSpace (outWires n a) := by
  classical
  let f (x : Bits {i // i ∈ outWires n a}) : ℂ :=
    if (fun i : Fin n => x ⟨Fin.castAdd a i, Finset.mem_map.mpr
        ⟨i, Finset.mem_univ i, rfl⟩⟩) ∈ S then 1 else 0
  exact diagonal_local _ f

private noncomputable def basisFactor {n a : ℕ}
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin (n + a)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if h : i.val < n then (B ⟨i.val, h⟩ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ else 1

private theorem basisFactor_star_mul {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin (n + a)) : (basisFactor B i)ᴴ * basisFactor B i = 1 := by
  unfold basisFactor
  split
  · rw [Matrix.conjTranspose_conjTranspose]
    exact (B _).property.2
  · simp

private theorem basisFactor_mul_star {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin (n + a)) : basisFactor B i * (basisFactor B i)ᴴ = 1 := by
  unfold basisFactor
  split
  · rw [Matrix.conjTranspose_conjTranspose]
    exact (B _).property.1
  · simp

private noncomputable def basisOp {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Bits (Fin (n + a))) ℂ :=
  ⟨tensor (basisFactor B), Matrix.mem_unitaryGroup_iff.mpr (by
    change tensor (basisFactor B) * (tensor (basisFactor B))ᴴ = 1
    rw [tensor_star, tensor_mul]
    simp only [basisFactor_mul_star, tensor_one])⟩

private theorem basisOp_local {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (U : Matrix.unitaryGroup (Bits (Fin (n + a))) ℂ) (S : Finset (Fin (n + a)))
    (A : Operator (Fin (n + a))) (h : conj U A ∈ localSpace S) :
    conj (basisOp B * U) A ∈ localSpace S := by
  rw [conj_mul]
  exact tensor_conj_local (basisFactor B) (basisFactor_mul_star B) h

private theorem basisOp_inv_local {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    {S : Finset (Fin (n + a))} {A : Operator (Fin (n + a))} (hA : A ∈ localSpace S) :
    conj (basisOp (a := a) B)⁻¹ A ∈ localSpace S := by
  change (tensor (basisFactor B))ᴴ * A * ((tensor (basisFactor B))ᴴ)ᴴ ∈ localSpace S
  rw [tensor_star]
  exact tensor_conj_local (fun i => (basisFactor B i)ᴴ)
    (fun i => by rw [Matrix.conjTranspose_conjTranspose, basisFactor_star_mul]) hA

private theorem bits_split_low {n a : ℕ} (p : Fin (2 ^ n)) (r : Fin (2 ^ a)) (i : Fin n) :
    bitsEquiv (n + a) (qubitSplit n a (p, r)) (Fin.castAdd a i) = bitsEquiv n p i := by
  apply Fin.ext
  simp only [bitsEquiv_apply, qBit, qubitSplit_apply_val, Fin.val_castAdd]
  rw [add_comm]
  have hb := Nat.testBit_two_pow_mul_add r.val p.isLt i.val
  rw [ite_eq_left i.isLt] at hb
  simpa only [Nat.toNat_testBit] using congrArg Bool.toNat hb

private theorem bits_split_high {n a : ℕ} (p : Fin (2 ^ n)) (r : Fin (2 ^ a)) (i : Fin a) :
    bitsEquiv (n + a) (qubitSplit n a (p, r)) (Fin.natAdd n i) = bitsEquiv a r i := by
  apply Fin.ext
  simp only [bitsEquiv_apply, qBit, qubitSplit_apply_val, Fin.val_natAdd]
  rw [add_comm p.val]
  have hb := Nat.testBit_two_pow_mul_add r.val p.isLt (n + i.val)
  rw [ite_eq_right (by omega : ¬ n + i.val < n), Nat.add_sub_cancel_left] at hb
  simpa only [Nat.toNat_testBit] using congrArg Bool.toNat hb

private def splitIndex (n a : ℕ) :
    Bits (Fin n) × Fin (2 ^ a) ≃ Bits (Fin (n + a)) :=
  ((bitsEquiv n).symm.prodCongr (Equiv.refl _)).trans ((qubitSplit n a).trans (bitsEquiv (n + a)))

private theorem outBits_splitIndex {n a : ℕ} (x : Bits (Fin n)) (r : Fin (2 ^ a)) :
    outBits (splitIndex n a (x, r)) = x := by
  funext i
  change bitsEquiv (n + a) (qubitSplit n a ((bitsEquiv n).symm x, r)) (Fin.castAdd a i) = x i
  rw [bits_split_low, Equiv.apply_symm_apply]

private theorem basisOp_apply {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (x : Bits (Fin n)) (p : Fin (2 ^ n)) (r t : Fin (2 ^ a)) :
    (basisOp (a := a) B : Operator (Fin (n + a))) (splitIndex n a (x, r))
      (bitsEquiv (n + a) (qubitSplit n a (p, t))) =
      star (productBasisVector B x p) * (if r = t then 1 else 0) := by
  change (∏ i : Fin (n + a), basisFactor B i
    (bitsEquiv _ (qubitSplit n a ((bitsEquiv n).symm x, r)) i)
    (bitsEquiv _ (qubitSplit n a (p, t)) i)) = _
  rw [Fin.prod_univ_add]
  have hlo : (∏ i : Fin n, basisFactor B (Fin.castAdd a i)
      (bitsEquiv _ (qubitSplit n a ((bitsEquiv n).symm x, r)) (Fin.castAdd a i))
      (bitsEquiv _ (qubitSplit n a (p, t)) (Fin.castAdd a i))) =
      star (productBasisVector B x p) := by
    rw [productBasisVector, star_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [bits_split_low, bits_split_low, Equiv.apply_symm_apply, bitsEquiv_apply]
    simp [basisFactor, i.isLt, Matrix.conjTranspose_apply]
  rw [hlo]
  congr 1
  have hhi (i : Fin a) : ¬ (Fin.natAdd n i).val < n := by
    simp only [Fin.val_natAdd]
    omega
  simp only [bits_split_high, basisFactor, dite_eq_right (hhi _)]
  change tensor (fun _ : Fin a => 1) (bitsEquiv a r) (bitsEquiv a t) = _
  simp only [tensor_one, Matrix.one_apply, Equiv.apply_eq_iff_eq]

private theorem basisOp_mulVec {n a : ℕ} (ψ : Fin (2 ^ (n + a)) → ℂ)
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (x : Bits (Fin n)) (r : Fin (2 ^ a)) :
    (basisOp (a := a) B : Operator (Fin (n + a))).mulVec (ψ ∘ (bitsEquiv (n + a)).symm)
      (splitIndex n a (x, r)) =
      ∑ p, star (productBasisVector B x p) * ψ (qubitSplit n a (p, r)) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← ((qubitSplit n a).trans (bitsEquiv (n + a))).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Equiv.trans_apply, basisOp_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_eq_single r]
  · simp
  · intro t ht
    simp [ht.symm]

private noncomputable def normSqSum {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

private theorem normSqSum_nonneg {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ normSqSum v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem born_rule {n a : ℕ} (ψ : Fin (2 ^ (n + a)) → ℂ)
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (S : Set (Bits (Fin n))) :
    productBasisMass (reducedState n a ψ) B S =
      normSqSum ((indicatorOp (outBits ⁻¹' S)).mulVec
        ((basisOp (a := a) B : Operator (Fin (n + a))).mulVec (ψ ∘ (bitsEquiv (n + a)).symm))) := by
  classical
  unfold normSqSum productBasisMass
  rw [← (splitIndex n a).sum_comp, Fintype.sum_prod_type]
  rw [← Set.filter_mem_univ_eq_toFinset S, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [indicatorOp_mulVec, Set.mem_preimage, outBits_splitIndex, basisOp_mulVec]
  by_cases hx : x ∈ S
  · simp only [hx, ite_true]
    let F (r : Fin (2 ^ a)) := ∑ p, star (productBasisVector B x p) * ψ (qubitSplit n a (p, r))
    let G (p q : Fin (2 ^ n)) (r : Fin (2 ^ a)) :=
      star (productBasisVector B x p) * ((ψ (qubitSplit n a (p, r)) *
        star (ψ (qubitSplit n a (q, r)))) * productBasisVector B x q)
    have hinner :
        star (productBasisVector B x) ⬝ᵥ
          (reducedState n a ψ).mulVec (productBasisVector B x) =
          ∑ r, F r * star (F r) := by
      calc
        _ = ∑ p, ∑ q, ∑ r, G p q r := by
          simp only [G, dotProduct, Matrix.mulVec, reducedState, partialTraceRight_apply,
            Matrix.of_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ p, ∑ r, ∑ q, G p q r :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ p, ∑ q, G p q r := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r _
          simp only [F, star_sum, star_mul, star_star]
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro q _
          simp only [G]
          ring
    rw [hinner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r _
    change (F r * (starRingEnd ℂ) (F r)).re = ‖F r‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simp [hx]

end Measurement

section BandedOperators

open Polynomial

variable {N : ℕ}

/-- A matrix of bandwidth `k` cannot connect strings differing in more than `k` places. -/
private def Banded (k : ℕ) (A : Operator (Fin N)) : Prop :=
  ∀ x y, k < hammingDist x y → A x y = 0

private theorem banded_of_local {S : Finset (Fin N)} {A : Operator (Fin N)}
    (hA : A ∈ localSpace S) {k : ℕ} (hk : S.card ≤ k) : Banded k A := by
  intro x y hxy
  by_contra hne
  have hsub : (Finset.univ.filter fun i => x i ≠ y i) ⊆ S := by
    intro i hi
    by_contra hn
    exact hne (localSpace_apply_eq_zero hA hn (Finset.mem_filter.mp hi).2)
  exact (not_lt_of_ge ((Finset.card_le_card hsub).trans hk)) hxy

private theorem banded_one : Banded 0 (1 : Operator (Fin N)) := by
  intro x y h
  exact Matrix.one_apply_ne (hammingDist_pos.mp h)

private theorem banded_mul {k l : ℕ} {A B : Operator (Fin N)}
    (hA : Banded k A) (hB : Banded l B) : Banded (k + l) (A * B) := by
  intro x z hxz
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : k < hammingDist x y
  · rw [hA _ _ h, zero_mul]
  · have hb : l < hammingDist y z := by
      have hh := hammingDist_triangle x y z
      omega
    rw [hB _ _ hb, mul_zero]

private theorem banded_pow {k : ℕ} {A : Operator (Fin N)} (hA : Banded k A) (j : ℕ) :
    Banded (j * k) (A ^ j) := by
  induction j with
  | zero => simpa using (banded_one (N := N))
  | succ j ih => simpa [pow_succ, Nat.succ_mul] using banded_mul ih hA

private theorem conj_op_mul (U : Matrix.unitaryGroup (Bits (Fin N)) ℂ)
    (A B : Operator (Fin N)) : conj U (A * B) = conj U A * conj U B := by
  have hu : (U : Operator (Fin N))ᴴ * (U : Operator (Fin N)) = 1 := U.property.1
  unfold conj
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc (U : Operator (Fin N))ᴴ, hu, one_mul]

private theorem conj_pow (U : Matrix.unitaryGroup (Bits (Fin N)) ℂ)
    (A : Operator (Fin N)) (j : ℕ) : conj U (A ^ j) = conj U A ^ j := by
  induction j with
  | zero =>
    have hu : (U : Operator (Fin N)) * (U : Operator (Fin N))ᴴ = 1 := U.property.2
    simp [conj, hu]
  | succ j ih => rw [pow_succ, pow_succ, conj_op_mul, ih]

private def weight (K : Finset (Fin N)) (x : Bits (Fin N)) : ℕ :=
  (K.filter fun i => x i ≠ 0).card

private theorem weight_le (K : Finset (Fin N)) (x : Bits (Fin N)) : weight K x ≤ K.card :=
  Finset.card_filter_le _ _

private theorem weight_eq_zero {K : Finset (Fin N)} {x : Bits (Fin N)} :
    weight K x = 0 ↔ ∀ i ∈ K, x i = 0 := by
  simp [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private noncomputable def weightOp (K : Finset (Fin N)) : Operator (Fin N) :=
  Matrix.diagonal (fun x => (weight K x : ℂ))

private theorem weightOp_sum (K : Finset (Fin N)) :
    weightOp K = ∑ i ∈ K, indicatorOp {x : Bits (Fin N) | x i ≠ 0} := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp only [weightOp, Matrix.diagonal_apply_eq, Matrix.sum_apply, indicatorOp_apply,
      true_and, Set.mem_ofPred_eq]
    change ((K.filter fun i => x i ≠ 0).card : ℂ) = _
    rw [Finset.card_filter]
    push_cast
    rfl
  · simp [weightOp, Matrix.sum_apply, indicatorOp_apply, h]

private theorem nonzeroBit_local (i : Fin N) :
    indicatorOp {x : Bits (Fin N) | x i ≠ 0} ∈ localSpace {i} := by
  classical
  let f (x : Bits {j // j ∈ ({i} : Finset (Fin N))}) : ℂ :=
    if x ⟨i, Finset.mem_singleton_self i⟩ ≠ 0 then 1 else 0
  have h := diagonal_local {i} f
  convert h using 1
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases hx : x i = 0 <;> simp [indicatorOp, f, restrictBits, hx]
  · simp [indicatorOp, Matrix.diagonal_apply_ne _ hxy]

private theorem weightOp_banded {n a : ℕ} (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (C : List (List (TwoQubitGate (n + a)))) (hC : ∀ L ∈ C, IsLayer L)
    (K : Finset (Fin (n + a))) {k : ℕ} (hk : 2 ^ C.length ≤ k) :
    Banded k (conj (basisOp B * circuitOp C) (weightOp K)) := by
  intro x y hxy
  rw [weightOp_sum]
  simp only [conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨T, hT, ht⟩ := forward_local C hC {i}
  rw [Finset.card_singleton, mul_one] at hT
  have h := basisOp_local B (circuitOp C) T _ (ht _ (nonzeroBit_local i))
  exact banded_of_local h (hT.trans hk) _ _ hxy

private noncomputable def polynomialOp (K : Finset (Fin N)) (P : ℝ[X]) : Operator (Fin N) :=
  Matrix.diagonal (fun x => Complex.ofReal (P.eval (weight K x : ℝ)))

private theorem polynomialOp_eq_sum (K : Finset (Fin N)) (P : ℝ[X]) :
    polynomialOp K P = ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j : ℂ) • weightOp K ^ j := by
  ext x y
  simp only [weightOp, Matrix.diagonal_pow, Matrix.sum_apply, Matrix.smul_apply,
    polynomialOp, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp only [ite_true, Pi.pow_apply, smul_eq_mul]
    have he := congrArg (fun Q : ℝ[X] => Q.eval (weight K x : ℝ))
      (P.as_sum_range_C_mul_X_pow)
    have hev : P.eval (weight K x : ℝ) =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (weight K x : ℝ) ^ j := by
      simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using he
    rw [hev]
    push_cast
    rfl
  · simp [h]

private theorem polynomialOp_banded (U : Matrix.unitaryGroup (Bits (Fin N)) ℂ)
    {K : Finset (Fin N)} {k : ℕ} (hK : Banded k (conj U (weightOp K))) (P : ℝ[X]) :
    Banded (P.natDegree * k) (conj U (polynomialOp K P)) := by
  intro x y hxy
  rw [polynomialOp_eq_sum]
  have he :
      conj U (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) • weightOp K ^ j) =
        ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) • conj U (weightOp K) ^ j := by
    simp only [conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((P.coeff j : ℂ) • ·) (conj_pow U (weightOp K) j)
  rw [he, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Matrix.smul_apply, banded_pow hK j x y
    (lt_of_le_of_lt (Nat.mul_le_mul_right k (by simpa using Finset.mem_range.mp hj)) hxy),
    smul_zero]

end BandedOperators

section ProjectionEstimate

open Polynomial

private def pairing {α : Type*} [Fintype α] (x y : α → ℂ) : ℂ :=
  star x ⬝ᵥ y

private theorem pairing_self {α : Type*} [Fintype α] (x : α → ℂ) :
    pairing x x = (normSqSum x : ℂ) := by
  simp only [pairing, dotProduct, Pi.star_apply, normSqSum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (starRingEnd ℂ) (x i) * x i = Complex.ofReal (‖x i‖ ^ 2)
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem pairing_mulVec_left {α : Type*} [Fintype α]
    (A : Matrix α α ℂ) (x y : α → ℂ) :
    pairing (A.mulVec x) y = pairing x (Aᴴ.mulVec y) := by
  rw [pairing, pairing, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private theorem normSqSum_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (x : α → ℂ) :
    normSqSum ((U : Matrix α α ℂ).mulVec x) = normSqSum x := by
  apply Complex.ofReal_injective
  rw [← pairing_self, ← pairing_self, pairing_mulVec_left, Matrix.mulVec_mulVec]
  have h : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := U.property.1
  rw [h, Matrix.one_mulVec]

private theorem pairing_mask {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set α) (x : α → ℂ) :
    pairing x ((indicatorOp S).mulVec x) = (normSqSum ((indicatorOp S).mulVec x) : ℂ) := by
  rw [← pairing_self]
  unfold pairing dotProduct
  apply Finset.sum_congr rfl
  intro i _
  classical
  by_cases hi : i ∈ S <;> simp [indicatorOp_mulVec, hi]

private theorem normSqSum_mask_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set α) (x : α → ℂ) :
    normSqSum ((indicatorOp S).mulVec x) ≤ normSqSum x := by
  apply Finset.sum_le_sum
  intro i _
  classical
  by_cases hi : i ∈ S <;> simp [indicatorOp_mulVec, hi]

private theorem pairing_diagonal_bound {α : Type*} [Fintype α] [DecidableEq α]
    (f x y : α → ℂ) {ε : ℝ} (hf : ∀ i, ‖f i‖ ≤ ε) :
    ‖pairing x ((Matrix.diagonal f).mulVec y)‖ ^ 2 ≤
      ε ^ 2 * (normSqSum x * normSqSum y) := by
  have hb : ‖pairing x ((Matrix.diagonal f).mulVec y)‖ ≤
      ε * (∑ i, ‖x i‖ * ‖y i‖) := by
    simp only [pairing, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simpa only [norm_mul, norm_star, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hf i) (show 0 ≤ ‖x i‖ * ‖y i‖ by positivity)
  calc
    _ ≤ (ε * (∑ i, ‖x i‖ * ‖y i‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖y i‖)) (sq_nonneg ε)

private def zeroKet {N : ℕ} : Bits (Fin N) → ℂ :=
  fun x => if x = 0 then 1 else 0

private theorem zeroKet_eq {N : ℕ} : zeroKet = zeroState N ∘ (bitsEquiv N).symm := by
  funext x
  have h : ((bitsEquiv N).symm x).val = 0 ↔ x = 0 := by
    rw [← bitsEquiv_zero N]
    exact ⟨fun h => (bitsEquiv N).symm.injective (Fin.ext (by simpa using h)),
      fun h => by simp [h]⟩
  simp [zeroKet, zeroState, h]

private theorem normSqSum_zeroKet (N : ℕ) : normSqSum (zeroKet (N := N)) = 1 := by
  simp [normSqSum, zeroKet, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

private theorem pairing_zeroKet {N : ℕ} (w : Bits (Fin N) → ℂ) :
    pairing zeroKet w = w 0 := by
  simp [pairing, dotProduct, Pi.star_apply, zeroKet, apply_ite star, ite_mul]

private theorem pairing_singleton_zero {N : ℕ} (x y : Bits (Fin N) → ℂ) :
    pairing x ((indicatorOp {0}).mulVec y) = star (x 0) * y 0 := by
  simp [pairing, dotProduct, Pi.star_apply, indicatorOp_mulVec, mul_ite]

private theorem pairing_vanish {n a : ℕ} (S T : Set (Bits (Fin n))) {d : ℕ}
    (hsep : ∀ x ∈ S, ∀ y ∈ T, d < hammingDist x y)
    {A : Operator (Fin (n + a))} (hA : Banded d A) (ψ : Bits (Fin (n + a)) → ℂ) :
    pairing ((indicatorOp (outBits ⁻¹' S)).mulVec ψ)
      (A.mulVec ((indicatorOp (outBits ⁻¹' T)).mulVec ψ)) = 0 := by
  classical
  simp only [pairing, dotProduct, Pi.star_apply, indicatorOp_mulVec, Set.mem_preimage]
  apply Finset.sum_eq_zero
  intro x _
  change star (if outBits x ∈ S then ψ x else 0) *
    (∑ y, A x y * (indicatorOp (outBits ⁻¹' T)).mulVec ψ y) = 0
  simp only [indicatorOp_mulVec, Set.mem_preimage]
  by_cases hx : outBits x ∈ S
  · suffices (∑ y, A x y * (if outBits y ∈ T then ψ y else 0)) = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : outBits y ∈ T
    · rw [hA _ _ ((hsep _ hx _ hy).trans_le (outBits_hamming_le _ _)), zero_mul]
    · simp [hy]
  · simp [hx]

/-- Bound the overlap of two separated projections using a banded approximation of the
projector onto zero input on the backwards light cone. -/
private theorem concentration_from_polynomial {n a : ℕ}
    (U : Matrix.unitaryGroup (Bits (Fin (n + a))) ℂ)
    (K : Finset (Fin (n + a))) (S T : Set (Bits (Fin n)))
    (hT : conj U⁻¹ (indicatorOp (outBits ⁻¹' T)) ∈ localSpace K)
    (P : ℝ[X]) (hP0 : P.eval 0 = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ j : ℕ, 0 < j → j ≤ K.card → |P.eval (j : ℝ)| ≤ ε) {k : ℕ}
    (hband : Banded k (conj U (polynomialOp K P)))
    (hsep : ∀ x ∈ S, ∀ y ∈ T, k < hammingDist x y) :
    let ψ := (U : Operator (Fin (n + a))).mulVec zeroKet
    normSqSum ((indicatorOp (outBits ⁻¹' S)).mulVec ψ) *
      normSqSum ((indicatorOp (outBits ⁻¹' T)).mulVec ψ) ≤ ε ^ 2 := by
  classical
  let V : Operator (Fin (n + a)) := U
  let ψ := V.mulVec zeroKet
  let v (R : Set (Bits (Fin n))) := (indicatorOp (outBits ⁻¹' R)).mulVec ψ
  let w (R : Set (Bits (Fin n))) := Vᴴ.mulVec (v R)
  let p (R : Set (Bits (Fin n))) := normSqSum (v R)
  have hw (R : Set (Bits (Fin n))) : normSqSum (w R) = p R :=
    normSqSum_unitary U⁻¹ (v R)
  have hw0 (R : Set (Bits (Fin n))) : w R 0 = (p R : ℂ) := by
    rw [← pairing_zeroKet (w R)]
    change pairing zeroKet (Vᴴ.mulVec (v R)) = _
    rw [← pairing_mulVec_left]
    exact pairing_mask _ _
  have hlocal : w T = (conj U⁻¹ (indicatorOp (outBits ⁻¹' T))).mulVec zeroKet := by
    change Vᴴ.mulVec ((indicatorOp (outBits ⁻¹' T)).mulVec (V.mulVec zeroKet)) =
      (Vᴴ * indicatorOp (outBits ⁻¹' T) * (Vᴴ)ᴴ).mulVec zeroKet
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hz {x : Bits (Fin (n + a))} {i : Fin (n + a)} (hi : i ∉ K) (hxi : x i ≠ 0) :
      w T x = 0 := by
    rw [hlocal]
    let A := conj U⁻¹ (indicatorOp (outBits ⁻¹' T))
    change ∑ y, A x y * zeroKet y = 0
    simp [zeroKet, mul_ite, localSpace_apply_eq_zero hT hi (show x i ≠ (0 : Bits _) i from hxi), A]
  let Z := indicatorOp {x : Bits (Fin (n + a)) | weight K x = 0}
  have hZ : Z.mulVec (w T) = (indicatorOp {0}).mulVec (w T) := by
    funext x
    simp only [Z, indicatorOp_mulVec, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_cases hx : x = 0
    · subst x
      simp [weight]
    by_cases hxx : weight K x = 0
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        simpa [funext_iff] using hx
      have hiK : i ∉ K := fun hh => hi (weight_eq_zero.mp hxx i hh)
      simp [hxx, hx, hz hiK hi]
    · simp [hxx, hx]
  let Q := polynomialOp K P
  have hQ : pairing (w S) (Q.mulVec (w T)) = 0 := by
    calc
      _ = pairing (v S) ((conj U Q).mulVec (v T)) := by
        unfold w conj
        rw [pairing_mulVec_left, Matrix.conjTranspose_conjTranspose]
        simp only [← Matrix.mulVec_mulVec, V]
      _ = 0 := pairing_vanish S T hsep hband ψ
  let f (x : Bits (Fin (n + a))) : ℂ :=
    (if weight K x = 0 then 1 else 0) - Complex.ofReal (P.eval (weight K x : ℝ))
  have hdiff : Matrix.diagonal f = Z - Q := by
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases hx : weight K x = 0 <;> simp [Z, Q, f, indicatorOp, polynomialOp, hx]
    · simp [Z, Q, indicatorOp, polynomialOp, Matrix.diagonal_apply_ne _ hxy]
  have hf (x : Bits (Fin (n + a))) : ‖f x‖ ≤ ε := by
    by_cases hx : weight K x = 0
    · simp [f, hx, hP0, hε]
    · simpa [f, hx, Complex.norm_real] using
        hP (weight K x) (Nat.pos_of_ne_zero hx) (weight_le K x)
  have hinner : pairing (w S) ((Matrix.diagonal f).mulVec (w T)) = (p S * p T : ℝ) := by
    rw [hdiff, Matrix.sub_mulVec]
    simp only [pairing, dotProduct_sub] at hQ ⊢
    rw [hQ, sub_zero]
    change pairing (w S) (Z.mulVec (w T)) = _
    rw [hZ, pairing_singleton_zero, hw0, hw0]
    simp
  have hc := pairing_diagonal_bound f (w S) (w T) hf
  rw [hinner, hw S, hw T, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hc
  change p S * p T ≤ _
  by_contra! hn
  have hp : 0 < p S * p T := (sq_nonneg ε).trans_lt hn
  nlinarith only [hc, mul_pos hp (sub_pos.mpr hn)]

end ProjectionEstimate

private theorem exponential_rounding (t : ℝ) :
    ((1 / 2 : ℝ) ^ ⌊t⌋₊) ^ 2 ≤ 4 * Real.exp (-t) := by
  have he : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    rw [← one_div]
    exact (le_div_iff₀ (Real.exp_pos 1)).2 (by linarith [Real.exp_one_lt_three])
  calc
    _ = ((1 / 2 : ℝ) ^ 2) ^ ⌊t⌋₊ := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (Real.exp (-1)) ^ ⌊t⌋₊ := pow_le_pow_left₀ (by positivity) he _
    _ = Real.exp (-(⌊t⌋₊ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (1 - t) := Real.exp_le_exp.mpr (by linarith [Nat.lt_floor_add_one t])
    _ ≤ _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (by positivity)

open Polynomial in
private theorem approximation_at_distance {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {D : ℝ}
    (hD : 0 < D) (hDm : D ≤ m) :
    ∃ P : ℝ[X], ∃ ε : ℝ, 0 ≤ ε ∧ P.eval 0 = 1 ∧ (P.natDegree * k : ℝ) < D ∧
      (∀ j : ℕ, 0 < j → j ≤ m → |P.eval (j : ℝ)| ≤ ε) ∧
      ε ^ 2 ≤ 4 * Real.exp (-(D ^ 2) / (100 * (k : ℝ) ^ 2 * m)) := by
  let den : ℝ := 100 * (k : ℝ) ^ 2 * m
  let t := D ^ 2 / den
  let r := ⌊t⌋₊
  have hden : 0 < den := by dsimp [den]; positivity
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) hden.le
  have hr : (r : ℝ) ≤ t := Nat.floor_le ht
  have hrm : r ≤ m := by
    suffices (r : ℝ) ≤ (m : ℝ) by exact_mod_cast this
    apply hr.trans
    apply (div_le_iff₀ hden).2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      D ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hD.le hDm 2
      _ ≤ 100 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        have hkk : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
        nlinarith only [mul_nonneg (show 0 ≤ 100 * (k : ℝ) ^ 2 - 1 by linarith)
          (sq_nonneg (m : ℝ))]
      _ = _ := by dsimp [den]; ring
  obtain ⟨P, hP0, hdegree, hP⟩ := exists_approximation m r hrm
  refine ⟨P, (1 / 2 : ℝ) ^ r, by positivity, hP0, ?_, hP, ?_⟩
  · have hr' := (le_div_iff₀ hden).mp hr
    let x := 10 * Real.sqrt m * Real.sqrt r * (k : ℝ)
    have hx : x ≤ D := by
      apply (sq_le_sq₀ (by dsimp [x]; positivity) hD.le).1
      dsimp [x]
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ (r : ℝ))]
      dsimp [den] at hr'
      linarith only [hr']
    calc
      _ ≤ 9 * Real.sqrt m * Real.sqrt r * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hdegree (by positivity)
      _ = 9 / 10 * x := by dsimp [x]; ring
      _ ≤ 9 / 10 * D := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ < D := by linarith
  · simpa [r, t, den, neg_div] using exponential_rounding t

private theorem two_set_estimate (n : ℕ) (hn : 0 < n) (d : ℕ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsPreparedInDepth n ρ d)
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (S T : Set (Fin n → Fin 2))
    (D : ℝ) (hD : 0 ≤ D)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, D ≤ (hammingDist x y : ℝ)) :
    productBasisMass ρ B S * productBasisMass ρ B T ≤
      4 * Real.exp (-(D ^ 2) / (100 * Real.rpow 2 (3 * (d : ℝ)) * (n : ℝ))) := by
  classical
  have hrpow : Real.rpow 2 (3 * (d : ℝ)) = (2 : ℝ) ^ (3 * d) := by
    change (2 : ℝ) ^ (3 * (d : ℝ)) = _
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.rpow_natCast 2 (3 * d)
  rw [hrpow]
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · obtain ⟨a, C, hlen, hC, rfl⟩ := hρ
      let U := basisOp (a := a) B * circuitOp C
      let ψ := (U : Operator (Fin (n + a))).mulVec zeroKet
      have hc : (circuitOp C : Operator (Fin (n + a))).mulVec zeroKet =
          (applyLayers C (zeroState (n + a))) ∘ (bitsEquiv (n + a)).symm := by
        rw [zeroKet_eq]
        exact gatesOp_mulVec C.flatten _
      have hb (R : Set (Bits (Fin n))) :
          productBasisMass (reducedState n a (applyLayers C (zeroState (n + a)))) B R =
            normSqSum ((indicatorOp (outBits ⁻¹' R)).mulVec ψ) := by
        rw [born_rule, ← hc]
        congr 2
        change _ = ((basisOp (a := a) B : Operator (Fin (n + a))) *
          (circuitOp C : Operator (Fin (n + a)))).mulVec zeroKet
        exact Matrix.mulVec_mulVec ..
      rw [hb, hb]
      by_cases hD0 : D = 0
      · have hnorm : normSqSum ψ = 1 :=
          (normSqSum_unitary U _).trans (normSqSum_zeroKet _)
        have hS1 := (normSqSum_mask_le (outBits ⁻¹' S) ψ).trans_eq hnorm
        have hT1 := (normSqSum_mask_le (outBits ⁻¹' T) ψ).trans_eq hnorm
        have hprod := mul_le_mul hS1 hT1 (normSqSum_nonneg _) zero_le_one
        simp [hD0]
        linarith
      obtain ⟨K, hsub, hK, hbwd⟩ := backward_local C hC (outWires n a)
      have hnm : n ≤ K.card := by
        simpa only [outWires_card] using Finset.card_le_card hsub
      let k := 2 ^ d
      have hk : 0 < k := Nat.two_pow_pos _
      have hKm : K.card ≤ k * n := by
        rw [outWires_card] at hK
        exact hK.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlen))
      obtain ⟨x, hx⟩ := hS
      obtain ⟨y, hy⟩ := hT
      have hDn : D ≤ n := (hsep x hx y hy).trans (by
        exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq
          (Fintype.card_fin n))
      obtain ⟨P, ε, hε, hP0, hdeg, hP, herr⟩ := approximation_at_distance
        (hn.trans_le hnm) hk (lt_of_le_of_ne hD (Ne.symm hD0)) (hDn.trans (by exact_mod_cast hnm))
      have hlocal : conj U⁻¹ (indicatorOp (outBits ⁻¹' T)) ∈ localSpace K := by
        unfold U
        rw [mul_inv_rev, conj_mul]
        exact hbwd _ (basisOp_inv_local B (outputMask_local T))
      have hband := polynomialOp_banded U
        (weightOp_banded B C hC K (Nat.pow_le_pow_right (by decide) hlen)) P
      have hsep' x (hx : x ∈ S) y (hy : y ∈ T) : P.natDegree * k < hammingDist x y := by
        exact_mod_cast hdeg.trans_le (hsep x hx y hy)
      refine (concentration_from_polynomial U K S T hlocal P hP0 hε hP hband hsep').trans
        (herr.trans ?_)
      have hden : 100 * (k : ℝ) ^ 2 * K.card ≤ 100 * 2 ^ (3 * d) * n := by
        have hm : (K.card : ℝ) ≤ (k : ℝ) * n := by exact_mod_cast hKm
        calc
          _ ≤ 100 * (k : ℝ) ^ 2 * ((k : ℝ) * n) := by gcongr
          _ = _ := by
            simp only [k, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 3 d, pow_mul]
            ring
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hKpos : (0 : ℝ) < K.card := by exact_mod_cast hn.trans_le hnm
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    · rw [Set.not_nonempty_iff_eq_empty.mp hT]
      simp [productBasisMass, (Real.exp_pos _).le]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    simp [productBasisMass, (Real.exp_pos _).le]

-- The frozen universal quantifiers name hypotheses used by the estimate above.
set_option linter.unusedVariables false in
/-- **Shallow-circuit two-set concentration bound.** There are universal constants
`C, c > 0` such that, for every state `ρ` on `n ≥ 1` qubits prepared in depth at most `d`,
every product basis `B`, and any two sets of outcomes at Hamming distance at least `D ≥ 0`,
their measurement probabilities satisfy
`p(S₁) * p(S₂) ≤ 4 * exp (-D² / (C * 2^(c*d) * n))`.
The constants are independent of the state, number of qubits, depth, basis and sets;
`C * 2^(c*d)` makes the denominator `2^{O(d)}` explicit, including depth zero.
The computational basis is `B i = 1`; choosing the Hadamard matrix at each qubit gives
the X basis. Preparation uses the existing `IsPreparedInDepth` model of arbitrary
two-qubit unitary gates, disjoint layers, and discarded ancillas, with no geometric
locality restriction, as in the definition underlying `IsTrivialStateFamily`.
The condition `n ≥ 1` is the nonempty output-register condition in Eldar and Harrow's
Theorem 42; `D` is allowed to be any nonnegative real lower bound on Hamming distance.

Sources: Anurag Anshu and Chinmay Nirkhe, "Circuit lower bounds for low-energy states of
quantum code Hamiltonians", ITCS (2022), arXiv:2011.02044 (Fact 31 and the approximate
ground-state projector argument); Lior Eldar and Aram W. Harrow, "Local Hamiltonians
whose ground states are hard to approximate", FOCS (2017), arXiv:1510.02082;
Anurag Anshu, Nikolas P. Breuckmann and Chinmay Nirkhe, "NLTS Hamiltonians from good
quantum codes", STOC (2023), arXiv:2206.13228. -/
public theorem shallow_circuit_two_set_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (hn : 0 < n) (d : ℕ)
        (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsPreparedInDepth n ρ d)
        (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
        (S₁ S₂ : Set (Fin n → Fin 2)) (D : ℝ) (hD : 0 ≤ D)
        (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, D ≤ (hammingDist x y : ℝ)),
        productBasisMass ρ B S₁ * productBasisMass ρ B S₂ ≤
          4 * Real.exp (-(D ^ 2) / (C * Real.rpow 2 (c * (d : ℝ)) * (n : ℝ)))
    := by
  exact ⟨100, 3, by norm_num, by norm_num, two_set_estimate⟩

end Cslib.ShallowCircuitConcentrationWanted
