/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Combinatorics.Colex

/-!
# Bit-packed polynomials over `ZMod 2`

Bit `j` of a natural number is the coefficient of `X ^ j`. The ray quotient and
Artin–Schreier section certificates use `pm` to multiply in this representation.
-/

namespace PackedBinaryPolynomial
open Finset Polynomial

public abbrev K :=
  ZMod 2

public abbrev Pol :=
  Polynomial K

@[expose] public noncomputable def poly (n : ℕ) : Pol :=
  ∑ j ∈ n.bitIndices.toFinset, X ^ j

public lemma cf (n j : ℕ) : (poly n).coeff j = if n.testBit j then 1 else 0 := by
  unfold poly
  rw [finsetSum_coeff]; simp only [coeff_X_pow]; simp [Finset.sum_ite_eq]

public lemma xorPoly (u v : ℕ) : poly (u ^^^ v) = poly u + poly v := by
  ext j
  rw [coeff_add, cf, cf, cf, Nat.testBit_xor]
  cases u.testBit j <;> cases v.testBit j <;> decide

public lemma shiftPoly (u j : ℕ) : poly (u <<< j) = poly u * X ^ j := by
  ext k
  rw [cf, coeff_mul_X_pow', cf, Nat.testBit_shiftLeft]
  by_cases h : j ≤ k <;> simp [h]

public lemma powPoly (j : ℕ) : poly (2 ^ j) = X ^ j := by
  ext k; rw [cf, coeff_X_pow]
  simp [Nat.testBit_two_pow, eq_comm]

public lemma zeroPoly : poly 0 = 0 := by simp [poly]

public lemma rangePack (x : Pol) (n : ℕ) (h : x.natDegree < n) :
    ∃ j : Fin (2 ^ n), poly j.val = x := by
  let m : ℕ := ∑ i ∈ x.support, 2 ^ i
  have bound : m < 2 ^ n := by
    have inc : x.support ⊆ range n := fun i hi =>
      mem_range.mpr (lt_of_le_of_lt (le_natDegree_of_mem_supp i hi) h)
    have t :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (f := fun i => 2 ^ i)
        (fun _ _ _ => Nat.zero_le _)
    have all (t : ℕ) : (∑ j ∈ range t, 2 ^ j) + 1 = 2 ^ t := by
      induction t with
      | zero => simp
      | succ k ih => rw [sum_range_succ, pow_succ]; omega
    have eq := all n
    unfold m; omega
  refine ⟨⟨m, bound⟩, ?_⟩; change poly m = x; ext j; rw [cf]
  have eq : m.testBit j = true ↔ j ∈ x.support := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    change j ∈ (∑ i ∈ x.support, 2 ^ i).bitIndices.toFinset ↔ _
    rw [Finset.toFinset_bitIndices_sum_two_pow]
  by_cases e : j ∈ x.support
  · rw [ite_eq_left (eq.2 e)]
    exact ((by decide +kernel : ∀ z : K, z ≠ 0 → z = 1) _ (mem_support_iff.mp e)).symm
  · rw [ite_eq_right (fun h => e (eq.1 h))]; exact (notMem_support_iff.mp e).symm

@[expose] public def pm (a b : ℕ) : ℕ :=
  b.bitIndices.foldr (fun j z => (a <<< j) ^^^ z) 0

public lemma timesPoly (a b : ℕ) : poly (pm a b) = poly a * poly b := by
  have eq (l : List ℕ) :
    poly (l.foldr (fun j z => (a <<< j) ^^^ z) 0) =
      poly a * (l.map (fun j => (X : Pol) ^ j)).sum := by
    induction l with
    | nil => simp [zeroPoly]
    | cons j l ih =>
      simp only [List.foldr_cons, xorPoly, shiftPoly, ih, List.map_cons, List.sum_cons,
        mul_add]
  rw [pm, eq]; unfold poly; congr 1
  exact (List.sum_toFinset (fun j => (X : Pol) ^ j) Nat.bitIndices_nodup).symm

public lemma polyInj : Function.Injective poly := by
  intro a b h
  apply Nat.eq_of_testBit_eq; intro j; have e := congrArg (fun f : Pol => f.coeff j) h
  change (poly a).coeff j = (poly b).coeff j at e; rw [cf, cf] at e
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all

public lemma bounded {x : ℕ} {n : ℕ} (hn : 0 < n) : (poly x).natDegree < n ↔ x < 2 ^ n := by
  constructor
  · intro h; obtain ⟨w, e⟩ := rangePack _ n h; exact polyInj e ▸ w.isLt
  · intro h; apply lt_of_le_of_lt (b := n - 1) _ (by omega)
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj; rw [cf]
    have lt : x < 2 ^ j := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    have e : x.testBit j = false := Nat.testBit_lt_two_pow lt; rw [e]; rfl

public lemma p1 : poly 1 = 1 := by simpa using powPoly 0

end PackedBinaryPolynomial
