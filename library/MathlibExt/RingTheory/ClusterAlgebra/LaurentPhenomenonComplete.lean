/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenon
public import MathlibExt.RingTheory.ClusterAlgebra.Mutation
public import MathlibExt.RingTheory.ClusterAlgebra.SomosFourIntegrality

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Laurent phenomenon

Proves the coefficient-free Laurent phenomenon of Fomin and Zelevinsky
(*Cluster algebras I*, J. Amer. Math. Soc. 15 (2002), Theorem 3.1;
Fomin, Williams and Zelevinsky, *Introduction to cluster algebras, Chapters 1–3*,
arXiv:1608.05735v5, Theorem 3.3.1).

The proof embeds an `n × n` skew-symmetrizable matrix `B` into the `(n ⊕ n) × (n ⊕ n)`
principal-coefficient skew-symmetrizable matrix `extMatrix B = [[B, -I], [I, 0]]`, proves the
Laurent phenomenon for all matrices whose mutable columns are linearly independent over `ℤ`
by strong induction on the mutation word length via the 3-step caterpillar lemma and `u`-graded
coprimality in the UFD `MvPolynomial (n ⊕ n) ℤ`, and specializes the frozen variables to `1`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted

open MathlibExt.RingTheory.ClusterAlgebra

namespace laurentPhenomenonProof

/-! ## Section 1: Basic matrix and seed mutation lemmas -/

private lemma diag_zero {m : Type*} {B : Matrix m m ℤ}
    (hB : IsSkewSymmetrizable B) (i : m) : B i i = 0 := by
  obtain ⟨d, hd, hdB⟩ := hB
  have h1 := hdB i i
  have hdi := hd i
  nlinarith

private lemma skew_pos_iff {m : Type*} {B : Matrix m m ℤ}
    (hB : IsSkewSymmetrizable B) (i j : m) : 0 < B i j ↔ B j i < 0 := by
  obtain ⟨d, hd, hdB⟩ := hB
  have h := hdB i j
  have hi := hd i
  have hj := hd j
  constructor <;> intro h1 <;> nlinarith

private lemma skew_zero_iff {m : Type*} {B : Matrix m m ℤ}
    (hB : IsSkewSymmetrizable B) (i j : m) : B i j = 0 ↔ B j i = 0 := by
  obtain ⟨d, hd, hdB⟩ := hB
  have h := hdB i j
  have hi := hd i
  have hj := hd j
  constructor <;> intro h1 <;> nlinarith

private lemma seedMutation_seedMutation {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {B : Matrix m m ℤ} (hB : IsSkewSymmetrizable B) (x : m → K) (k : m)
    (_hxk : x k ≠ 0) (hxk' : (seedMutation k (x, B)).1 k ≠ 0) :
    seedMutation k (seedMutation k (x, B)) = (x, B) := by
  have hkk : B k k = 0 := diag_zero hB k
  ext i j
  · simp only [seedMutation, Function.update_apply]
    by_cases hik : i = k
    · subst i
      simp only [↓reduceIte]
      have hprod_pos : ∀ v : K,
          (∏ j, if 0 < matrixMutation k B j k then
              (if j = k then v else x j) ^ (matrixMutation k B j k).toNat else 1) =
          ∏ j, if B j k < 0 then x j ^ (-B j k).toNat else 1 := by
        intro v
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · subst j; simp [matrixMutation, hkk]
        · simp [matrixMutation, hjk]
      have hprod_neg : ∀ v : K,
          (∏ j, if matrixMutation k B j k < 0 then
              (if j = k then v else x j) ^ (-matrixMutation k B j k).toNat else 1) =
          ∏ j, if 0 < B j k then x j ^ (B j k).toNat else 1 := by
        intro v
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · subst j; simp [matrixMutation, hkk]
        · simp [matrixMutation, hjk]
      rw [hprod_pos _, hprod_neg _, add_comm]
      set N : K := (∏ j, if 0 < B j k then x j ^ (B j k).toNat else 1) +
        ∏ j, if B j k < 0 then x j ^ (-B j k).toNat else 1
      have hN : N ≠ 0 := by
        intro h0
        simp only [seedMutation, Function.update_self] at hxk'
        change N / x k ≠ 0 at hxk'
        exact hxk' (by rw [h0, zero_div])
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hN]
    · simp [hik]
  · exact congrFun (congrFun (matrixMutation_matrixMutation k B) i) j

private lemma matrixMutation_comm {m : Type*} [DecidableEq m] {B : Matrix m m ℤ}
    (hB : IsSkewSymmetrizable B) {k l : m} (hkl : B k l = 0) :
    matrixMutation l (matrixMutation k B) = matrixMutation k (matrixMutation l B) := by
  have hlk : B l k = 0 := (skew_zero_iff hB k l).mp hkl
  have hkk : B k k = 0 := diag_zero hB k
  have hll : B l l = 0 := diag_zero hB l
  by_cases heq : k = l
  · subst heq; rfl
  ext i j
  by_cases hik : i = k
  · subst i
    by_cases hjk : j = k
    · subst j; simp [matrixMutation, hkk, hkl, hlk, heq]
    · by_cases hjl : j = l
      · subst j; simp [matrixMutation, hkl, hlk, heq, Ne.symm heq]
      · simp [matrixMutation, hjk, hjl, hkl, hlk, heq, Ne.symm heq]
  · by_cases hil : i = l
    · subst i
      by_cases hjk : j = k
      · subst j; simp [matrixMutation, hkl, hlk, heq, Ne.symm heq]
      · by_cases hjl : j = l
        · subst j; simp [matrixMutation, hll, hkl, hlk, heq, Ne.symm heq]
        · simp [matrixMutation, hjk, hjl, hkl, hlk, heq, Ne.symm heq]
    · by_cases hjk : j = k
      · subst j; simp [matrixMutation, hik, hil, hkl, hlk, heq, Ne.symm heq]
      · by_cases hjl : j = l
        · subst j; simp [matrixMutation, hik, hil, hkl, hlk, heq, Ne.symm heq]
        · have hB_il : matrixMutation k B i l = B i l := by
            simp [matrixMutation, hik, Ne.symm heq, hkl]
          have hB_lj : matrixMutation k B l j = B l j := by
            simp [matrixMutation, Ne.symm heq, hjk, hlk]
          have hB_ik : matrixMutation l B i k = B i k := by
            simp [matrixMutation, hil, heq, hlk]
          have hB_kj : matrixMutation l B k j = B k j := by
            simp [matrixMutation, heq, hjl, hkl]
          conv_lhs => rw [matrixMutation]
          conv_rhs => rw [matrixMutation]
          simp only [Matrix.of_apply, hik, hil, hjk, hjl, or_self, ↓reduceIte,
            hB_il, hB_lj, hB_ik, hB_kj]
          simp only [matrixMutation, Matrix.of_apply, hik, hil, hjk, hjl, or_self, ↓reduceIte]
          by_cases h1 : 0 < B i k ∧ 0 < B k j <;> by_cases h2 : B i k < 0 ∧ B k j < 0 <;>
            by_cases h3 : 0 < B i l ∧ 0 < B l j <;> by_cases h4 : B i l < 0 ∧ B l j < 0 <;>
            simp only [h1, h2, h3, h4, ↓reduceIte, and_self] <;> ring

private lemma seedMutation_comm {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {B : Matrix m m ℤ} (hB : IsSkewSymmetrizable B) (x : m → K) {k l : m}
    (hne : k ≠ l) (hkl : B k l = 0) :
    seedMutation l (seedMutation k (x, B)) = seedMutation k (seedMutation l (x, B)) := by
  have hlk : B l k = 0 := (skew_zero_iff hB k l).mp hkl
  have hkk : B k k = 0 := diag_zero hB k
  have hll : B l l = 0 := diag_zero hB l
  ext i j
  · simp only [seedMutation, Function.update_apply]
    have hBl : ∀ r, matrixMutation k B r l = B r l := fun r => by
      by_cases hrk : r = k
      · subst r; simp [matrixMutation, hkl]
      · simp [matrixMutation, hrk, Ne.symm hne, hkl]
    have hBk : ∀ r, matrixMutation l B r k = B r k := fun r => by
      by_cases hrl : r = l
      · subst r; simp [matrixMutation, hlk]
      · simp [matrixMutation, hrl, hne, hlk]
    have hpl : ∀ v : K, (∏ r, if 0 < matrixMutation k B r l then
          (if r = k then v else x r) ^ (matrixMutation k B r l).toNat else 1) =
        ∏ r, if 0 < B r l then x r ^ (B r l).toNat else 1 := by
      intro v
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [hBl r]
      by_cases hrk : r = k
      · subst r; simp [hkl]
      · simp [hrk]
    have hnl : ∀ v : K, (∏ r, if matrixMutation k B r l < 0 then
          (if r = k then v else x r) ^ (-matrixMutation k B r l).toNat else 1) =
        ∏ r, if B r l < 0 then x r ^ (-B r l).toNat else 1 := by
      intro v
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [hBl r]
      by_cases hrk : r = k
      · subst r; simp [hkl]
      · simp [hrk]
    have hpk : ∀ v : K, (∏ r, if 0 < matrixMutation l B r k then
          (if r = l then v else x r) ^ (matrixMutation l B r k).toNat else 1) =
        ∏ r, if 0 < B r k then x r ^ (B r k).toNat else 1 := by
      intro v
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [hBk r]
      by_cases hrl : r = l
      · subst r; simp [hlk]
      · simp [hrl]
    have hnk : ∀ v : K, (∏ r, if matrixMutation l B r k < 0 then
          (if r = l then v else x r) ^ (-matrixMutation l B r k).toNat else 1) =
        ∏ r, if B r k < 0 then x r ^ (-B r k).toNat else 1 := by
      intro v
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [hBk r]
      by_cases hrl : r = l
      · subst r; simp [hlk]
      · simp [hrl]
    by_cases hil : i = l
    · subst i
      simp only [↓reduceIte, Ne.symm hne]
      rw [hpl _, hnl _]
    · by_cases hik : i = k
      · subst i
        simp only [↓reduceIte, hil]
        rw [hpk _, hnk _]
      · simp [hil, hik]
  · exact congrFun (congrFun (matrixMutation_comm hB hkl) i) j

private lemma map_seedMutation {m K L : Type*} [Fintype m] [DecidableEq m] [Field K] [Field L]
    (σ : K →+* L) (k : m) (s : (m → K) × Matrix m m ℤ) :
    (σ ∘ (seedMutation k s).1, (seedMutation k s).2) = seedMutation k (σ ∘ s.1, s.2) := by
  ext i j
  · simp only [Function.comp_apply, seedMutation, Function.update_apply]
    by_cases hik : i = k
    · subst i
      simp only [↓reduceIte, map_div₀, map_add, map_prod]
      congr 1; congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs <;> simp
      · refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs <;> simp
    · simp [hik]
  · rfl

private lemma map_mutateSeq {m K L : Type*} [Fintype m] [DecidableEq m] [Field K] [Field L]
    (σ : K →+* L) (w : List m) (s : (m → K) × Matrix m m ℤ) :
    (σ ∘ (mutateSeq w s).1, (mutateSeq w s).2) = mutateSeq w (σ ∘ s.1, s.2) := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    change (σ ∘ (mutateSeq w (seedMutation k s)).1, (mutateSeq w (seedMutation k s)).2) =
      mutateSeq w (seedMutation k (σ ∘ s.1, s.2))
    rw [ih (seedMutation k s), map_seedMutation]

private lemma mutateSeq_append {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (w₁ w₂ : List m) (s : (m → K) × Matrix m m ℤ) :
    mutateSeq (w₁ ++ w₂) s = mutateSeq w₂ (mutateSeq w₁ s) :=
  List.foldl_append

private lemma mutateSeq_snd_isSkewSymmetrizable {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] (w : List m) (s : (m → K) × Matrix m m ℤ) (hB : IsSkewSymmetrizable s.2) :
    IsSkewSymmetrizable (mutateSeq w s).2 := by
  induction w generalizing s with
  | nil => exact hB
  | cons k w ih =>
    simp only [mutateSeq, List.foldl_cons]
    exact ih (seedMutation k s) (hB.matrixMutation k)

/-! ## Section 2: Extended principal-coefficient matrix and mutable-column linear independence -/

private def extMatrix {n : Type*} [DecidableEq n] (B : Matrix n n ℤ) :
    Matrix (n ⊕ n) (n ⊕ n) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl r, Sum.inl c => B r c
    | Sum.inl r, Sum.inr c => if r = c then -1 else 0
    | Sum.inr r, Sum.inl c => if r = c then 1 else 0
    | Sum.inr _, Sum.inr _ => 0

private lemma isSkewSymmetrizable_extMatrix {n : Type*} [DecidableEq n] {B : Matrix n n ℤ}
    (hB : IsSkewSymmetrizable B) : IsSkewSymmetrizable (extMatrix B) := by
  obtain ⟨d, hd, hdB⟩ := hB
  refine ⟨Sum.elim d d, fun i => by cases i <;> exact hd _, fun i j => ?_⟩
  cases i with
  | inl r =>
    cases j with
    | inl c => simpa [extMatrix] using hdB r c
    | inr c =>
      by_cases h : r = c
      · subst h; simp [extMatrix]
      · simp [extMatrix, h, Ne.symm h]
  | inr r =>
    cases j with
    | inl c =>
      by_cases h : r = c
      · subst h; simp [extMatrix]
      · simp [extMatrix, h, Ne.symm h]
    | inr c => simp [extMatrix]

private def MutColLinIndep {n : Type*} [Fintype n] (B : Matrix (n ⊕ n) (n ⊕ n) ℤ) : Prop :=
  ∀ c : n → ℤ, (∀ i : n ⊕ n, ∑ j : n, c j * B i (Sum.inl j) = 0) → ∀ j, c j = 0

private lemma mutColLinIndep_extMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) : MutColLinIndep (extMatrix B) := by
  intro c hc j
  have h := hc (Sum.inr j)
  simpa [extMatrix] using h

private lemma matrixMutation_eq_J_mul_B_mul_E {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) (hkk : B k k = 0) :
    let J : Matrix m m ℤ := Matrix.of fun i j =>
      if i = k ∧ j = k then -1 else if i = j then 1 else if j = k then max 0 (B i k) else 0
    let E : Matrix m m ℤ := Matrix.of fun i j =>
      if i = k ∧ j = k then -1 else if i = j then 1 else if i = k then max 0 (-B k j) else 0
    matrixMutation k B = J * B * E ∧ J * J = 1 ∧ E * E = 1 := by
  intro J E
  have hJJ : J * J = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, J, Matrix.of_apply]
    by_cases hjk : j = k
    · subst j
      by_cases hik : i = k
      · subst i
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp
        · intro r _ hrk; simp [hrk, Ne.symm hrk]
      · rw [Finset.sum_eq_add i k hik (fun r _ ⟨hri, hrk⟩ => by simp [Ne.symm hri, hrk])
          (by simp) (by simp)]
        simp [hik]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · by_cases hij : i = j
        · subst i; simp [hjk]
        · simp [hjk, hij]
      · intro r _ hrj
        simp [hjk, hrj]
  have hEE : E * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, E, Matrix.of_apply]
    by_cases hik : i = k
    · subst i
      by_cases hjk : j = k
      · subst j
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp
        · intro r _ hrk; simp [hrk, Ne.symm hrk]
      · rw [Finset.sum_eq_add k j (Ne.symm hjk) (fun r _ ⟨hrk, hrj⟩ => by simp [hrk, hrj])
          (by simp) (by simp)]
        simp [hjk, Ne.symm hjk]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · by_cases hij : i = j
        · subst j; simp [hik]
        · simp [hik, hij]
      · intro r _ hri
        simp [hik, Ne.symm hri]
  refine ⟨?_, hJJ, hEE⟩
  ext i j
  have hJB : ∀ r, (J * B) i r =
      if i = k then -B k r else B i r + max 0 (B i k) * B k r := by
    intro r
    simp only [Matrix.mul_apply, J, Matrix.of_apply]
    by_cases hik : i = k
    · subst i
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · simp
      · intro s _ hsk; simp [hsk, Ne.symm hsk]
    · rw [Finset.sum_eq_add i k hik (fun s _ ⟨hsi, hsk⟩ => by simp [Ne.symm hsi, hsk])
        (by simp) (by simp)]
      simp [hik]
  simp only [Matrix.mul_apply, hJB, E, Matrix.of_apply]
  by_cases hjk : j = k
  · subst j
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · by_cases hik : i = k
      · subst i; simp [matrixMutation, hkk]
      · simp [matrixMutation, hik, hkk]
    · intro s _ hsk; simp [hsk]
  · rw [Finset.sum_eq_add k j (Ne.symm hjk) (fun s _ ⟨hsk, hsj⟩ => by simp [hsk, hsj])
      (by simp) (by simp)]
    by_cases hik : i = k
    · subst i
      simp [matrixMutation, hjk, hkk, Ne.symm hjk]
    · simp only [matrixMutation, Matrix.of_apply, hik, hjk, or_self, ↓reduceIte,
        Ne.symm hjk, and_self, and_false, mul_one, max_def, hkk]
      rcases lt_trichotomy (B i k) 0 with h1 | h1 | h1 <;>
        rcases lt_trichotomy (B k j) 0 with h2 | h2 | h2
      · have h1' : ¬(0 ≤ B i k) := by omega
        have h2' : B k j ≤ 0 := h2.le
        have h3' : ¬(0 < B i k) := by omega
        simp [h1, h2, h1', h2', h3']; ring
      · simp [h2]
      · have h1' : ¬(0 ≤ B i k) := by omega
        have h2' : ¬(B k j ≤ 0) := by omega
        have h3' : ¬(0 < B i k) := by omega
        have h4' : ¬(B k j < 0) := by omega
        simp [h1', h2', h3', h4']
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · have h1' : 0 ≤ B i k := by omega
        have h2' : B k j ≤ 0 := h2.le
        have h3' : ¬(B i k < 0) := by omega
        have h4' : ¬(0 < B k j) := by omega
        simp [h1', h2', h3', h4']
      · simp [h2]
      · have h1' : 0 ≤ B i k := by omega
        have h2' : ¬(B k j ≤ 0) := by omega
        simp [h1, h2, h1', h2']

private lemma mutColLinIndep_matrixMutation {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hB : IsSkewSymmetrizable B)
    (hlin : MutColLinIndep B) (k : n) :
    MutColLinIndep (matrixMutation (Sum.inl k) B) := by
  have hkk : B (Sum.inl k) (Sum.inl k) = 0 := diag_zero hB (Sum.inl k)
  obtain ⟨hfac, hJJ, hEE⟩ := matrixMutation_eq_J_mul_B_mul_E B (Sum.inl k) hkk
  set J : Matrix (n ⊕ n) (n ⊕ n) ℤ := Matrix.of fun i j =>
    if i = Sum.inl k ∧ j = Sum.inl k then -1
    else if i = j then 1
    else if j = Sum.inl k then max 0 (B i (Sum.inl k)) else 0
  set E : Matrix (n ⊕ n) (n ⊕ n) ℤ := Matrix.of fun i j =>
    if i = Sum.inl k ∧ j = Sum.inl k then -1
    else if i = j then 1
    else if i = Sum.inl k then max 0 (-B (Sum.inl k) j) else 0
  intro c hc
  -- Multiply `hc` on the left by `J` using `J * J = 1`.
  have h1 : ∀ r : n ⊕ n, ∑ j : n, c j * (B * E) r (Sum.inl j) = 0 := by
    intro r
    have hsum : ∑ i : n ⊕ n, J r i * (∑ j : n, c j * (J * B * E) i (Sum.inl j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hfac, hc i, mul_zero]
    have hswap : ∑ i : n ⊕ n, J r i * (∑ j : n, c j * (J * B * E) i (Sum.inl j)) =
        ∑ j : n, c j * ((J * (J * B * E)) r (Sum.inl j)) := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap] at hsum
    have hassoc : J * (J * B * E) = B * E := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    simpa [hassoc] using hsum
  -- Expand `(B * E) r (Sum.inl j)`: `E (Sum.inr s) (Sum.inl j) = 0`.
  have h2 : ∀ r : n ⊕ n,
      ∑ s : n, (∑ j : n, c j * E (Sum.inl s) (Sum.inl j)) * B r (Sum.inl s) = 0 := by
    intro r
    have h := h1 r
    have hexp : ∀ j : n, (B * E) r (Sum.inl j) =
        ∑ s : n, B r (Sum.inl s) * E (Sum.inl s) (Sum.inl j) := by
      intro j
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hzero : ∑ s : n, B r (Sum.inr s) * E (Sum.inr s) (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun s _ => by simp [E]
      rw [hzero, add_zero]
    simp_rw [hexp, Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hEc : ∀ s : n, ∑ j : n, c j * E (Sum.inl s) (Sum.inl j) = 0 := hlin _ h2
  -- Multiply `hEc` by `E` using `E * E = 1` (and `E (Sum.inr _) (Sum.inl _) = 0`).
  intro j
  have hsum : ∑ s : n, (∑ l : n, c l * E (Sum.inl s) (Sum.inl l)) *
      E (Sum.inl j) (Sum.inl s) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hEc s, zero_mul]
  have hEE_mut : ∀ l : n, ∑ s : n, E (Sum.inl s) (Sum.inl l) * E (Sum.inl j) (Sum.inl s) =
      if j = l then 1 else 0 := by
    intro l
    have h := congrFun (congrFun hEE (Sum.inl j)) (Sum.inl l)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h
    have hzero : ∑ s : n, E (Sum.inl j) (Sum.inr s) * E (Sum.inr s) (Sum.inl l) = 0 :=
      Finset.sum_eq_zero fun s _ => by simp [E]
    rw [hzero, add_zero] at h
    simpa [mul_comm, Sum.inl.injEq] using h
  have hswap : ∑ s : n, (∑ l : n, c l * E (Sum.inl s) (Sum.inl l)) *
      E (Sum.inl j) (Sum.inl s) = c j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ l : n, ∑ s : n, c l * E (Sum.inl s) (Sum.inl l) * E (Sum.inl j) (Sum.inl s) =
        c l * (if j = l then 1 else 0) := fun l => by
      rw [← hEE_mut l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [this]
    simp
  rw [hswap] at hsum
  exact hsum

private lemma exists_orth_nonorth {n : Type*} [Fintype n]
    {B : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hlin : MutColLinIndep B) {k l : n} (hne : k ≠ l) :
    ∃ u : n ⊕ n → ℤ,
      (∑ i : n ⊕ n, u i * B i (Sum.inl k) = 0) ∧
      (∑ i : n ⊕ n, u i * B i (Sum.inl l) ≠ 0) := by
  classical
  let sk : ℤ := ∑ r : n ⊕ n, B r (Sum.inl k) ^ 2
  let skl : ℤ := ∑ r : n ⊕ n, B r (Sum.inl k) * B r (Sum.inl l)
  let u : n ⊕ n → ℤ := fun i => sk * B i (Sum.inl l) - skl * B i (Sum.inl k)
  refine ⟨u, ?_, ?_⟩
  · have h : ∑ i : n ⊕ n, u i * B i (Sum.inl k) = sk * skl - skl * sk := by
      simp only [u, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h]; ring
  · have hsk_pos : 0 < sk := by
      have hne0 : ∃ r, B r (Sum.inl k) ≠ 0 := by
        by_contra hall
        push Not at hall
        have := hlin (fun j => if j = k then 1 else 0) (fun i => by simp [hall i]) k
        simp at this
      obtain ⟨r₀, hr₀⟩ := hne0
      have hpos : 0 < B r₀ (Sum.inl k) ^ 2 := sq_pos_of_ne_zero hr₀
      have hle : B r₀ (Sum.inl k) ^ 2 ≤ sk :=
        Finset.single_le_sum (f := fun r => B r (Sum.inl k) ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ r₀)
      linarith
    have hu_ne : ∃ i, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      let c : n → ℤ := fun j => if j = l then sk else if j = k then -skl else 0
      have hc : ∀ i, ∑ j : n, c j * B i (Sum.inl j) = 0 := by
        intro i
        rw [Finset.sum_eq_add l k hne.symm (fun j _ ⟨hjl, hjk⟩ => by simp [c, hjl, hjk])
          (by simp) (by simp)]
        simp only [c, ↓reduceIte, hne, neg_mul, ← sub_eq_add_neg]
        exact hall i
      have hcl := hlin c hc l
      simp [c] at hcl
      linarith
    obtain ⟨i₀, hi₀⟩ := hu_ne
    have husq_pos : 0 < ∑ i : n ⊕ n, u i ^ 2 := by
      have hpos : 0 < u i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      have hle : u i₀ ^ 2 ≤ ∑ i : n ⊕ n, u i ^ 2 :=
        Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      linarith
    have hdot : sk * (∑ i : n ⊕ n, u i * B i (Sum.inl l)) = ∑ i : n ⊕ n, u i ^ 2 := by
      have horth : ∑ i : n ⊕ n, u i * B i (Sum.inl k) = 0 := by
        simp only [u, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        have h1 : ∑ i : n ⊕ n, B i (Sum.inl l) * B i (Sum.inl k) = skl :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h2 : ∑ i : n ⊕ n, B i (Sum.inl k) * B i (Sum.inl k) = sk :=
          Finset.sum_congr rfl fun i _ => (sq _).symm
        rw [h1, h2, mul_comm, sub_self]
      calc sk * (∑ i : n ⊕ n, u i * B i (Sum.inl l))
          = sk * (∑ i : n ⊕ n, u i * B i (Sum.inl l)) -
              skl * (∑ i : n ⊕ n, u i * B i (Sum.inl k)) := by rw [horth, mul_zero, sub_zero]
        _ = ∑ i : n ⊕ n, u i * (sk * B i (Sum.inl l) - skl * B i (Sum.inl k)) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : n ⊕ n, u i ^ 2 := Finset.sum_congr rfl fun i _ => by dsimp [u]; ring
    intro h0
    rw [h0, mul_zero] at hdot
    linarith

/-! ## Section 3: Exchange polynomials, `u`-grading, and coprimality in `MvPolynomial m ℤ` -/

private noncomputable def posMon {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) : MvPolynomial m ℤ :=
  ∏ i : m, if 0 < B i k then MvPolynomial.X i ^ (B i k).toNat else 1

private noncomputable def negMon {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) : MvPolynomial m ℤ :=
  ∏ i : m, if B i k < 0 then MvPolynomial.X i ^ (-B i k).toNat else 1

private noncomputable def exchPoly {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) : MvPolynomial m ℤ :=
  posMon B k + negMon B k

private lemma prod_X_pow_eq_monomial {m : Type*} [Fintype m] (e : m → ℕ) :
    (∏ i : m, (MvPolynomial.X i : MvPolynomial m ℤ) ^ e i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (1 : ℤ) := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  · refine Finset.prod_congr rfl fun i _ => by simp
  · intro i; simp

private lemma posMon_eq_monomial {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) :
    posMon B k = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i => if 0 < B i k then (B i k).toNat else 0) 1 := by
  rw [← prod_X_pow_eq_monomial]
  refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

private lemma negMon_eq_monomial {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) :
    negMon B k = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i => if B i k < 0 then (-B i k).toNat else 0) 1 := by
  rw [← prod_X_pow_eq_monomial]
  refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

private lemma X_prime {m : Type*} (i : m) :
    Prime (MvPolynomial.X i : MvPolynomial m ℤ) := by
  classical
  let ev : MvPolynomial m ℤ →+* MvPolynomial m ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 0 else MvPolynomial.X j)
  have hev_X : ∀ j, ev (MvPolynomial.X j) = if j = i then 0 else MvPolynomial.X j := fun j =>
    MvPolynomial.eval₂Hom_X' _ _ j
  have hdvd_iff : ∀ P : MvPolynomial m ℤ, (MvPolynomial.X i : MvPolynomial m ℤ) ∣ P ↔ ev P = 0 := by
    intro P
    constructor
    · rintro ⟨Q, rfl⟩
      rw [map_mul, hev_X, ite_eq_left rfl, zero_mul]
    · intro h0
      have hcoeff : ∀ d : m →₀ ℕ, d i = 0 → P.coeff d = 0 := by
        intro d hdi
        have h1 : (ev P).coeff d = P.coeff d := by
          conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
          have hterm : ∀ s ∈ P.support, (ev (MvPolynomial.monomial s (P.coeff s))).coeff d =
              if s = d then P.coeff s else 0 := by
            intro s _
            rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, MvPolynomial.eval₂Hom_C]
            simp_rw [map_pow]
            by_cases hsi : s i = 0
            · have hprod : (s.prod fun j k => ev (MvPolynomial.X j) ^ k) =
                  s.prod fun j k => (MvPolynomial.X j : MvPolynomial m ℤ) ^ k := by
                refine Finsupp.prod_congr fun j hj => ?_
                have hji : j ≠ i := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj hsi
                rw [hev_X, ite_eq_right hji]
              rw [hprod, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
              simp only [eq_comm]
            · have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hsi
              have hprod0 : (s.prod fun j k => ev (MvPolynomial.X j) ^ k) = 0 := by
                rw [Finsupp.prod]
                refine Finset.prod_eq_zero hmem ?_
                simp [hev_X, zero_pow hsi]
              rw [hprod0, mul_zero]
              simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              have hne : s ≠ d := fun h => hsi (h ▸ hdi)
              rw [ite_eq_right hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hd : d ∈ P.support
          · rw [ite_eq_left hd]
          · rw [ite_eq_right hd, MvPolynomial.notMem_support_iff.mp hd]
        rw [← h1, h0]
        simp
      refine ⟨∑ d ∈ P.support, MvPolynomial.monomial (d - Finsupp.single i 1) (P.coeff d), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [MvPolynomial.as_sum P]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdi : 1 ≤ d i := Nat.pos_of_ne_zero fun h =>
        MvPolynomial.mem_support_iff.mp hd (hcoeff d h)
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e => MvPolynomial.monomial e (P.coeff d)) ?_
      ext j
      by_cases hji : j = i
      · subst j; simp [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hji]
  refine ⟨MvPolynomial.X_ne_zero i, ?_, ?_⟩
  · intro hu
    have h1 : (MvPolynomial.X i : MvPolynomial m ℤ) ∣ 1 := hu.dvd
    rw [hdvd_iff, map_one] at h1
    exact one_ne_zero h1
  · intro a b hab
    rw [hdvd_iff, map_mul, mul_eq_zero] at hab
    simpa only [hdvd_iff] using hab

private lemma prime_not_dvd_monomial_of_exchPoly {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) {q : MvPolynomial m ℤ} (hq : Prime q)
    (hqF : q ∣ exchPoly B k) (e : m → ℕ) :
    ¬ q ∣ ∏ i : m, (MvPolynomial.X i : MvPolynomial m ℤ) ^ e i := by
  intro hdvd
  have hex : ∃ i ∈ (Finset.univ : Finset m), q ∣ (MvPolynomial.X i : MvPolynomial m ℤ) ^ e i := by
    have hgen : ∀ s : Finset m, q ∣ ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial m ℤ) ^ e i →
        ∃ i ∈ s, q ∣ (MvPolynomial.X i : MvPolynomial m ℤ) ^ e i := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1; rw [Finset.prod_empty] at h1; exact absurd (isUnit_of_dvd_one h1) hq.not_isUnit
      | @insert a t ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hq.dvd_or_dvd h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t, h1⟩
        · obtain ⟨i, hi, hqi⟩ := ih h2
          exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
    exact hgen Finset.univ hdvd
  obtain ⟨i, _, hi⟩ := hex
  have hqX : q ∣ MvPolynomial.X i := hq.dvd_of_dvd_pow hi
  have hXq : MvPolynomial.X i ∣ q := by
    obtain ⟨r, hr⟩ := hqX
    rcases (X_prime i).irreducible.isUnit_or_isUnit hr with hu | hu
    · exact absurd hu hq.not_isUnit
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨↑u⁻¹, by rw [hr, mul_assoc, Units.mul_inv, mul_one]⟩
  have hXF : MvPolynomial.X i ∣ exchPoly B k := hXq.trans hqF
  obtain ⟨Q, hQ⟩ := hXF
  have hev := congrArg (MvPolynomial.eval (fun j : m => if j = i then (0 : ℤ) else 1)) hQ
  simp only [map_mul, MvPolynomial.eval_X, ↓reduceIte, zero_mul, exchPoly, posMon, negMon,
    map_add, map_prod] at hev
  have hpos_ge : 0 ≤ ∏ j : m,
      MvPolynomial.eval (fun r => if r = i then (0 : ℤ) else 1)
        (if 0 < B j k then MvPolynomial.X j ^ (B j k).toNat else 1) :=
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · simp only [map_pow, MvPolynomial.eval_X]
        split_ifs <;> positivity
      · simp
  have hneg_ge : 0 ≤ ∏ j : m,
      MvPolynomial.eval (fun r => if r = i then (0 : ℤ) else 1)
        (if B j k < 0 then MvPolynomial.X j ^ (-B j k).toNat else 1) :=
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · simp only [map_pow, MvPolynomial.eval_X]
        split_ifs <;> positivity
      · simp
  have hone : (∏ j : m,
      MvPolynomial.eval (fun r => if r = i then (0 : ℤ) else 1)
        (if 0 < B j k then MvPolynomial.X j ^ (B j k).toNat else 1)) = 1 ∨
      (∏ j : m,
      MvPolynomial.eval (fun r => if r = i then (0 : ℤ) else 1)
        (if B j k < 0 then MvPolynomial.X j ^ (-B j k).toNat else 1)) = 1 := by
    by_cases hbi : 0 < B i k
    · right
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [not_lt.mpr hbi.le]
      · split_ifs <;> simp [hji]
    · left
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hbi]
      · split_ifs <;> simp [hji]
  rcases hone with h | h <;> linarith

/-! ### `u`-weighted homogeneity and coprimality -/

private def wt {m : Type*} (u : m → ℤ) (d : m →₀ ℕ) : ℤ :=
  d.sum fun i e => (e : ℤ) * u i

private lemma wt_add {m : Type*} (u : m → ℤ) (d₁ d₂ : m →₀ ℕ) :
    wt u (d₁ + d₂) = wt u d₁ + wt u d₂ := by
  dsimp [wt]
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; push_cast; ring

private def IsUHomog {m : Type*} (u : m → ℤ) (P : MvPolynomial m ℤ) (W : ℤ) : Prop :=
  ∀ d ∈ P.support, wt u d = W

private noncomputable def uPart {m : Type*} (u : m → ℤ) (W : ℤ)
    (P : MvPolynomial m ℤ) : MvPolynomial m ℤ :=
  open scoped Classical in
  ∑ d ∈ P.support.filter (fun d => wt u d = W), MvPolynomial.monomial d (P.coeff d)

private lemma coeff_uPart {m : Type*} (u : m → ℤ) (W : ℤ)
    (P : MvPolynomial m ℤ) (d : m →₀ ℕ) :
    (uPart u W P).coeff d = if wt u d = W then P.coeff d else 0 := by
  classical
  rw [uPart, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  by_cases h : wt u d = W
  · rw [ite_eq_left h]
    by_cases hd : d ∈ P.support
    · simp [Finset.mem_filter, hd, h]
    · simp [Finset.mem_filter, hd, MvPolynomial.notMem_support_iff.mp hd]
  · simp [Finset.mem_filter, h]

private lemma uPart_ne_zero_of_mem {m : Type*} (u : m → ℤ)
    {P : MvPolynomial m ℤ} {d : m →₀ ℕ} (hd : d ∈ P.support) :
    uPart u (wt u d) P ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial m ℤ => p.coeff d) h0
  rw [coeff_uPart, ite_eq_left rfl] at hc
  simp only [AddMonoidAlgebra.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hd hc

private lemma isUHomog_of_mul {m : Type*} (u : m → ℤ)
    {P Q : MvPolynomial m ℤ} {W : ℤ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : IsUHomog u (P * Q) W) :
    ∃ Wp Wq, IsUHomog u P Wp ∧ IsUHomog u Q Wq := by
  classical
  have hPs : P.support.Nonempty := by rwa [MvPolynomial.support_nonempty]
  have hQs : Q.support.Nonempty := by rwa [MvPolynomial.support_nonempty]
  obtain ⟨dmax, hdmax_mem, hdmax⟩ := Finset.exists_max_image P.support (wt u) hPs
  obtain ⟨dmin, hdmin_mem, hdmin⟩ := Finset.exists_min_image P.support (wt u) hPs
  obtain ⟨emax, hemax_mem, hemax⟩ := Finset.exists_max_image Q.support (wt u) hQs
  obtain ⟨emin, hemin_mem, hemin⟩ := Finset.exists_min_image Q.support (wt u) hQs
  have htop_ne : uPart u (wt u dmax) P * uPart u (wt u emax) Q ≠ 0 :=
    mul_ne_zero (uPart_ne_zero_of_mem u hdmax_mem) (uPart_ne_zero_of_mem u hemax_mem)
  obtain ⟨smax, hsmax⟩ := MvPolynomial.support_nonempty.mpr htop_ne
  have hsmax_wt : wt u smax = wt u dmax + wt u emax := by
    have hcoeff_ne : (uPart u (wt u dmax) P * uPart u (wt u emax) Q).coeff smax ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hsmax
    rw [MvPolynomial.coeff_mul] at hcoeff_ne
    obtain ⟨⟨d, e⟩, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    dsimp only at hne
    have hde_eq : d + e = smax := Finset.mem_antidiagonal.mp hde
    have hd_wt : wt u d = wt u dmax := by
      by_contra h
      rw [coeff_uPart, ite_eq_right h, zero_mul] at hne
      exact hne rfl
    have he_wt : wt u e = wt u emax := by
      by_contra h
      rw [coeff_uPart, coeff_uPart, ite_eq_right h, mul_zero] at hne
      exact hne rfl
    rw [← hde_eq, wt_add, hd_wt, he_wt]
  have hsmax_mem : smax ∈ (P * Q).support := by
    rw [MvPolynomial.mem_support_iff]
    have hceq : (P * Q).coeff smax =
        (uPart u (wt u dmax) P * uPart u (wt u emax) Q).coeff smax := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨d, e⟩ hde => ?_
      dsimp only
      have hde_eq : d + e = smax := Finset.mem_antidiagonal.mp hde
      by_cases hdP : d ∈ P.support
      · by_cases heQ : e ∈ Q.support
        · have h1 := hdmax d hdP
          have h2 := hemax e heQ
          have hsum : wt u d + wt u e = wt u dmax + wt u emax := by
            rw [← wt_add, hde_eq, hsmax_wt]
          rw [coeff_uPart, coeff_uPart, ite_eq_left (by omega), ite_eq_left (by omega)]
        · have h0 := MvPolynomial.notMem_support_iff.mp heQ
          rw [coeff_uPart, coeff_uPart, h0]; simp
      · have h0 := MvPolynomial.notMem_support_iff.mp hdP
        rw [coeff_uPart, coeff_uPart, h0]; simp
    rw [hceq]
    exact MvPolynomial.mem_support_iff.mp hsmax
  have hmax_eq : wt u dmax + wt u emax = W := by rw [← hsmax_wt]; exact hPQ smax hsmax_mem
  have hbot_ne : uPart u (wt u dmin) P * uPart u (wt u emin) Q ≠ 0 :=
    mul_ne_zero (uPart_ne_zero_of_mem u hdmin_mem) (uPart_ne_zero_of_mem u hemin_mem)
  obtain ⟨smin, hsmin⟩ := MvPolynomial.support_nonempty.mpr hbot_ne
  have hsmin_wt : wt u smin = wt u dmin + wt u emin := by
    have hcoeff_ne : (uPart u (wt u dmin) P * uPart u (wt u emin) Q).coeff smin ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hsmin
    rw [MvPolynomial.coeff_mul] at hcoeff_ne
    obtain ⟨⟨d, e⟩, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    dsimp only at hne
    have hde_eq : d + e = smin := Finset.mem_antidiagonal.mp hde
    have hd_wt : wt u d = wt u dmin := by
      by_contra h; rw [coeff_uPart, ite_eq_right h, zero_mul] at hne; exact hne rfl
    have he_wt : wt u e = wt u emin := by
      by_contra h; rw [coeff_uPart, coeff_uPart, ite_eq_right h, mul_zero] at hne; exact hne rfl
    rw [← hde_eq, wt_add, hd_wt, he_wt]
  have hsmin_mem : smin ∈ (P * Q).support := by
    rw [MvPolynomial.mem_support_iff]
    have hceq : (P * Q).coeff smin =
        (uPart u (wt u dmin) P * uPart u (wt u emin) Q).coeff smin := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨d, e⟩ hde => ?_
      dsimp only
      have hde_eq : d + e = smin := Finset.mem_antidiagonal.mp hde
      by_cases hdP : d ∈ P.support
      · by_cases heQ : e ∈ Q.support
        · have h1 := hdmin d hdP
          have h2 := hemin e heQ
          have hsum : wt u d + wt u e = wt u dmin + wt u emin := by
            rw [← wt_add, hde_eq, hsmin_wt]
          rw [coeff_uPart, coeff_uPart, ite_eq_left (by omega), ite_eq_left (by omega)]
        · have h0 := MvPolynomial.notMem_support_iff.mp heQ
          rw [coeff_uPart, coeff_uPart, h0]; simp
      · have h0 := MvPolynomial.notMem_support_iff.mp hdP
        rw [coeff_uPart, coeff_uPart, h0]; simp
    rw [hceq]
    exact MvPolynomial.mem_support_iff.mp hsmin
  have hmin_eq : wt u dmin + wt u emin = W := by rw [← hsmin_wt]; exact hPQ smin hsmin_mem
  have h1 := hdmax dmin hdmin_mem
  have h2 := hemax emin hemin_mem
  refine ⟨wt u dmax, wt u emax, fun d hd => ?_, fun e he => ?_⟩
  · have := hdmax d hd; have := hdmin d hd; omega
  · have := hemax e he; have := hemin e he; omega

private lemma uHomog_dvd_monomial_add_monomial {m : Type*} (u : m → ℤ)
    {q : MvPolynomial m ℤ} {Wq : ℤ} (hq : IsUHomog u q Wq)
    {d₁ d₂ : m →₀ ℕ} (hwt : wt u d₁ ≠ wt u d₂)
    (hdvd : q ∣ MvPolynomial.monomial d₁ 1 + MvPolynomial.monomial d₂ 1) :
    q ∣ MvPolynomial.monomial d₁ 1 := by
  classical
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨uPart u (wt u d₁ - Wq) r, ?_⟩
  ext d
  rw [MvPolynomial.coeff_mul]
  have hterm : ∀ x ∈ Finset.antidiagonal d,
      q.coeff x.1 * (uPart u (wt u d₁ - Wq) r).coeff x.2 =
      if wt u d = wt u d₁ then q.coeff x.1 * r.coeff x.2 else 0 := by
    intro ⟨a, b⟩ hab
    have hab_eq : a + b = d := Finset.mem_antidiagonal.mp hab
    by_cases ha : a ∈ q.support
    · have hwa : wt u a = Wq := hq a ha
      rw [coeff_uPart]
      by_cases hwd : wt u d = wt u d₁
      · have hwb : wt u b = wt u d₁ - Wq := by
          have := wt_add u a b; rw [hab_eq, hwa, hwd] at this; omega
        rw [ite_eq_left hwb, ite_eq_left hwd]
      · have hwb : wt u b ≠ wt u d₁ - Wq := by
          intro heq
          have := wt_add u a b; rw [hab_eq, hwa, heq] at this; exact hwd (by omega)
        rw [ite_eq_right hwb, ite_eq_right hwd, mul_zero]
    · have ha0 := MvPolynomial.notMem_support_iff.mp ha
      rw [ha0, zero_mul, zero_mul, ite_self]
  rw [Finset.sum_congr rfl hterm]
  by_cases hwd : wt u d = wt u d₁
  · simp only [ite_eq_left hwd, ← MvPolynomial.coeff_mul, ← hr, AddMonoidAlgebra.coeff_add,
      MvPolynomial.coeff_monomial]
    have hne : d₂ ≠ d := fun h => hwt (h ▸ hwd.symm)
    simp [Ne.symm hne]
  · simp only [ite_eq_right hwd, Finset.sum_const_zero, MvPolynomial.coeff_monomial]
    have hne : d₁ ≠ d := fun h => hwd (h ▸ rfl)
    simp [Ne.symm hne]

private lemma exchPoly_prime_not_dvd_other {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k l : m) (u : m → ℤ)
    (huk : ∑ i : m, u i * B i k = 0) (hul : ∑ i : m, u i * B i l ≠ 0)
    {q : MvPolynomial m ℤ} (hq : Prime q) (hqk : q ∣ exchPoly B k) :
    ¬ q ∣ exchPoly B l := by
  set dp_k := Finsupp.equivFunOnFinite.symm fun i : m => if 0 < B i k then (B i k).toNat else 0
  set dn_k := Finsupp.equivFunOnFinite.symm fun i : m => if B i k < 0 then (-B i k).toNat else 0
  set dp_l := Finsupp.equivFunOnFinite.symm fun i : m => if 0 < B i l then (B i l).toNat else 0
  set dn_l := Finsupp.equivFunOnFinite.symm fun i : m => if B i l < 0 then (-B i l).toNat else 0
  have hwt_diff : ∀ j : m,
      wt u (Finsupp.equivFunOnFinite.symm fun i => if 0 < B i j then (B i j).toNat else 0) -
      wt u (Finsupp.equivFunOnFinite.symm fun i => if B i j < 0 then (-B i j).toNat else 0) =
      ∑ i : m, u i * B i j := by
    intro j
    simp only [wt]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rcases lt_trichotomy (B i j) 0 with h | h | h
    · simp only [not_lt.mpr h.le, ↓reduceIte, h, Nat.cast_zero, zero_mul, zero_sub]
      rw [Int.toNat_of_nonneg (by omega)]; ring
    · simp [h]
    · simp only [h, ↓reduceIte, not_lt.mpr h.le, Nat.cast_zero, zero_mul, sub_zero]
      rw [Int.toNat_of_nonneg (by omega)]; ring
  have hwtk : wt u dp_k = wt u dn_k := by
    have := hwt_diff k; dsimp only [dp_k, dn_k]; linarith
  have hwtl : wt u dp_l ≠ wt u dn_l := by
    have := hwt_diff l; dsimp only [dp_l, dn_l]; intro h; exact hul (by linarith)
  have hFk_hom : IsUHomog u (exchPoly B k) (wt u dp_k) := by
    intro d hd
    rw [exchPoly, posMon_eq_monomial, negMon_eq_monomial] at hd
    have hsub := Finset.mem_of_subset MvPolynomial.support_add hd
    rw [Finset.mem_union] at hsub
    rcases hsub with h | h
    · have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h); rw [this]
    · have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h); rw [this, hwtk]
  have hqk' := hqk
  obtain ⟨r, hr⟩ := hqk
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    have hev := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) hr
    have h2 : MvPolynomial.eval (fun _ => (1 : ℤ)) (exchPoly B k) = 2 := by
      simp only [exchPoly, posMon, negMon, map_add, map_prod]
      rw [Finset.prod_eq_one (fun i _ => by split_ifs <;> simp),
        Finset.prod_eq_one (fun i _ => by split_ifs <;> simp)]
      norm_num
    rw [h2, map_zero] at hev
    omega
  obtain ⟨Wq, _, hq_hom, _⟩ := isUHomog_of_mul u hq.ne_zero hr_ne (hr ▸ hFk_hom)
  intro hql
  rw [exchPoly, posMon_eq_monomial, negMon_eq_monomial] at hql
  have hq_mon := uHomog_dvd_monomial_add_monomial u hq_hom hwtl hql
  rw [← posMon_eq_monomial] at hq_mon
  have hpos_prod : posMon B l =
      ∏ i : m, (MvPolynomial.X i : MvPolynomial m ℤ) ^ (if 0 < B i l then (B i l).toNat else 0) :=
    Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  rw [hpos_prod] at hq_mon
  exact prime_not_dvd_monomial_of_exchPoly B k hq hqk' _ hq_mon

/-! ## Section 4: Characterization of `laurentSubalgebra` and birational mutation hom -/

private lemma mem_laurentSubalgebra_iff {m : Type*} [Fintype m] [DecidableEq m]
    (z : FractionRing (MvPolynomial m ℤ)) :
    z ∈ laurentSubalgebra m ↔
      ∃ (P : MvPolynomial m ℤ) (e : m → ℕ),
        z = algebraMap (MvPolynomial m ℤ) _ P / ∏ i : m, initialCluster m i ^ e i := by
  constructor
  · intro hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.X i, fun _ => 0, by simp [initialCluster]⟩
      · refine ⟨1, fun j => if j = i then 1 else 0, ?_⟩
        simp [initialCluster, Finset.prod_ite_eq']
    · intro r
      exact ⟨MvPolynomial.C r, fun _ => 0, by simp⟩
    · rintro _ _ _ _ ⟨P₁, e₁, rfl⟩ ⟨P₂, e₂, rfl⟩
      refine ⟨P₁ * (∏ i, MvPolynomial.X i ^ e₂ i) + P₂ * (∏ i, MvPolynomial.X i ^ e₁ i),
        fun i => e₁ i + e₂ i, ?_⟩
      have hd1 : (∏ i : m, initialCluster m i ^ e₁ i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by
          simp [initialCluster, MvPolynomial.X_ne_zero])
      have hd2 : (∏ i : m, initialCluster m i ^ e₂ i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by
          simp [initialCluster, MvPolynomial.X_ne_zero])
      have hprod : (∏ i : m, initialCluster m i ^ (e₁ i + e₂ i)) =
          (∏ i : m, initialCluster m i ^ e₁ i) * (∏ i : m, initialCluster m i ^ e₂ i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
      rw [hprod, map_add, map_mul, map_mul, map_prod, map_prod]
      simp only [map_pow]
      change _ = (_ * ∏ i : m, initialCluster m i ^ e₂ i +
        _ * ∏ i : m, initialCluster m i ^ e₁ i) / _
      field_simp [hd1, hd2]
    · rintro _ _ _ _ ⟨P₁, e₁, rfl⟩ ⟨P₂, e₂, rfl⟩
      refine ⟨P₁ * P₂, fun i => e₁ i + e₂ i, ?_⟩
      have hprod : (∏ i : m, initialCluster m i ^ (e₁ i + e₂ i)) =
          (∏ i : m, initialCluster m i ^ e₁ i) * (∏ i : m, initialCluster m i ^ e₂ i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
      rw [hprod, map_mul, div_mul_div_comm]
  · rintro ⟨P, e, rfl⟩
    rw [div_eq_mul_inv]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hP : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) P =
          MvPolynomial.eval₂Hom (Int.castRingHom _) (initialCluster m) P := by
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp, initialCluster]
      rw [hP]
      clear hP
      induction P using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.eval₂Hom_C]
        exact Subalgebra.intCast_mem (laurentSubalgebra m) a
      | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, MvPolynomial.eval₂Hom_X']
        exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
    · rw [← Finset.prod_inv_distrib]
      refine Subalgebra.prod_mem _ fun i _ => ?_
      rw [← inv_pow]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) _

private lemma exchPoly_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (k : m) : exchPoly B k ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h0
  have h2 : MvPolynomial.eval (fun _ => (1 : ℤ)) (exchPoly B k) = 2 := by
    simp only [exchPoly, posMon, negMon, map_add, map_prod]
    rw [Finset.prod_eq_one (fun i _ => by split_ifs <;> simp),
      Finset.prod_eq_one (fun i _ => by split_ifs <;> simp)]
    norm_num
  rw [h2, map_zero] at hev
  omega

private lemma initialCluster_ne_zero {m : Type*} [DecidableEq m] (i : m) :
    initialCluster m i ≠ 0 := by
  simp [initialCluster, MvPolynomial.X_ne_zero]

private lemma mutateEval_injective {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (k : m) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom (FractionRing (MvPolynomial m ℤ)))
      (seedMutation k (initialCluster m, B)).1) := by
  set K := FractionRing (MvPolynomial m ℤ)
  set f := MvPolynomial.eval₂Hom (Int.castRingHom K) (seedMutation k (initialCluster m, B)).1
  have hkk : B k k = 0 := diag_zero hB k
  have hF_no_k : ∀ d ∈ (exchPoly B k).support, d k = 0 := by
    intro d hd
    rw [exchPoly, posMon_eq_monomial, negMon_eq_monomial] at hd
    have hsub := Finset.mem_of_subset MvPolynomial.support_add hd
    rw [Finset.mem_union] at hsub
    rcases hsub with h | h
    · have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
      rw [this]; simp [hkk]
    · have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
      rw [this]; simp [hkk]
  -- Rewrite `P` as a univariate polynomial in `X k` via `renameEquiv` and `optionEquivLeft`.
  let e : m ≃ Option {j : m // j ≠ k} :=
    { toFun := fun j => if h : j = k then none else some ⟨j, h⟩
      invFun := fun o => o.elim k Subtype.val
      left_inv := fun j => by by_cases h : j = k <;> simp [h]
      right_inv := fun o => by cases o with | none => simp | some j => simp [j.2] }
  let eqv := (MvPolynomial.renameEquiv ℤ e).trans (MvPolynomial.optionEquivLeft ℤ {j : m // j ≠ k})
  -- For any `P`, `f P = 0` implies `P = 0`.
  rw [injective_iff_map_eq_zero]
  intro P hP
  -- Express `f` on `eqv.symm (Polynomial.C c)` and `eqv.symm Polynomial.X`.
  let ι : MvPolynomial {j : m // j ≠ k} ℤ →+* MvPolynomial m ℤ :=
    (MvPolynomial.rename Subtype.val).toRingHom
  have hf_ι : ∀ c : MvPolynomial {j : m // j ≠ k} ℤ,
      f (ι c) = algebraMap (MvPolynomial m ℤ) K (ι c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp [f, ι]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
        f, MvPolynomial.eval₂Hom_X', seedMutation, Function.update_apply, j.2, ↓reduceIte]
      rfl
  have hFk_eq : (seedMutation k (initialCluster m, B)).1 k =
      algebraMap (MvPolynomial m ℤ) K (exchPoly B k) / initialCluster m k := by
    simp only [seedMutation, Function.update_self, exchPoly, posMon, negMon, map_add, map_prod]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs
      · simp only [map_pow]; rfl
      · simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs
      · simp only [map_pow]; rfl
      · simp
  set Q := eqv P
  have hP_eq : P = eqv.symm Q := (eqv.symm_apply_apply P).symm
  have hι_eqv : ∀ c : MvPolynomial {j : m // j ≠ k} ℤ,
      eqv (ι c) = Polynomial.C c := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp [eqv, ι]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp]
      simp only [eqv, AlgEquiv.trans_apply, ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, e, Equiv.coe_fn_mk, j.2,
        ↓reduceDIte, MvPolynomial.optionEquivLeft_X_some, ← map_mul]
  have hf_Q : ∀ R : Polynomial (MvPolynomial {j : m // j ≠ k} ℤ),
      f (eqv.symm R) = R.eval₂ ((algebraMap (MvPolynomial m ℤ) K).comp ι)
        (algebraMap (MvPolynomial m ℤ) K (exchPoly B k) / initialCluster m k) := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, Polynomial.eval₂_add, hp, hq]
    | monomial r c =>
      rw [Polynomial.eval₂_monomial]
      have hsym : eqv.symm (Polynomial.monomial r c) = ι c * MvPolynomial.X k ^ r := by
        have h1 : eqv (ι c * MvPolynomial.X k ^ r) = Polynomial.monomial r c := by
          rw [map_mul, map_pow, hι_eqv]
          simp only [eqv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
            MvPolynomial.rename_X, e, Equiv.coe_fn_mk, ↓reduceDIte,
            MvPolynomial.optionEquivLeft_X_none, Polynomial.C_mul_X_pow_eq_monomial]
        exact (eqv.symm_apply_eq).mpr h1.symm
      rw [hsym, map_mul, map_pow, hf_ι c]
      simp [f, hFk_eq]
  rw [hP_eq, hf_Q] at hP
  -- Clear denominator `(initialCluster m k) ^ Q.natDegree` and compare coefficients of `X k`.
  have hQ0 : Q = 0 := by
    by_contra hQne
    set d := Q.natDegree
    have hmul0 : (initialCluster m k) ^ d *
        Q.eval₂ ((algebraMap (MvPolynomial m ℤ) K).comp ι)
          (algebraMap (MvPolynomial m ℤ) K (exchPoly B k) / initialCluster m k) = 0 := by
      rw [hP, mul_zero]
    have hsum_eq : (initialCluster m k) ^ d *
        Q.eval₂ ((algebraMap (MvPolynomial m ℤ) K).comp ι)
          (algebraMap (MvPolynomial m ℤ) K (exchPoly B k) / initialCluster m k) =
        algebraMap (MvPolynomial m ℤ) K
          (∑ r ∈ Finset.range (d + 1),
            ι (Q.coeff r) * (exchPoly B k) ^ r * MvPolynomial.X k ^ (d - r)) := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hxk : initialCluster m k ≠ 0 := initialCluster_ne_zero k
      rw [RingHom.comp_apply, map_mul, map_mul, map_pow, map_pow, div_pow]
      have hpow : (initialCluster m k) ^ d =
          (initialCluster m k) ^ r * (initialCluster m k) ^ (d - r) := by
        rw [← pow_add, add_tsub_cancel_of_le hrd]
      rw [hpow]
      have : (initialCluster m k) ^ r ≠ 0 := pow_ne_zero _ hxk
      change _ = _ * _ * (initialCluster m k) ^ (d - r)
      field_simp [this]
    rw [hsum_eq, IsFractionRing.to_map_eq_zero_iff] at hmul0
    -- Apply `eqv` to `hmul0`: each summand `r` sits in degree `d - r` of `Polynomial.X`!
    have heqv_F : ∃ F' : MvPolynomial {j : m // j ≠ k} ℤ, exchPoly B k = ι F' := by
      refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : j = k then 0 else MvPolynomial.X ⟨j, h⟩) (exchPoly B k), ?_⟩
      conv_lhs => rw [MvPolynomial.as_sum (exchPoly B k)]
      conv_rhs => rw [MvPolynomial.as_sum (exchPoly B k), map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsk : s k = 0 := hF_no_k s hs
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd]
      simp only [MvPolynomial.eval₂Hom_C, ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C]
      congr 1
      refine Finsupp.prod_congr fun j hj => ?_
      have hjk : j ≠ k := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj hsk
      simp [hjk]
    obtain ⟨F', hF'⟩ := heqv_F
    have hpoly0 : ∑ r ∈ Finset.range (d + 1),
        Polynomial.monomial (d - r) (Q.coeff r * F' ^ r) = 0 := by
      have h1 := congrArg eqv hmul0
      rw [map_zero, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hF']
      conv_rhs => rw [map_mul, map_mul, map_pow, map_pow, hι_eqv, hι_eqv]
      simp only [eqv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, e, Equiv.coe_fn_mk, ↓reduceDIte,
        MvPolynomial.optionEquivLeft_X_none, ← map_pow, ← map_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    have hc0 := congrArg (fun p : Polynomial (MvPolynomial {j : m // j ≠ k} ℤ) => p.coeff 0) hpoly0
    change (Polynomial.lcoeff _ 0) _ = (Polynomial.lcoeff _ 0) 0 at hc0
    rw [map_zero, map_sum] at hc0
    change ∑ r ∈ Finset.range (d + 1),
        (Polynomial.monomial (d - r) (Q.coeff r * F' ^ r)).coeff 0 = 0 at hc0
    have hsingle : (∑ r ∈ Finset.range (d + 1),
        (Polynomial.monomial (d - r) (Q.coeff r * F' ^ r)).coeff 0) = Q.coeff d * F' ^ d := by
      rw [Finset.sum_eq_single d]
      · rw [Nat.sub_self, Polynomial.monomial_zero_left, Polynomial.coeff_C_zero]
      · intro r hr hrd
        have hlt : r < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hrd
        simp [Polynomial.coeff_monomial, show d - r ≠ 0 by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    rw [hsingle] at hc0
    have hF'ne : F' ≠ 0 := fun h => exchPoly_ne_zero B k (by rw [hF', h, map_zero])
    have hlead : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    exact mul_ne_zero hlead (pow_ne_zero d hF'ne) hc0
  rw [hP_eq, hQ0, map_zero]

private noncomputable def mutateHom {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (k : m) :
    FractionRing (MvPolynomial m ℤ) →+* FractionRing (MvPolynomial m ℤ) :=
  IsFractionRing.lift (mutateEval_injective B hB k)

private lemma mutateHom_initialCluster {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (k i : m) :
    mutateHom B hB k (initialCluster m i) = (seedMutation k (initialCluster m, B)).1 i := by
  simp [mutateHom, initialCluster, IsFractionRing.lift_algebraMap]

private lemma mutateHom_initialCluster_eq {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (k i : m) :
    mutateHom B hB k (initialCluster m i) =
      if i = k then algebraMap (MvPolynomial m ℤ) _ (exchPoly B k) / initialCluster m k
      else initialCluster m i := by
  rw [mutateHom_initialCluster]
  simp only [seedMutation, Function.update_apply]
  split_ifs with hik
  · simp only [exchPoly, posMon, negMon, map_add, map_prod]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [initialCluster, map_pow]
    · refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [initialCluster, map_pow]
  · rfl

private lemma mutateHom_mutateSeq {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (k : m) (w : List m) (i : m) :
    mutateHom B hB k ((mutateSeq w (initialCluster m, matrixMutation k B)).1 i) =
      (mutateSeq (k :: w) (initialCluster m, B)).1 i := by
  have h1 := congrArg Prod.fst (map_mutateSeq (mutateHom B hB k) w
    (initialCluster m, matrixMutation k B))
  have hcomp : mutateHom B hB k ∘ initialCluster m = (seedMutation k (initialCluster m, B)).1 :=
    funext (mutateHom_initialCluster B hB k)
  have h2 := congrFun h1 i
  simp only [Function.comp_apply, hcomp] at h2
  simpa [mutateSeq, List.foldl_cons, seedMutation] using h2

/-! ## Section 5: Nonvanishing of cluster variables (positive evaluation at `1`) -/

private lemma clusterVar_pos_ratio {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (w : List m) :
    ∀ i : m, ∃ P Q : MvPolynomial m ℤ,
      0 < MvPolynomial.eval (fun _ => (1 : ℤ)) P ∧
      0 < MvPolynomial.eval (fun _ => (1 : ℤ)) Q ∧
      (mutateSeq w (initialCluster m, B)).1 i =
        algebraMap (MvPolynomial m ℤ) _ P / algebraMap (MvPolynomial m ℤ) _ Q := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i
    exact ⟨MvPolynomial.X i, 1, by simp, by simp, by simp [mutateSeq, initialCluster]⟩
  | append_singleton w k ih =>
    have hstep : mutateSeq (w ++ [k]) (initialCluster m, B) =
        seedMutation k (mutateSeq w (initialCluster m, B)) := by
      simp [mutateSeq]
    rw [hstep]
    choose P Q hP hQ heq using ih
    intro i
    simp only [seedMutation, Function.update_apply]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      set Bw := (mutateSeq w (initialCluster m, B)).2
      let Pp : MvPolynomial m ℤ := ∏ j : m, if 0 < Bw j i then P j ^ (Bw j i).toNat else 1
      let Qp : MvPolynomial m ℤ := ∏ j : m, if 0 < Bw j i then Q j ^ (Bw j i).toNat else 1
      let Pn : MvPolynomial m ℤ := ∏ j : m, if Bw j i < 0 then P j ^ (-Bw j i).toNat else 1
      let Qn : MvPolynomial m ℤ := ∏ j : m, if Bw j i < 0 then Q j ^ (-Bw j i).toNat else 1
      have hPp : 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) Pp := by
        rw [map_prod]; exact Finset.prod_pos fun j _ => by
          split_ifs
          · rw [map_pow]; exact pow_pos (hP j) _
          · simp
      have hQp : 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) Qp := by
        rw [map_prod]; exact Finset.prod_pos fun j _ => by
          split_ifs
          · rw [map_pow]; exact pow_pos (hQ j) _
          · simp
      have hPn : 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) Pn := by
        rw [map_prod]; exact Finset.prod_pos fun j _ => by
          split_ifs
          · rw [map_pow]; exact pow_pos (hP j) _
          · simp
      have hQn : 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) Qn := by
        rw [map_prod]; exact Finset.prod_pos fun j _ => by
          split_ifs
          · rw [map_pow]; exact pow_pos (hQ j) _
          · simp
      refine ⟨(Pp * Qn + Pn * Qp) * Q i, Qp * Qn * P i, ?_, ?_, ?_⟩
      · simp only [map_mul, map_add]
        exact mul_pos (add_pos (mul_pos hPp hQn) (mul_pos hPn hQp)) (hQ i)
      · simp only [map_mul]
        exact mul_pos (mul_pos hQp hQn) (hP i)
      · have hpos_eq : (∏ j : m, if 0 < Bw j i then
              (mutateSeq w (initialCluster m, B)).1 j ^ (Bw j i).toNat else 1) =
            algebraMap _ _ Pp / algebraMap _ _ Qp := by
          simp only [Pp, Qp, map_prod, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · rw [heq j, div_pow, map_pow, map_pow]
          · simp
        have hneg_eq : (∏ j : m, if Bw j i < 0 then
              (mutateSeq w (initialCluster m, B)).1 j ^ (-Bw j i).toNat else 1) =
            algebraMap _ _ Pn / algebraMap _ _ Qn := by
          simp only [Pn, Qn, map_prod, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · rw [heq j, div_pow, map_pow, map_pow]
          · simp
        have hne : ∀ R : MvPolynomial m ℤ, 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) R →
            algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) R ≠ 0 := by
          intro R hR h0
          rw [IsFractionRing.to_map_eq_zero_iff] at h0
          rw [h0, map_zero] at hR
          omega
        rw [hpos_eq, hneg_eq, heq i]
        simp only [map_mul, map_add]
        field_simp [hne Qp hQp, hne Qn hQn, hne (P i) (hP i), hne (Q i) (hQ i)]
    · simp only [hik, ↓reduceIte]
      exact ⟨P i, Q i, hP i, hQ i, heq i⟩

private lemma clusterVar_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (w : List m) (i : m) :
    (mutateSeq w (initialCluster m, B)).1 i ≠ 0 := by
  obtain ⟨P, Q, hP, hQ, heq⟩ := clusterVar_pos_ratio B w i
  rw [heq]
  have hne : ∀ R : MvPolynomial m ℤ, 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) R →
      algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) R ≠ 0 := by
    intro R hR h0
    rw [IsFractionRing.to_map_eq_zero_iff] at h0
    rw [h0, map_zero] at hR
    omega
  exact div_ne_zero (hne P hP) (hne Q hQ)

/-! ## Section 6: UFD cancellation, 3-step Caterpillar Lemma, and strong induction -/

private lemma ufd_dvd_of_mul_eq_mul_of_prime_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {F G u₁ u₂ : R} (hF : F ≠ 0)
    (hcop : ∀ q, Prime q → q ∣ F → ¬ q ∣ G) (heq : F * u₂ = G * u₁) : F ∣ u₁ := by
  induction F using UniqueFactorizationMonoid.induction_on_prime generalizing u₁ u₂ with
  | h₁ => exact absurd rfl hF
  | h₂ u hu => exact hu.dvd
  | h₃ a p ha hp ih =>
    have hpF : p ∣ p * a := dvd_mul_right p a
    have hpG : ¬ p ∣ G := hcop p hp hpF
    have hpu : p ∣ G * u₁ := ⟨a * u₂, by rw [← heq]; ring⟩
    obtain ⟨u₁', hu₁'⟩ := (hp.dvd_or_dvd hpu).resolve_left hpG
    have heq' : a * u₂ = G * u₁' := by
      apply mul_left_cancel₀ hp.ne_zero
      calc p * (a * u₂) = p * a * u₂ := by ring
        _ = G * u₁ := heq
        _ = p * (G * u₁') := by rw [hu₁']; ring
    have hcop' : ∀ q, Prime q → q ∣ a → ¬ q ∣ G := fun q hq hqa =>
      hcop q hq (dvd_mul_of_dvd_right hqa p)
    obtain ⟨w, hw⟩ := ih ha hcop' heq'
    exact ⟨w, by rw [hu₁', hw]; ring⟩

private lemma mem_laurent_of_two_denoms {m : Type*} [Fintype m] [DecidableEq m]
    {z : FractionRing (MvPolynomial m ℤ)} {F G : MvPolynomial m ℤ}
    (hF : F ≠ 0) (hG : G ≠ 0)
    (hcop : ∀ q, Prime q → q ∣ F → ¬ q ∣ G)
    (h1 : ∃ (P₁ : MvPolynomial m ℤ) (e₁ : m → ℕ),
      z = algebraMap (MvPolynomial m ℤ) _ P₁ /
        (algebraMap (MvPolynomial m ℤ) _ F * ∏ i : m, initialCluster m i ^ e₁ i))
    (h2 : ∃ (P₂ : MvPolynomial m ℤ) (e₂ : m → ℕ),
      z = algebraMap (MvPolynomial m ℤ) _ P₂ /
        (algebraMap (MvPolynomial m ℤ) _ G * ∏ i : m, initialCluster m i ^ e₂ i)) :
    z ∈ laurentSubalgebra m := by
  obtain ⟨P₁, e₁, hz1⟩ := h1
  obtain ⟨P₂, e₂, hz2⟩ := h2
  set M₁ : MvPolynomial m ℤ := ∏ i : m, MvPolynomial.X i ^ e₁ i
  set M₂ : MvPolynomial m ℤ := ∏ i : m, MvPolynomial.X i ^ e₂ i
  have hM1_map : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) M₁ =
      ∏ i : m, initialCluster m i ^ e₁ i := by
    simp [M₁, map_prod, initialCluster]
  have hM2_map : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) M₂ =
      ∏ i : m, initialCluster m i ^ e₂ i := by
    simp [M₂, map_prod, initialCluster]
  have hM1_ne : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) M₁ ≠ 0 := by
    rw [hM1_map]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (initialCluster_ne_zero i)
  have hM2_ne : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) M₂ ≠ 0 := by
    rw [hM2_map]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (initialCluster_ne_zero i)
  have hF_ne : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) F ≠ 0 := by
    rwa [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  have hG_ne : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) G ≠ 0 := by
    rwa [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  have hcross_K : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) (F * (M₁ * P₂)) =
      algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) (G * (M₂ * P₁)) := by
    have heq := hz1.symm.trans hz2
    rw [← hM1_map, ← hM2_map] at heq
    simp only [map_mul]
    rw [div_eq_div_iff (mul_ne_zero hF_ne hM1_ne) (mul_ne_zero hG_ne hM2_ne)] at heq
    linear_combination -heq
  have hcross : F * (M₁ * P₂) = G * (M₂ * P₁) :=
    IsFractionRing.injective (MvPolynomial m ℤ) _ hcross_K
  obtain ⟨Q, hQ⟩ := ufd_dvd_of_mul_eq_mul_of_prime_not_dvd hF hcop hcross
  rw [mem_laurentSubalgebra_iff]
  refine ⟨Q, fun i => e₁ i + e₂ i, ?_⟩
  have hprod : (∏ i : m, initialCluster m i ^ (e₁ i + e₂ i)) =
      algebraMap (MvPolynomial m ℤ) _ M₁ * algebraMap (MvPolynomial m ℤ) _ M₂ := by
    rw [hM1_map, hM2_map, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
  rw [hz1, ← hM1_map, hprod, div_eq_div_iff (mul_ne_zero hF_ne hM1_ne) (mul_ne_zero hM1_ne hM2_ne)]
  have hQ_map := congrArg (algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ))) hQ
  simp only [map_mul] at hQ_map
  linear_combination hQ_map * algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) M₁

private lemma map_laurent_denom {m : Type*} [Fintype m] [DecidableEq m]
    (σ : FractionRing (MvPolynomial m ℤ) →+* FractionRing (MvPolynomial m ℤ))
    {N : m → MvPolynomial m ℤ} {e : m → m → ℕ}
    (hN_ne : ∀ i, N i ≠ 0)
    (hσ : ∀ i, σ (initialCluster m i) =
      algebraMap (MvPolynomial m ℤ) _ (N i) / ∏ j : m, initialCluster m j ^ e i j)
    {z : FractionRing (MvPolynomial m ℤ)} (hz : z ∈ laurentSubalgebra m) :
    ∃ (P : MvPolynomial m ℤ) (f : m → ℕ) (d : m → ℕ),
      σ z = algebraMap (MvPolynomial m ℤ) _ P /
        (algebraMap (MvPolynomial m ℤ) _ (∏ i : m, N i ^ f i) *
          ∏ j : m, initialCluster m j ^ d j) := by
  rw [mem_laurentSubalgebra_iff] at hz
  obtain ⟨P₀, f, rfl⟩ := hz
  -- First show `σ (algebraMap _ _ P₀)` has a pure monomial denominator in `initialCluster m`.
  have hpoly : ∀ P : MvPolynomial m ℤ, ∃ (Q : MvPolynomial m ℤ) (d : m → ℕ),
      σ (algebraMap (MvPolynomial m ℤ) _ P) =
        algebraMap (MvPolynomial m ℤ) _ Q / ∏ j : m, initialCluster m j ^ d j := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      exact ⟨MvPolynomial.C a, fun _ => 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨Qp, dp, hqp⟩ := hp
      obtain ⟨Qq, dq, hqq⟩ := hq
      refine ⟨Qp * (∏ j, MvPolynomial.X j ^ dq j) + Qq * (∏ j, MvPolynomial.X j ^ dp j),
        fun j => dp j + dq j, ?_⟩
      have hd1 : (∏ j : m, initialCluster m j ^ dp j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (initialCluster_ne_zero j)
      have hd2 : (∏ j : m, initialCluster m j ^ dq j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (initialCluster_ne_zero j)
      have hprod : (∏ j : m, initialCluster m j ^ (dp j + dq j)) =
          (∏ j : m, initialCluster m j ^ dp j) * (∏ j : m, initialCluster m j ^ dq j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => pow_add _ _ _
      rw [map_add, map_add, hqp, hqq, hprod, map_add, map_mul, map_mul, map_prod, map_prod]
      simp only [map_pow]
      change _ = (_ * ∏ j : m, initialCluster m j ^ dq j +
        _ * ∏ j : m, initialCluster m j ^ dp j) / _
      field_simp [hd1, hd2]
    | mul_X p i hp =>
      obtain ⟨Qp, dp, hqp⟩ := hp
      refine ⟨Qp * N i, fun j => dp j + e i j, ?_⟩
      have hprod : (∏ j : m, initialCluster m j ^ (dp j + e i j)) =
          (∏ j : m, initialCluster m j ^ dp j) * (∏ j : m, initialCluster m j ^ e i j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => pow_add _ _ _
      rw [map_mul, map_mul, hqp, show algebraMap (MvPolynomial m ℤ) _ (MvPolynomial.X i) =
        initialCluster m i from rfl, hσ i, hprod, map_mul, div_mul_div_comm]
  obtain ⟨Q, d, hQ⟩ := hpoly P₀
  let Mden : MvPolynomial m ℤ := ∏ i : m, (∏ j : m, MvPolynomial.X j ^ e i j) ^ f i
  refine ⟨Q * Mden, f, d, ?_⟩
  rw [map_div₀, hQ, map_prod]
  have hden_eq : (∏ i : m, σ (initialCluster m i ^ f i)) =
      algebraMap (MvPolynomial m ℤ) _ (∏ i : m, N i ^ f i) /
        algebraMap (MvPolynomial m ℤ) _ Mden := by
    simp only [map_pow, hσ, div_pow, Finset.prod_div_distrib, Mden, map_prod]
  rw [hden_eq, map_mul]
  have hMden_ne : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ)) Mden ≠ 0 := by
    simp only [Mden, map_prod, map_pow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ =>
        pow_ne_zero _ (initialCluster_ne_zero j))
  have hNprod_ne : algebraMap (MvPolynomial m ℤ) (FractionRing (MvPolynomial m ℤ))
      (∏ i : m, N i ^ f i) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hN_ne i)
  have hd_ne : (∏ j : m, initialCluster m j ^ d j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (initialCluster_ne_zero j)
  field_simp [hMden_ne, hNprod_ne, hd_ne]

/-! ### Helper for degree-0 in `X kk` and `c = 1` coprimality -/

private lemma uPart_mul_of_homog_zero {m : Type*} (u : m → ℤ) (w : ℤ)
    {q r : MvPolynomial m ℤ} (hq : ∀ d ∈ q.support, wt u d = 0) :
    uPart u w (q * r) = q * uPart u w r := by
  classical
  ext d
  rw [coeff_uPart]
  split_ifs with hwd
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hq0 : q.coeff x.1 = 0
    · simp [hq0]
    · have hw1 : wt u x.1 = 0 := hq x.1 (MvPolynomial.mem_support_iff.mpr hq0)
      have hw2 : wt u x.2 = w := by
        have hsum := wt_add u x.1 x.2
        rw [hx, hw1, zero_add] at hsum
        omega
      rw [coeff_uPart, ite_eq_left hw2]
  · symm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hq0 : q.coeff x.1 = 0
    · simp [hq0]
    · rw [coeff_uPart]
      split_ifs with hw2
      · exfalso
        have hw1 : wt u x.1 = 0 := hq x.1 (MvPolynomial.mem_support_iff.mpr hq0)
        have hsum := wt_add u x.1 x.2
        rw [hx, hw1, hw2, zero_add] at hsum
        exact hwd hsum
      · simp

private lemma no_var_dvd_coeff_pow {m : Type*} (kk : m)
    {q A B : MvPolynomial m ℤ} {bn : ℕ}
    (hq_no_k : ∀ d ∈ q.support, d kk = 0)
    (hA_lt : ∀ d ∈ A.support, d kk < bn)
    (hB_no_k : ∀ d ∈ B.support, d kk = 0)
    (hdvd : q ∣ A + B * MvPolynomial.X kk ^ bn) :
    q ∣ B := by
  classical
  let u : m → ℤ := fun i => if i = kk then 1 else 0
  have hwt_eq : ∀ d : m →₀ ℕ, wt u d = (d kk : ℤ) := by
    intro d
    dsimp [wt, u]
    rw [Finsupp.sum_eq_single kk]
    · simp
    · intro i _ hik; simp [hik]
    · intro _; simp
  have hXpow : (MvPolynomial.X kk : MvPolynomial m ℤ) ^ bn =
      MvPolynomial.monomial (Finsupp.single kk bn) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  obtain ⟨r, hr⟩ := hdvd
  have hu_lhs : uPart u (bn : ℤ) (A + B * MvPolynomial.X kk ^ bn) =
      B * MvPolynomial.X kk ^ bn := by
    ext d
    rw [coeff_uPart, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hA_zero_of_eq : d kk = bn → A.coeff d = 0 := by
      intro hdk
      by_contra hne
      have hlt := hA_lt d (MvPolynomial.mem_support_iff.mpr hne)
      omega
    have hB_zero_of_ne : d kk ≠ bn → (B * MvPolynomial.X kk ^ bn).coeff d = 0 := by
      intro hne
      rw [hXpow, MvPolynomial.coeff_mul_monomial']
      split_ifs with hle
      · by_contra hBne
        have hBk := hB_no_k (d - Finsupp.single kk bn) (MvPolynomial.mem_support_iff.mpr (by
          intro h; apply hBne; simp [h]))
        have hdk : (d - Finsupp.single kk bn) kk = d kk - bn := by simp
        have hge : bn ≤ d kk := by
          have := hle kk
          simpa [Finsupp.single_eq_same] using this
        omega
      · rfl
    split_ifs with hwd
    · have hdk : d kk = bn := by rw [hwt_eq] at hwd; omega
      rw [hA_zero_of_eq hdk, zero_add]
    · have hdk : d kk ≠ bn := by rw [hwt_eq] at hwd; omega
      exact (hB_zero_of_ne hdk).symm
  have hu_rhs : uPart u (bn : ℤ) (q * r) = q * uPart u (bn : ℤ) r :=
    uPart_mul_of_homog_zero u (bn : ℤ) fun d hd => by rw [hwt_eq, hq_no_k d hd]; rfl
  let r_top : MvPolynomial m ℤ :=
    ∑ d ∈ r.support.filter (fun d => d kk = bn),
      MvPolynomial.monomial (d - Finsupp.single kk bn) (r.coeff d)
  have hu_r : uPart u (bn : ℤ) r = r_top * MvPolynomial.X kk ^ bn := by
    rw [hXpow]
    dsimp only [r_top]
    rw [Finset.sum_mul]
    have hterm : ∀ d ∈ r.support.filter (fun d => d kk = bn),
        MvPolynomial.monomial (d - Finsupp.single kk bn) (r.coeff d) *
          MvPolynomial.monomial (Finsupp.single kk bn) (1 : ℤ) =
        MvPolynomial.monomial d (r.coeff d) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun e => MvPolynomial.monomial e (r.coeff d)) ?_
      ext i
      by_cases hi : i = kk
      · subst i; simp [hd.2]
      · simp [hi]
    rw [Finset.sum_congr rfl hterm]
    ext d
    rw [coeff_uPart, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hmem : d ∈ r.support.filter (fun e => e kk = bn)
    · rw [Finset.sum_eq_single d]
      · have hdk : d kk = bn := (Finset.mem_filter.mp hmem).2
        simp [hwt_eq, hdk]
      · intro e _ hed; simp [Ne.symm hed]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · split_ifs with hwd
        · have hdk : d kk = bn := by rw [hwt_eq] at hwd; omega
          by_contra hne
          exact hmem (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, hdk⟩)
        · rfl
      · intro e he
        have hed : e ≠ d := fun h => hmem (h ▸ he)
        simp [Ne.symm hed]
  have heq : B * MvPolynomial.X kk ^ bn = (q * r_top) * MvPolynomial.X kk ^ bn := by
    calc B * MvPolynomial.X kk ^ bn
        = uPart u (bn : ℤ) (A + B * MvPolynomial.X kk ^ bn) := hu_lhs.symm
      _ = uPart u (bn : ℤ) (q * r) := by rw [hr]
      _ = q * uPart u (bn : ℤ) r := hu_rhs
      _ = q * (r_top * MvPolynomial.X kk ^ bn) := by rw [hu_r]
      _ = (q * r_top) * MvPolynomial.X kk ^ bn := by ring
  have hXne : (MvPolynomial.X kk : MvPolynomial m ℤ) ^ bn ≠ 0 :=
    pow_ne_zero bn (MvPolynomial.X_ne_zero kk)
  exact ⟨r_top, mul_right_cancel₀ hXne heq⟩

/-! ### Degree bounds in `X kk` and negation symmetry -/

private lemma matrixMutation_neg {m : Type*} [DecidableEq m] (k : m) (B : Matrix m m ℤ) :
    matrixMutation k (-B) = -matrixMutation k B := by
  ext i j
  simp only [matrixMutation, Matrix.neg_apply, Matrix.of_apply]
  by_cases h : i = k ∨ j = k
  · simp [h]
  · simp only [h, ite_false, neg_pos, neg_lt_zero]
    by_cases h1 : B i k < 0 ∧ B k j < 0 <;> by_cases h2 : 0 < B i k ∧ 0 < B k j
    · exfalso; omega
    · simp only [h1, h2, ↓reduceIte, and_self]; ring
    · simp only [h1, h2, ↓reduceIte, and_self]; ring
    · simp only [h1, h2, ↓reduceIte]

private lemma posMon_neg {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℤ) (k : m) :
    posMon (-B) k = negMon B k := by
  simp only [posMon, negMon, Matrix.neg_apply]
  refine Finset.prod_congr ?_ fun i hi => ?_
  · ext i; simp
  · simp

private lemma negMon_neg {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℤ) (k : m) :
    negMon (-B) k = posMon B k := by
  simp only [posMon, negMon, Matrix.neg_apply]
  refine Finset.prod_congr ?_ fun i hi => ?_
  · ext i; simp
  · simp

private lemma exchPoly_neg {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℤ) (k : m) :
    exchPoly (-B) k = exchPoly B k := by
  rw [exchPoly, posMon_neg, negMon_neg, add_comm, ← exchPoly]

private lemma isSkewSymmetrizable_neg {m : Type*} {B : Matrix m m ℤ}
    (hB : IsSkewSymmetrizable B) : IsSkewSymmetrizable (-B) := by
  obtain ⟨d, hd, hsym⟩ := hB
  exact ⟨d, hd, fun i j => by simp [Matrix.neg_apply, hsym i j]⟩

private lemma mutColLinIndep_neg {n : Type*} [Fintype n]
    {B : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hB : MutColLinIndep B) :
    MutColLinIndep (-B) := by
  intro c hc
  apply hB c
  intro i
  have hi := hc i
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hi
  exact hi

private lemma mutateHom_neg {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (k : m) :
    mutateHom (-B) (isSkewSymmetrizable_neg hB) k = mutateHom B hB k := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial m ℤ)
  intro x
  induction x using MvPolynomial.induction_on with
  | C a => simp [mutateHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    change mutateHom (-B) (isSkewSymmetrizable_neg hB) k (initialCluster m i) =
      mutateHom B hB k (initialCluster m i)
    rw [mutateHom_initialCluster_eq, mutateHom_initialCluster_eq, exchPoly_neg]

private lemma support_add_le {m : Type*} (kk : m)
    {p q : MvPolynomial m ℤ} {N : ℕ}
    (hp : ∀ d ∈ p.support, d kk ≤ N) (hq : ∀ d ∈ q.support, d kk ≤ N) :
    ∀ d ∈ (p + q).support, d kk ≤ N := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
  · exact hp d h1
  · exact hq d h2

private lemma support_mul_le {m : Type*} (kk : m)
    {p q : MvPolynomial m ℤ} {N₁ N₂ : ℕ}
    (hp : ∀ d ∈ p.support, d kk ≤ N₁) (hq : ∀ d ∈ q.support, d kk ≤ N₂) :
    ∀ d ∈ (p * q).support, d kk ≤ N₁ + N₂ := by
  classical
  intro d hd
  have hmem := MvPolynomial.support_mul p q hd
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  rw [← hab, Finsupp.add_apply]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma support_pow_le {m : Type*} (kk : m)
    {p : MvPolynomial m ℤ} {N : ℕ} (hp : ∀ d ∈ p.support, d kk ≤ N) :
    ∀ k : ℕ, ∀ d ∈ (p ^ k).support, d kk ≤ k * N
  | 0, d, hd => by
    classical
    rw [pow_zero] at hd
    have hd0 : d = 0 := by
      have h0 : (1 : MvPolynomial m ℤ).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_one] at h0
      by_contra hne
      exact h0 (ite_eq_right hne)
    simp [hd0]
  | k + 1, d, hd => by
    rw [pow_succ] at hd
    have h := support_mul_le kk (support_pow_le kk hp k) hp d hd
    have hmul : (k + 1) * N = k * N + N := by ring
    omega

private lemma support_sum_le {m ι : Type*} (kk : m) (s : Finset ι)
    (f : ι → MvPolynomial m ℤ) {N : ℕ}
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, d kk ≤ N) :
    ∀ d ∈ (∑ i ∈ s, f i).support, d kk ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | @insert a t ha ih =>
    intro d hd
    rw [Finset.sum_insert ha] at hd
    exact support_add_le kk
      (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) d hd

private lemma support_monomial_eq {m : Type*} (e : m →₀ ℕ) (c : ℤ)
    {d : m →₀ ℕ} (hd : d ∈ (MvPolynomial.monomial e c).support) : d = e := by
  have h := MvPolynomial.support_monomial_subset hd
  exact Finset.mem_singleton.mp h

private lemma exchPoly_no_var {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) (hB : IsSkewSymmetrizable B) (kk : m) :
    ∀ d ∈ (exchPoly B kk).support, d kk = 0 := by
  have hdiag : B kk kk = 0 := diag_zero hB kk
  have hpos : ∀ d ∈ (posMon B kk).support, d kk = 0 := by
    intro d hd
    rw [posMon_eq_monomial] at hd
    have hde := support_monomial_eq _ _ hd
    subst hde
    simp [hdiag]
  have hneg : ∀ d ∈ (negMon B kk).support, d kk = 0 := by
    intro d hd
    rw [negMon_eq_monomial] at hd
    have hde := support_monomial_eq _ _ hd
    subst hde
    simp [hdiag]
  intro d hd
  have hle := support_add_le kk (fun d h => (hpos d h).le) (fun d h => (hneg d h).le) d hd
  omega

/-! ### 3-step Caterpillar Lemma (when `B kk ll ≠ 0`) -/

private lemma geom_sub_pow {R : Type*} [CommRing R] (U V : R) :
    ∀ n : ℕ, (U + V) ^ n =
      V ^ n + U * ∑ j ∈ Finset.range n, (U + V) ^ j * V ^ (n - 1 - j)
  | 0 => by simp
  | n + 1 => by
    have ih := geom_sub_pow U V n
    have hsub : ∀ j ∈ Finset.range n, n - j = (n - 1 - j) + 1 := by
      intro j hj
      rw [Finset.mem_range] at hj
      omega
    have hsum : ∑ j ∈ Finset.range n, (U + V) ^ j * V ^ (n - j) =
        (∑ j ∈ Finset.range n, (U + V) ^ j * V ^ (n - 1 - j)) * V := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hsub j hj, pow_succ]
      ring
    rw [pow_succ, Finset.sum_range_succ, add_tsub_cancel_right, Nat.sub_self, pow_zero, mul_one,
      hsum, ih]
    ring

private lemma three_step_caterpillar_pos {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix (n ⊕ n) (n ⊕ n) ℤ) (hB : IsSkewSymmetrizable B)
    (_hInd : MutColLinIndep B) {k l : n} (hkl : k ≠ l)
    (hpos : 0 < B (Sum.inl k) (Sum.inl l)) :
    let kk : n ⊕ n := Sum.inl k
    let ll : n ⊕ n := Sum.inl l
    let B₁ := matrixMutation kk B
    let hB₁ := hB.matrixMutation kk
    let B₂ := matrixMutation ll B₁
    let hB₂ := hB₁.matrixMutation ll
    let σ₁ := mutateHom B hB kk
    let σ₂ := mutateHom B₁ hB₁ ll
    let σ₃ := mutateHom B₂ hB₂ kk
    ∃ (N_l N_k : MvPolynomial (n ⊕ n) ℤ) (e_l e_k : (n ⊕ n) →₀ ℕ),
      (∀ q : MvPolynomial (n ⊕ n) ℤ, Prime q → q ∣ exchPoly B kk → ¬(q ∣ N_l)) ∧
      (∀ q : MvPolynomial (n ⊕ n) ℤ, Prime q → q ∣ exchPoly B kk → ¬(q ∣ N_k)) ∧
      (∀ i : n ⊕ n,
        (σ₁ (σ₂ (σ₃ (initialCluster (n ⊕ n) i)))) =
          if i = kk then
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ N_k /
              algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e_k 1)
          else if i = ll then
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ N_l /
              algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e_l 1)
          else initialCluster (n ⊕ n) i) := by
  intro kk ll B₁ hB₁ B₂ hB₂ σ₁ σ₂ σ₃
  have hkkll : kk ≠ ll := fun h => hkl (Sum.inl.inj h)
  have hBllkk_neg : B ll kk < 0 := by
    have := (skew_pos_iff hB kk ll).mp hpos
    exact this
  let cn : ℕ := (B kk ll).toNat
  let bn : ℕ := (-B ll kk).toNat
  have hcn_pos : 0 < cn := by dsimp [cn]; change 0 < B kk ll at hpos; omega
  have hbn_pos : 0 < bn := by dsimp [bn]; omega
  have hBkkll_eq : B kk ll = (cn : ℤ) := by dsimp [cn]; change 0 < B kk ll at hpos; omega
  have hBllkk_eq : B ll kk = -(bn : ℤ) := by dsimp [bn]; omega
  have hB₁_kk_ll : B₁ kk ll = -(cn : ℤ) := by
    dsimp [B₁, matrixMutation]; simp [hBkkll_eq]
  have hB₁_ll_kk : B₁ ll kk = (bn : ℤ) := by
    dsimp [B₁, matrixMutation]; simp [hBllkk_eq]
  have hB₂_ll_kk : B₂ ll kk = -(bn : ℤ) := by
    dsimp [B₂, matrixMutation]; simp [hB₁_ll_kk]
  -- Define monomials P₁, Q₁ (from B₁ col ll) and A₁, A₂ (from B₂ col kk)
  let eP₁ : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    if 0 < B₁ i ll then (B₁ i ll).toNat else 0
  let eQ₁ : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    if i ≠ kk ∧ B₁ i ll < 0 then (-B₁ i ll).toNat else 0
  let eA₁ : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    if 0 < B₂ i kk then (B₂ i kk).toNat else 0
  let eA₂ : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    if i ≠ ll ∧ B₂ i kk < 0 then (-B₂ i kk).toNat else 0
  let P₁ : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.monomial eP₁ 1
  let Q₁ : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.monomial eQ₁ 1
  let A₁ : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.monomial eA₁ 1
  let A₂ : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.monomial eA₂ 1
  let F_k : MvPolynomial (n ⊕ n) ℤ := exchPoly B kk
  let N_l : MvPolynomial (n ⊕ n) ℤ := P₁ * MvPolynomial.X kk ^ cn + Q₁ * F_k ^ cn
  -- Check eP₁ kk = 0, eQ₁ kk = 0, eA₁ kk = 0, eA₁ ll = 0, eA₂ kk = 0, eA₂ ll = 0
  have heP₁_kk : eP₁ kk = 0 := by
    simp only [eP₁, Finsupp.coe_equivFunOnFinite_symm, hB₁_kk_ll]
    split_ifs <;> omega
  have heQ₁_kk : eQ₁ kk = 0 := by
    simp [eQ₁]
  have hB₂_kk_kk : B₂ kk kk = 0 := diag_zero hB₂ kk
  have heA₁_kk : eA₁ kk = 0 := by
    simp [eA₁, hB₂_kk_kk]
  have heA₁_ll : eA₁ ll = 0 := by
    simp only [eA₁, Finsupp.coe_equivFunOnFinite_symm, hB₂_ll_kk]
    split_ifs <;> omega
  have heA₂_kk : eA₂ kk = 0 := by
    simp [eA₂, hB₂_kk_kk]
  have heA₂_ll : eA₂ ll = 0 := by
    simp [eA₂]
  -- Pos/neg monomial decompositions of B₁ col ll and B₂ col kk
  have hposB₁ : posMon B₁ ll = P₁ := posMon_eq_monomial B₁ ll
  have hnegB₁ : negMon B₁ ll = Q₁ * MvPolynomial.X kk ^ cn := by
    rw [negMon_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
      Finsupp.smul_single, smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (1 : ℤ)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm, eQ₁]
    by_cases hi : i = kk
    · subst i; simp [hB₁_kk_ll, hcn_pos]
    · simp [hi]
  have hposB₂ : posMon B₂ kk = A₁ := posMon_eq_monomial B₂ kk
  have hnegB₂ : negMon B₂ kk = A₂ * MvPolynomial.X ll ^ bn := by
    rw [negMon_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
      Finsupp.smul_single, smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (1 : ℤ)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm, eA₂]
    by_cases hi : i = ll
    · subst i; simp [hB₂_ll_kk, hbn_pos]
    · simp [hi]
  -- Define common monomial M_common for A₁ * X ll ^ bn + A₂ * P₁ ^ bn = M_common * F_k
  let ePosK : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    if 0 < B i kk then (B i kk).toNat else 0
  let eNegK : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    if B i kk < 0 then (-B i kk).toNat else 0
  have hposK : posMon B kk = MvPolynomial.monomial ePosK 1 := posMon_eq_monomial B kk
  have hnegK : negMon B kk = MvPolynomial.monomial eNegK 1 := negMon_eq_monomial B kk
  let eC : (n ⊕ n) →₀ ℕ := eA₁ + Finsupp.single ll bn - eNegK
  let M_common : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.monomial eC 1
  -- Key exponent identity for every i : n ⊕ n
  have hexp_id : ∀ i : n ⊕ n,
      (eA₁ i + (Finsupp.single ll bn) i : ℤ) - (eA₂ i + bn * eP₁ i : ℤ) =
        (eNegK i : ℤ) - (ePosK i : ℤ) := by
    intro i
    by_cases hik : i = kk
    · subst hik
      have hdkk : B kk kk = 0 := diag_zero hB kk
      simp [heA₁_kk, heA₂_kk, heP₁_kk, hkkll, eNegK, ePosK, hdkk]
    by_cases hil : i = ll
    · subst hil
      have hdll : B₁ ll ll = 0 := diag_zero hB₁ ll
      have heP₁_ll : eP₁ ll = 0 := by simp [eP₁, hdll]
      simp only [heA₁_ll, heA₂_ll, heP₁_ll, Finsupp.single_eq_same, eNegK, ePosK,
        Finsupp.coe_equivFunOnFinite_symm, hBllkk_eq]
      simp [hbn_pos]
    -- General i ∉ {kk, ll}
    have hB₁_i_kk : B₁ i kk = -B i kk := by
      dsimp [B₁, matrixMutation]; simp
    have hB₂_i_kk : B₂ i kk = -B i kk + (bn : ℤ) * (eP₁ i : ℤ) := by
      have h1 : B₂ i kk =
          if 0 < B₁ i ll ∧ 0 < B₁ ll kk then B₁ i kk + B₁ i ll * B₁ ll kk
          else if B₁ i ll < 0 ∧ B₁ ll kk < 0 then B₁ i kk - B₁ i ll * B₁ ll kk
          else B₁ i kk := by
        dsimp [B₂, matrixMutation]
        simp [hil, hkkll]
      rw [h1, hB₁_i_kk, hB₁_ll_kk]
      simp only [eP₁, Finsupp.coe_equivFunOnFinite_symm]
      by_cases hpos_i : 0 < B₁ i ll
      · have hcond : 0 < B₁ i ll ∧ 0 < (bn : ℤ) := ⟨hpos_i, by omega⟩
        rw [ite_eq_left hcond, ite_eq_left hpos_i]
        have : ((B₁ i ll).toNat : ℤ) = B₁ i ll := Int.toNat_of_nonneg hpos_i.le
        rw [this]; ring
      · have hcond1 : ¬ (0 < B₁ i ll ∧ 0 < (bn : ℤ)) := fun h => hpos_i h.1
        have hcond2 : ¬ (B₁ i ll < 0 ∧ (bn : ℤ) < 0) := fun h => by omega
        rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hpos_i]
        simp
    have hA_diff : (eA₁ i : ℤ) - (eA₂ i : ℤ) = B₂ i kk := by
      simp only [eA₁, eA₂, Finsupp.coe_equivFunOnFinite_symm, hil, ne_eq, not_false_eq_true,
        true_and]
      rcases lt_trichotomy (B₂ i kk) 0 with h | h | h
      · have h1 : ¬ (0 < B₂ i kk) := by omega
        simp [h, h1]
        have : ((-B₂ i kk).toNat : ℤ) = -B₂ i kk := Int.toNat_of_nonneg (by omega)
        omega
      · simp [h]
      · have h1 : ¬ (B₂ i kk < 0) := by omega
        simp [h, h1]
        have : ((B₂ i kk).toNat : ℤ) = B₂ i kk := Int.toNat_of_nonneg h.le
        omega
    have hK_diff : (eNegK i : ℤ) - (ePosK i : ℤ) = -B i kk := by
      simp only [eNegK, ePosK, Finsupp.coe_equivFunOnFinite_symm]
      rcases lt_trichotomy (B i kk) 0 with h | h | h
      · have h1 : ¬ (0 < B i kk) := by omega
        simp [h, h1]
        have : ((-B i kk).toNat : ℤ) = -B i kk := Int.toNat_of_nonneg (by omega)
        omega
      · simp [h]
      · have h1 : ¬ (B i kk < 0) := by omega
        simp [h, h1]
        have : ((B i kk).toNat : ℤ) = B i kk := Int.toNat_of_nonneg h.le
        omega
    have hsing : (Finsupp.single ll bn) i = 0 := Finsupp.single_eq_of_ne hil
    rw [hsing]
    push_cast
    linarith
  have heNeg_le : ∀ i : n ⊕ n, eNegK i ≤ eA₁ i + (Finsupp.single ll bn) i := by
    intro i
    have hid := hexp_id i
    by_cases h : B i kk < 0
    · have hpos0 : ePosK i = 0 := by
        simp only [ePosK, Finsupp.coe_equivFunOnFinite_symm]
        rw [ite_eq_right (by omega)]
      rw [hpos0] at hid
      have hnn : (0 : ℤ) ≤ (eA₂ i : ℤ) + (bn : ℤ) * (eP₁ i : ℤ) := by positivity
      have hid' : (eA₁ i : ℤ) + ((Finsupp.single ll bn) i : ℤ) -
          ((eA₂ i : ℤ) + (bn : ℤ) * (eP₁ i : ℤ)) = (eNegK i : ℤ) := by
        simpa using hid
      zify; linarith
    · have hneg0 : eNegK i = 0 := by
        simp only [eNegK, Finsupp.coe_equivFunOnFinite_symm]
        rw [ite_eq_right h]
      omega
  have heC_neg : eC + eNegK = eA₁ + Finsupp.single ll bn := by
    ext i
    simp only [eC, Finsupp.add_apply, Finsupp.tsub_apply]
    have := heNeg_le i
    omega
  have heC_pos : eC + ePosK = eA₂ + bn • eP₁ := by
    ext i
    simp only [eC, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
    have hid := hexp_id i
    have hle := heNeg_le i
    zify [hle]
    linarith
  have hM_mul_Fk : A₁ * MvPolynomial.X ll ^ bn + A₂ * P₁ ^ bn = M_common * F_k := by
    have h1 : A₁ * MvPolynomial.X ll ^ bn = M_common * negMon B kk := by
      rw [hnegK, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, heC_neg]
    have h2 : A₂ * P₁ ^ bn = M_common * posMon B kk := by
      rw [hposK, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, heC_pos]
    rw [h1, h2, ← mul_add, add_comm (negMon B kk), ← exchPoly]
  -- Define S and N_k
  let S : MvPolynomial (n ⊕ n) ℤ :=
    ∑ j ∈ Finset.range bn, N_l ^ j * (P₁ * MvPolynomial.X kk ^ cn) ^ (bn - 1 - j)
  have hNl_pow : N_l ^ bn = (P₁ * MvPolynomial.X kk ^ cn) ^ bn + Q₁ * F_k ^ cn * S := by
    have h := geom_sub_pow (Q₁ * F_k ^ cn) (P₁ * MvPolynomial.X kk ^ cn) bn
    have hcomm : Q₁ * F_k ^ cn + P₁ * MvPolynomial.X kk ^ cn = N_l := add_comm _ _
    rw [hcomm] at h
    exact h
  let N_k : MvPolynomial (n ⊕ n) ℤ :=
    M_common * MvPolynomial.X kk ^ (cn * bn) + A₂ * Q₁ * F_k ^ (cn - 1) * S
  have hFk_mul_Nk :
      A₁ * MvPolynomial.X kk ^ (cn * bn) * MvPolynomial.X ll ^ bn + A₂ * N_l ^ bn =
        F_k * N_k := by
    rw [hNl_pow]
    have hPpow : (P₁ * MvPolynomial.X kk ^ cn) ^ bn =
        P₁ ^ bn * MvPolynomial.X kk ^ (cn * bn) := by
      rw [mul_pow, ← pow_mul]
    rw [hPpow]
    have hFsplit : F_k ^ cn = F_k * F_k ^ (cn - 1) := by
      cases hcn_eq : cn with
      | zero => omega
      | succ c' => simp [pow_succ']
    calc A₁ * MvPolynomial.X kk ^ (cn * bn) * MvPolynomial.X ll ^ bn +
          A₂ * (P₁ ^ bn * MvPolynomial.X kk ^ (cn * bn) + Q₁ * F_k ^ cn * S)
        = (A₁ * MvPolynomial.X ll ^ bn + A₂ * P₁ ^ bn) * MvPolynomial.X kk ^ (cn * bn) +
            A₂ * Q₁ * F_k ^ cn * S := by ring
      _ = (M_common * F_k) * MvPolynomial.X kk ^ (cn * bn) +
            A₂ * Q₁ * (F_k * F_k ^ (cn - 1)) * S := by rw [hM_mul_Fk, hFsplit]
      _ = F_k * (M_common * MvPolynomial.X kk ^ (cn * bn) +
            A₂ * Q₁ * F_k ^ (cn - 1) * S) := by ring
  -- Helper: monomial e 1 = ∏ j, X j ^ e j
  have hmon_prod : ∀ e : (n ⊕ n) →₀ ℕ,
      MvPolynomial.monomial e (1 : ℤ) = ∏ j : n ⊕ n, MvPolynomial.X j ^ e j := fun e => by
    simpa [Finsupp.equivFunOnFinite_symm_coe] using (prod_X_pow_eq_monomial e).symm
  -- Coprimality of N_l with F_k
  have hcop_Nl : ∀ q : MvPolynomial (n ⊕ n) ℤ, Prime q → q ∣ F_k → ¬(q ∣ N_l) := by
    intro q hq hqFk hqNl
    have hqFpow : q ∣ Q₁ * F_k ^ cn :=
      dvd_mul_of_dvd_right (dvd_pow hqFk hcn_pos.ne') Q₁
    have hqP : q ∣ P₁ * MvPolynomial.X kk ^ cn := by
      have := (dvd_add_left hqFpow).mp hqNl
      exact this
    have hmon : P₁ * MvPolynomial.X kk ^ cn =
        MvPolynomial.monomial (eP₁ + Finsupp.single kk cn) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, hmon_prod] at hqP
    exact prime_not_dvd_monomial_of_exchPoly B kk hq hqFk _ hqP
  -- Coprimality of N_k with F_k
  have hcop_Nk : ∀ q : MvPolynomial (n ⊕ n) ℤ, Prime q → q ∣ F_k → ¬(q ∣ N_k) := by
    intro q hq hqFk hqNk
    by_cases hcn1 : cn = 1
    · -- Case cn = 1: use X kk-degree extraction via no_var_dvd_coeff_pow
      have hq_no_k : ∀ d ∈ q.support, d kk = 0 := by
        obtain ⟨r, hr⟩ := hqFk
        have hr_ne : r ≠ 0 := by
          intro hr0; rw [hr0, mul_zero] at hr; exact exchPoly_ne_zero B kk hr
        by_contra h
        push Not at h
        obtain ⟨d₀, hd₀, hd₀_ne⟩ := h
        let u : (n ⊕ n) → ℤ := fun i => if i = kk then 1 else 0
        have hwt_eq : ∀ d : (n ⊕ n) →₀ ℕ, wt u d = (d kk : ℤ) := by
          intro d; dsimp [wt, u]
          rw [Finsupp.sum_eq_single kk]
          · simp
          · intro i _ hik; simp [hik]
          · intro _; simp
        have hFk_hom : IsUHomog u F_k 0 := fun d hd => by
          rw [hwt_eq, exchPoly_no_var B hB kk d hd]; rfl
        obtain ⟨w₁, w₂, hq_hom, hr_hom⟩ := isUHomog_of_mul u hq.ne_zero hr_ne (hr ▸ hFk_hom)
        have hw₁_pos : 0 < w₁ := by
          have := hq_hom d₀ hd₀
          rw [hwt_eq] at this
          omega
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (exchPoly_ne_zero B kk)
        have hs0 : wt u s = 0 := hFk_hom s hs
        change s ∈ F_k.support at hs
        rw [hr] at hs
        have hmem := MvPolynomial.support_mul q r hs
        rw [Finset.mem_add] at hmem
        obtain ⟨a, ha, b, hb, hab⟩ := hmem
        have hwa : wt u a = w₁ := hq_hom a ha
        have hwb : wt u b = w₂ := hr_hom b hb
        have hwb_nonneg : 0 ≤ w₂ := by rw [← hwb, hwt_eq]; omega
        have hsum : w₁ + w₂ = 0 := by
          have := wt_add u a b
          rw [hab, hs0, hwa, hwb] at this
          omega
        omega
      have hFk_no_k : ∀ d ∈ F_k.support, d kk ≤ 0 := fun d hd =>
        (exchPoly_no_var B hB kk d hd).le
      have hP₁_no_k : ∀ d ∈ P₁.support, d kk ≤ 0 := fun d hd => by
        rw [support_monomial_eq _ _ hd]; exact heP₁_kk.le
      have hQ₁_no_k : ∀ d ∈ Q₁.support, d kk ≤ 0 := fun d hd => by
        rw [support_monomial_eq _ _ hd]; exact heQ₁_kk.le
      have hA₂_no_k : ∀ d ∈ A₂.support, d kk ≤ 0 := fun d hd => by
        rw [support_monomial_eq _ _ hd]; exact heA₂_kk.le
      have hXkk_le : ∀ d ∈ (MvPolynomial.X kk : MvPolynomial (n ⊕ n) ℤ).support, d kk ≤ 1 := by
        intro d hd
        rw [MvPolynomial.X] at hd
        rw [support_monomial_eq _ _ hd, Finsupp.single_eq_same]
      have hPX_le : ∀ d ∈ (P₁ * MvPolynomial.X kk ^ cn).support, d kk ≤ 1 := by
        intro d hd
        rw [hcn1, pow_one] at hd
        have := support_mul_le kk hP₁_no_k hXkk_le d hd
        omega
      have hNl_le : ∀ d ∈ N_l.support, d kk ≤ 1 := by
        refine support_add_le kk hPX_le ?_
        have hQFc : ∀ d ∈ (Q₁ * F_k ^ cn).support, d kk ≤ 0 := by
          intro d hd
          have := support_mul_le kk hQ₁_no_k (support_pow_le kk hFk_no_k cn) d hd
          omega
        intro d hd; exact (hQFc d hd).trans (by omega)
      have hS_le : ∀ d ∈ S.support, d kk ≤ bn - 1 := by
        refine support_sum_le kk (Finset.range bn) _ fun j hj d hd => ?_
        rw [Finset.mem_range] at hj
        have := support_mul_le kk (support_pow_le kk hNl_le j)
          (support_pow_le kk hPX_le (bn - 1 - j)) d hd
        omega
      have hA_lt : ∀ d ∈ (A₂ * Q₁ * F_k ^ (cn - 1) * S).support, d kk < bn := by
        intro d hd
        rw [hcn1, Nat.sub_self, pow_zero, mul_one] at hd
        have hAQ : ∀ e ∈ (A₂ * Q₁).support, e kk ≤ 0 := fun e he => by
          have := support_mul_le kk hA₂_no_k hQ₁_no_k e he; omega
        have := support_mul_le kk hAQ hS_le d hd
        omega
      have heC_kk : eC kk = 0 := by
        simp only [eC, Finsupp.tsub_apply, Finsupp.add_apply, heA₁_kk,
          Finsupp.single_eq_of_ne hkkll, add_zero, Nat.zero_sub]
      have hM_no_k : ∀ d ∈ M_common.support, d kk = 0 := fun d hd => by
        rw [support_monomial_eq _ _ hd]; exact heC_kk
      have hNk_rw : N_k = A₂ * Q₁ * F_k ^ (cn - 1) * S + M_common * MvPolynomial.X kk ^ bn := by
        dsimp only [N_k]
        rw [hcn1, one_mul, add_comm]
      rw [hNk_rw] at hqNk
      have hqM : q ∣ M_common := no_var_dvd_coeff_pow kk hq_no_k hA_lt hM_no_k hqNk
      dsimp only [M_common] at hqM
      rw [hmon_prod] at hqM
      exact prime_not_dvd_monomial_of_exchPoly B kk hq hqFk eC hqM
    · -- Case cn ≥ 2: F_k divides F_k ^ (cn - 1)
      have hcm1_pos : 0 < cn - 1 := by omega
      have hq2 : q ∣ A₂ * Q₁ * F_k ^ (cn - 1) * S :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hqFk hcm1_pos.ne') (A₂ * Q₁)) S
      have hqM : q ∣ M_common * MvPolynomial.X kk ^ (cn * bn) :=
        (dvd_add_left hq2).mp hqNk
      have hmon : M_common * MvPolynomial.X kk ^ (cn * bn) =
          MvPolynomial.monomial (eC + Finsupp.single kk (cn * bn)) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon, hmon_prod] at hqM
      exact prime_not_dvd_monomial_of_exchPoly B kk hq hqFk _ hqM
  -- Now verify the algebraic formulas for σ₁ (σ₂ (σ₃ (initialCluster i)))!
  let e_l : (n ⊕ n) →₀ ℕ := Finsupp.single kk cn + Finsupp.single ll 1
  let e_k : (n ⊕ n) →₀ ℕ := Finsupp.single kk (cn * bn - 1) + Finsupp.single ll bn
  -- Helper: algebraMap of a monomial equals product of X^e
  have hmap_mon : ∀ e : (n ⊕ n) →₀ ℕ,
      (algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
        (MvPolynomial.monomial e 1)) = ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e j := by
    intro e
    rw [hmon_prod e, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow]
  -- Helper: σ₁ fixes any monomial without kk
  have hσ₁_fix : ∀ e : (n ⊕ n) →₀ ℕ, e kk = 0 →
      σ₁ (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e 1)) =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e 1) := by
    intro e hek
    rw [hmap_mon, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow]
    by_cases hjk : j = kk
    · subst j; simp [hek]
    · rw [mutateHom_initialCluster_eq B hB kk j, ite_eq_right hjk]
  -- Helper: σ₂ fixes any monomial without ll
  have hσ₂_fix : ∀ e : (n ⊕ n) →₀ ℕ, e ll = 0 →
      σ₂ (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e 1)) =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e 1) := by
    intro e hel
    rw [hmap_mon, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow]
    by_cases hjl : j = ll
    · subst j; simp [hel]
    · rw [mutateHom_initialCluster_eq B₁ hB₁ ll j, ite_eq_right hjl]
  -- Compute σ₁ (algebraMap (exchPoly B₁ ll))
  have hXkk_ne : initialCluster (n ⊕ n) kk ≠ 0 := initialCluster_ne_zero kk
  have hXll_ne : initialCluster (n ⊕ n) ll ≠ 0 := initialCluster_ne_zero ll
  have hFk_ne :
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ)) F_k ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (exchPoly_ne_zero B kk)
  have hσ₁_Xkk : σ₁ (initialCluster (n ⊕ n) kk) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) _ F_k / initialCluster (n ⊕ n) kk := by
    rw [mutateHom_initialCluster_eq B hB kk kk, ite_eq_left rfl]
  have hσ₁_F1l : σ₁ (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B₁ ll)) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) _ N_l / initialCluster (n ⊕ n) kk ^ cn := by
    have hdef : exchPoly B₁ ll = P₁ + Q₁ * MvPolynomial.X kk ^ cn := by
      rw [exchPoly, hposB₁, hnegB₁]
    rw [hdef, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hσ₁_fix eP₁ heP₁_kk,
      hσ₁_fix eQ₁ heQ₁_kk]
    change _ + _ * (σ₁ (initialCluster (n ⊕ n) kk)) ^ cn = _
    rw [hσ₁_Xkk]
    have hNl_map : algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ)) N_l =
        algebraMap _ _ P₁ * initialCluster (n ⊕ n) kk ^ cn +
          algebraMap _ _ Q₁ * algebraMap _ _ F_k ^ cn := by
      simp [N_l, initialCluster, map_pow]
    have hXkk_pow : initialCluster (n ⊕ n) kk ^ cn ≠ 0 := pow_ne_zero _ hXkk_ne
    rw [hNl_map, div_pow]
    field_simp [hXkk_ne, hXkk_pow]
    ring
  -- Compute σ₁ (σ₂ (initialCluster ll))
  have hσ₁σ₂_Xll : σ₁ (σ₂ (initialCluster (n ⊕ n) ll)) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) _ N_l /
        algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e_l 1) := by
    rw [mutateHom_initialCluster_eq B₁ hB₁ ll ll, ite_eq_left rfl, map_div₀, hσ₁_F1l,
      mutateHom_initialCluster_eq B hB kk ll, ite_eq_right hkkll.symm]
    have hel_map : algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
        (MvPolynomial.monomial e_l 1) =
        initialCluster (n ⊕ n) kk ^ cn * initialCluster (n ⊕ n) ll := by
      rw [hmap_mon]
      calc ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e_l j
          = ∏ j ∈ ({kk, ll} : Finset (n ⊕ n)), initialCluster (n ⊕ n) j ^ e_l j := by
              refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [e_l, hj.1, hj.2]
        _ = initialCluster (n ⊕ n) kk ^ e_l kk * initialCluster (n ⊕ n) ll ^ e_l ll := by
              rw [Finset.prod_pair hkkll]
        _ = initialCluster (n ⊕ n) kk ^ cn * initialCluster (n ⊕ n) ll := by
              simp [e_l, hkkll, hkkll.symm]
    rw [hel_map]
    field_simp [hXkk_ne, hXll_ne]
  -- Compute σ₁ (σ₂ (algebraMap (exchPoly B₂ kk)))
  have hσ₁σ₂_F2k : σ₁ (σ₂ (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B₂ kk))) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (F_k * N_k) /
        (initialCluster (n ⊕ n) kk ^ (cn * bn) * initialCluster (n ⊕ n) ll ^ bn) := by
    have hdef : exchPoly B₂ kk = A₁ + A₂ * MvPolynomial.X ll ^ bn := by
      rw [exchPoly, hposB₂, hnegB₂]
    rw [hdef, map_add, map_mul, map_pow, map_add, map_mul, map_pow,
      hσ₂_fix eA₁ heA₁_ll, hσ₂_fix eA₂ heA₂_ll, map_add, map_mul, map_pow,
      hσ₁_fix eA₁ heA₁_kk, hσ₁_fix eA₂ heA₂_kk]
    change _ + _ * (σ₁ (σ₂ (initialCluster (n ⊕ n) ll))) ^ bn = _
    rw [hσ₁σ₂_Xll]
    have hel_map : algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
        (MvPolynomial.monomial e_l 1) =
        initialCluster (n ⊕ n) kk ^ cn * initialCluster (n ⊕ n) ll := by
      rw [hmap_mon]
      calc ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e_l j
          = ∏ j ∈ ({kk, ll} : Finset (n ⊕ n)), initialCluster (n ⊕ n) j ^ e_l j := by
              refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [e_l, hj.1, hj.2]
        _ = initialCluster (n ⊕ n) kk ^ e_l kk * initialCluster (n ⊕ n) ll ^ e_l ll := by
              rw [Finset.prod_pair hkkll]
        _ = initialCluster (n ⊕ n) kk ^ cn * initialCluster (n ⊕ n) ll := by
              simp [e_l, hkkll, hkkll.symm]
    rw [hel_map, ← hFk_mul_Nk]
    simp only [map_add, map_mul, map_pow]
    change _ = (algebraMap _ _ A₁ * initialCluster (n ⊕ n) kk ^ (cn * bn) *
        initialCluster (n ⊕ n) ll ^ bn +
        algebraMap _ _ A₂ * algebraMap _ _ N_l ^ bn) / _
    have hpow_mul : (initialCluster (n ⊕ n) kk ^ cn * initialCluster (n ⊕ n) ll) ^ bn =
        initialCluster (n ⊕ n) kk ^ (cn * bn) * initialCluster (n ⊕ n) ll ^ bn := by
      rw [mul_pow, ← pow_mul]
    rw [div_pow, hpow_mul]
    field_simp [hXkk_ne, hXll_ne]
    ring
  -- Now finish for all i : n ⊕ n
  refine ⟨N_l, N_k, e_l, e_k, hcop_Nl, hcop_Nk, fun i => ?_⟩
  by_cases hik : i = kk
  · subst i
    rw [ite_eq_left rfl]
    rw [mutateHom_initialCluster_eq B₂ hB₂ kk kk, ite_eq_left rfl, map_div₀, map_div₀, hσ₁σ₂_F2k,
      mutateHom_initialCluster_eq B₁ hB₁ ll kk, ite_eq_right hkkll, hσ₁_Xkk]
    have hek_map : algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
        (MvPolynomial.monomial e_k 1) =
        initialCluster (n ⊕ n) kk ^ (cn * bn - 1) * initialCluster (n ⊕ n) ll ^ bn := by
      rw [hmap_mon]
      calc ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e_k j
          = ∏ j ∈ ({kk, ll} : Finset (n ⊕ n)), initialCluster (n ⊕ n) j ^ e_k j := by
              refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [e_k, hj.1, hj.2]
        _ = initialCluster (n ⊕ n) kk ^ e_k kk * initialCluster (n ⊕ n) ll ^ e_k ll := by
              rw [Finset.prod_pair hkkll]
        _ = initialCluster (n ⊕ n) kk ^ (cn * bn - 1) * initialCluster (n ⊕ n) ll ^ bn := by
              simp [e_k, hkkll, hkkll.symm]
    rw [hek_map, map_mul]
    have hcb_pos : 1 ≤ cn * bn := Nat.mul_pos hcn_pos hbn_pos
    have hpow_split : initialCluster (n ⊕ n) kk ^ (cn * bn) =
        initialCluster (n ⊕ n) kk ^ (cn * bn - 1) * initialCluster (n ⊕ n) kk := by
      rw [← pow_succ, Nat.sub_add_cancel hcb_pos]
    rw [hpow_split]
    field_simp [hXkk_ne, hXll_ne, hFk_ne]
  · by_cases hil : i = ll
    · subst i
      rw [ite_eq_right hkkll.symm, ite_eq_left rfl]
      rw [mutateHom_initialCluster_eq B₂ hB₂ kk ll, ite_eq_right hkkll.symm, hσ₁σ₂_Xll]
    · rw [ite_eq_right hik, ite_eq_right hil]
      rw [mutateHom_initialCluster_eq B₂ hB₂ kk i, ite_eq_right hik,
        mutateHom_initialCluster_eq B₁ hB₁ ll i, ite_eq_right hil,
        mutateHom_initialCluster_eq B hB kk i, ite_eq_right hik]

private lemma three_step_caterpillar {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix (n ⊕ n) (n ⊕ n) ℤ) (hB : IsSkewSymmetrizable B)
    (_hInd : MutColLinIndep B) {k l : n} (hkl : k ≠ l)
    (hne : B (Sum.inl k) (Sum.inl l) ≠ 0) :
    let kk : n ⊕ n := Sum.inl k
    let ll : n ⊕ n := Sum.inl l
    let B₁ := matrixMutation kk B
    let hB₁ := hB.matrixMutation kk
    let B₂ := matrixMutation ll B₁
    let hB₂ := hB₁.matrixMutation ll
    let σ₁ := mutateHom B hB kk
    let σ₂ := mutateHom B₁ hB₁ ll
    let σ₃ := mutateHom B₂ hB₂ kk
    ∃ (N_l N_k : MvPolynomial (n ⊕ n) ℤ) (e_l e_k : (n ⊕ n) →₀ ℕ),
      (∀ q : MvPolynomial (n ⊕ n) ℤ, Prime q → q ∣ exchPoly B kk → ¬(q ∣ N_l)) ∧
      (∀ q : MvPolynomial (n ⊕ n) ℤ, Prime q → q ∣ exchPoly B kk → ¬(q ∣ N_k)) ∧
      (∀ i : n ⊕ n,
        (σ₁ (σ₂ (σ₃ (initialCluster (n ⊕ n) i)))) =
          if i = kk then
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ N_k /
              algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e_k 1)
          else if i = ll then
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ N_l /
              algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (MvPolynomial.monomial e_l 1)
          else initialCluster (n ⊕ n) i) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < (-B) (Sum.inl k) (Sum.inl l) := by simp [Matrix.neg_apply]; omega
    obtain ⟨N_l, N_k, e_l, e_k, h1, h2, h3⟩ :=
      three_step_caterpillar_pos (-B) (isSkewSymmetrizable_neg hB) (mutColLinIndep_neg _hInd)
        hkl hpos'
    refine ⟨N_l, N_k, e_l, e_k, ?_, ?_, ?_⟩
    · intro q hq hqdvd
      rw [← exchPoly_neg B] at hqdvd
      exact h1 q hq hqdvd
    · intro q hq hqdvd
      rw [← exchPoly_neg B] at hqdvd
      exact h2 q hq hqdvd
    · intro i
      have h3i := h3 i
      have hB1 : matrixMutation (Sum.inl k) (-B) = -matrixMutation (Sum.inl k) B :=
        matrixMutation_neg _ B
      have hB2 : matrixMutation (Sum.inl l) (matrixMutation (Sum.inl k) (-B)) =
          -matrixMutation (Sum.inl l) (matrixMutation (Sum.inl k) B) := by
        rw [hB1, matrixMutation_neg]
      have hσ1 : mutateHom (-B) (isSkewSymmetrizable_neg hB) (Sum.inl k) =
          mutateHom B hB (Sum.inl k) := mutateHom_neg B hB (Sum.inl k)
      have hσ2 : mutateHom (matrixMutation (Sum.inl k) (-B))
          ((isSkewSymmetrizable_neg hB).matrixMutation (Sum.inl k)) (Sum.inl l) =
          mutateHom (matrixMutation (Sum.inl k) B) (hB.matrixMutation (Sum.inl k)) (Sum.inl l) := by
        have := mutateHom_neg (matrixMutation (Sum.inl k) B) (hB.matrixMutation (Sum.inl k))
          (Sum.inl l)
        convert this using 2
      have hσ3 : mutateHom (matrixMutation (Sum.inl l) (matrixMutation (Sum.inl k) (-B)))
          (((isSkewSymmetrizable_neg hB).matrixMutation (Sum.inl k)).matrixMutation (Sum.inl l))
          (Sum.inl k) =
          mutateHom (matrixMutation (Sum.inl l) (matrixMutation (Sum.inl k) B))
            ((hB.matrixMutation (Sum.inl k)).matrixMutation (Sum.inl l)) (Sum.inl k) := by
        have := mutateHom_neg (matrixMutation (Sum.inl l) (matrixMutation (Sum.inl k) B))
          ((hB.matrixMutation (Sum.inl k)).matrixMutation (Sum.inl l)) (Sum.inl k)
        convert this using 2
      rw [hσ1, hσ2, hσ3] at h3i
      exact h3i
  · exact three_step_caterpillar_pos B hB _hInd hkl hpos

/-! ### Strong induction on word length for `MutColLinIndep` matrices -/

private lemma laurent_phenomenon_of_mutColLinIndep {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (len : ℕ) (w : List n), w.length ≤ len →
      ∀ (B : Matrix (n ⊕ n) (n ⊕ n) ℤ), IsSkewSymmetrizable B → MutColLinIndep B →
        ∀ i : n ⊕ n,
          (mutateSeq (w.map Sum.inl) (initialCluster (n ⊕ n), B)).1 i ∈
            laurentSubalgebra (n ⊕ n) := by
  intro len
  induction len with
  | zero =>
    intro w hw B _ _ i
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst hw0
    simp only [List.map_nil, mutateSeq]
    exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  | succ len ih =>
    intro w hw B hB hInd i
    match w with
    | [] =>
      simp only [List.map_nil, mutateSeq]
      exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    | [k] =>
      let kk : n ⊕ n := Sum.inl k
      simp only [List.map_cons, List.map_nil, mutateSeq, List.foldl_cons, List.foldl_nil]
      change (seedMutation kk (initialCluster (n ⊕ n), B)).1 i ∈ laurentSubalgebra (n ⊕ n)
      by_cases hik : i = kk
      · subst i
        have hmem : (seedMutation kk (initialCluster (n ⊕ n), B)).1 kk =
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B kk) /
              initialCluster (n ⊕ n) kk := by
          rw [← mutateHom_initialCluster B hB kk kk, mutateHom_initialCluster_eq B hB kk kk,
            ite_eq_left rfl]
        rw [hmem, mem_laurentSubalgebra_iff]
        refine ⟨exchPoly B kk, fun j => if j = kk then 1 else 0, ?_⟩
        have hprod : (∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ (if j = kk then 1 else 0)) =
            initialCluster (n ⊕ n) kk := by
          rw [Finset.prod_eq_single kk]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro h; exact absurd (Finset.mem_univ kk) h
        rw [hprod]
      · have h2 : (seedMutation kk (initialCluster (n ⊕ n), B)).1 i = initialCluster (n ⊕ n) i := by
          simp [seedMutation, hik]
        rw [h2]
        exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    | k :: l :: w'' =>
      let kk : n ⊕ n := Sum.inl k
      let ll : n ⊕ n := Sum.inl l
      by_cases hkl : k = l
      · -- Cancel `k :: k :: w''` to `w''`
        subst l
        have hw'' : w''.length ≤ len := by simp at hw; omega
        have h1 : (mutateSeq ((k :: k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B)) =
            mutateSeq (w''.map Sum.inl) (initialCluster (n ⊕ n), B) := by
          simp only [List.map_cons, mutateSeq, List.foldl_cons]
          have hne : initialCluster (n ⊕ n) kk ≠ 0 := initialCluster_ne_zero kk
          have hne' : (seedMutation kk (initialCluster (n ⊕ n), B)).1 kk ≠ 0 := by
            have := clusterVar_ne_zero B [kk] kk
            simpa [mutateSeq] using this
          rw [seedMutation_seedMutation hB (initialCluster (n ⊕ n)) kk hne hne']
        rw [h1]
        exact ih w'' hw'' B hB hInd i
      · -- `k ≠ l`: combine two denominators and cancel via UFD
        have hkkll : kk ≠ ll := fun h => hkl (Sum.inl.inj h)
        let z := (mutateSeq ((k :: l :: w'').map Sum.inl) (initialCluster (n ⊕ n), B)).1 i
        let B₁ := matrixMutation kk B
        have hB₁ : IsSkewSymmetrizable B₁ := hB.matrixMutation kk
        have hInd₁ : MutColLinIndep B₁ := mutColLinIndep_matrixMutation hB hInd k
        -- Denominator 1: via σ₁ = mutateHom B hB kk applied to mutateSeq (l :: w'')
        have hlen1 : (l :: w'').length ≤ len := by
          simp only [List.length_cons] at hw ⊢; omega
        have hmem1 : (mutateSeq ((l :: w'').map Sum.inl) (initialCluster (n ⊕ n), B₁)).1 i ∈
            laurentSubalgebra (n ⊕ n) := ih (l :: w'') hlen1 B₁ hB₁ hInd₁ i
        have hz1 : z = mutateHom B hB kk
            ((mutateSeq ((l :: w'').map Sum.inl) (initialCluster (n ⊕ n), B₁)).1 i) :=
          (mutateHom_mutateSeq B hB kk ((l :: w'').map Sum.inl) i).symm
        obtain ⟨P₁, f₁, e₁, hP₁_eq⟩ := map_laurent_denom (mutateHom B hB kk)
          (N := fun j => if j = kk then exchPoly B kk else MvPolynomial.X j)
          (e := fun j r => if j = kk ∧ r = kk then 1 else 0)
          (fun j => by
            by_cases hjk : j = kk
            · subst j; rw [ite_eq_left rfl]; exact exchPoly_ne_zero B kk
            · rw [ite_eq_right hjk]; exact MvPolynomial.X_ne_zero j)
          (fun j => by
            by_cases hjk : j = kk
            · subst j
              rw [ite_eq_left rfl, mutateHom_initialCluster_eq B hB kk kk, ite_eq_left rfl]
              have hprod : (∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^
                  (if kk = kk ∧ r = kk then 1 else 0)) = initialCluster (n ⊕ n) kk := by
                rw [Finset.prod_eq_single kk]
                · simp
                · intro r _ hrk; simp [hrk]
                · intro h; exact absurd (Finset.mem_univ kk) h
              rw [hprod]
            · rw [ite_eq_right hjk, mutateHom_initialCluster_eq B hB kk j, ite_eq_right hjk]
              simp [hjk, initialCluster])
          hmem1
        rw [← hz1] at hP₁_eq
        -- Simplify the denominator product in hP₁_eq to (exchPoly B kk)^(f₁ kk) * monomial
        have hden1 : ∃ (P1' : MvPolynomial (n ⊕ n) ℤ) (e1' : (n ⊕ n) → ℕ),
            z = algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P1' /
              (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B kk ^ f₁ kk) *
                ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e1' j) := by
          refine ⟨P₁, fun j => e₁ j + (if j = kk then 0 else f₁ j), ?_⟩
          rw [hP₁_eq]
          congr 1
          have hsplit : algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
              (∏ j : n ⊕ n, (if j = kk then exchPoly B kk else MvPolynomial.X j) ^ f₁ j) =
              algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B kk ^ f₁ kk) *
                ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ (if j = kk then 0 else f₁ j) := by
            rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kk),
              ite_eq_left rfl]
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kk), ite_eq_left rfl,
              pow_zero, one_mul]
            refine Finset.prod_congr rfl fun j hj => ?_
            have hjk : j ≠ kk := (Finset.mem_erase.mp hj).1
            rw [ite_eq_right hjk, ite_eq_right hjk, map_pow]
          rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ => by rw [pow_add]; ring
        obtain ⟨P1', e1', hz_den1⟩ := hden1
        -- Now build Denominator 2 coprime to exchPoly B kk!
        by_cases hBkl : B kk ll = 0
        · -- Case 1: B kk ll = 0 (mutations k and l commute!)
          let B₁' := matrixMutation ll B
          have hB₁' : IsSkewSymmetrizable B₁' := hB.matrixMutation ll
          have hInd₁' : MutColLinIndep B₁' := mutColLinIndep_matrixMutation hB hInd l
          have hlen2 : (k :: w'').length ≤ len := by simp at hw; omega
          have hmem2 : (mutateSeq ((k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B₁')).1 i ∈
              laurentSubalgebra (n ⊕ n) := ih (k :: w'') hlen2 B₁' hB₁' hInd₁' i
          have hz2 : z = mutateHom B hB ll
              ((mutateSeq ((k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B₁')).1 i) := by
            have hcomm : mutateSeq ((k :: l :: w'').map Sum.inl) (initialCluster (n ⊕ n), B) =
                mutateSeq ((l :: k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B) := by
              simp only [List.map_cons, mutateSeq, List.foldl_cons]
              rw [seedMutation_comm hB (initialCluster (n ⊕ n)) hkkll hBkl]
            dsimp only [z]
            rw [hcomm]
            exact (mutateHom_mutateSeq B hB ll ((k :: w'').map Sum.inl) i).symm
          obtain ⟨P₂, f₂, e₂, hP₂_eq⟩ := map_laurent_denom (mutateHom B hB ll)
            (N := fun j => if j = ll then exchPoly B ll else MvPolynomial.X j)
            (e := fun j r => if j = ll ∧ r = ll then 1 else 0)
            (fun j => by
              by_cases hjl : j = ll
              · subst j; rw [ite_eq_left rfl]; exact exchPoly_ne_zero B ll
              · rw [ite_eq_right hjl]; exact MvPolynomial.X_ne_zero j)
            (fun j => by
              by_cases hjl : j = ll
              · subst j
                rw [ite_eq_left rfl, mutateHom_initialCluster_eq B hB ll ll, ite_eq_left rfl]
                have hprod : (∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^
                    (if ll = ll ∧ r = ll then 1 else 0)) = initialCluster (n ⊕ n) ll := by
                  rw [Finset.prod_eq_single ll]
                  · simp
                  · intro r _ hrl; simp [hrl]
                  · intro h; exact absurd (Finset.mem_univ ll) h
                rw [hprod]
              · rw [ite_eq_right hjl, mutateHom_initialCluster_eq B hB ll j, ite_eq_right hjl]
                simp [hjl, initialCluster])
            hmem2
          rw [← hz2] at hP₂_eq
          have hden2 : ∃ (P2' : MvPolynomial (n ⊕ n) ℤ) (e2' : (n ⊕ n) → ℕ),
              z = algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P2' /
                (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B ll ^ f₂ ll) *
                  ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e2' j) := by
            refine ⟨P₂, fun j => e₂ j + (if j = ll then 0 else f₂ j), ?_⟩
            rw [hP₂_eq]
            congr 1
            have hsplit :
                algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
                (∏ j : n ⊕ n, (if j = ll then exchPoly B ll else MvPolynomial.X j) ^ f₂ j) =
                algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (exchPoly B ll ^ f₂ ll) *
                  ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ (if j = ll then 0 else f₂ j) := by
              rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ll),
                ite_eq_left rfl]
              congr 1
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ll), ite_eq_left rfl,
                pow_zero, one_mul]
              refine Finset.prod_congr rfl fun j hj => ?_
              have hjl : j ≠ ll := (Finset.mem_erase.mp hj).1
              rw [ite_eq_right hjl, ite_eq_right hjl, map_pow]
            rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ => by rw [pow_add]; ring
          obtain ⟨P2', e2', hz_den2⟩ := hden2
          refine mem_laurent_of_two_denoms
            (pow_ne_zero _ (exchPoly_ne_zero B kk)) (pow_ne_zero _ (exchPoly_ne_zero B ll))
            ?_ ⟨P1', e1', hz_den1⟩ ⟨P2', e2', hz_den2⟩
          intro q hq hqd1 hqd2
          have hqFk : q ∣ exchPoly B kk := hq.dvd_of_dvd_pow hqd1
          have hqFl : q ∣ exchPoly B ll := hq.dvd_of_dvd_pow hqd2
          obtain ⟨u, huk, hul⟩ := exists_orth_nonorth hInd hkl
          exact exchPoly_prime_not_dvd_other B kk ll u huk hul hq hqFk hqFl
        · -- Case 2: B kk ll ≠ 0 (3-step caterpillar!)
          let B₂ := matrixMutation ll B₁
          have hB₂ : IsSkewSymmetrizable B₂ := hB₁.matrixMutation ll
          have hInd₂ : MutColLinIndep B₂ := mutColLinIndep_matrixMutation hB₁ hInd₁ l
          let B₃ := matrixMutation kk B₂
          have hB₃ : IsSkewSymmetrizable B₃ := hB₂.matrixMutation kk
          have hInd₃ : MutColLinIndep B₃ := mutColLinIndep_matrixMutation hB₂ hInd₂ k
          have hlen3 : (k :: w'').length ≤ len := by simp at hw; omega
          have hmem3 : (mutateSeq ((k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B₃)).1 i ∈
              laurentSubalgebra (n ⊕ n) := ih (k :: w'') hlen3 B₃ hB₃ hInd₃ i
          -- Note: mutateSeq (k :: l :: w'') (x, B) = mutateSeq (k :: l :: k :: k :: w'') (x, B)!
          have hz3 : z = mutateHom B hB kk (mutateHom B₁ hB₁ ll (mutateHom B₂ hB₂ kk
              ((mutateSeq ((k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B₃)).1 i))) := by
            have hinv : mutateSeq ((k :: l :: w'').map Sum.inl) (initialCluster (n ⊕ n), B) =
                mutateSeq ((k :: l :: k :: k :: w'').map Sum.inl) (initialCluster (n ⊕ n), B) := by
              simp only [List.map_cons, mutateSeq, List.foldl_cons]
              set s₂ := seedMutation ll (seedMutation kk (initialCluster (n ⊕ n), B))
              have hne : s₂.1 kk ≠ 0 := by
                have := clusterVar_ne_zero B [kk, ll] kk
                simpa [mutateSeq, s₂] using this
              have hne' : (seedMutation kk s₂).1 kk ≠ 0 := by
                have := clusterVar_ne_zero B [kk, ll, kk] kk
                simpa [mutateSeq, s₂] using this
              have hs2 : seedMutation kk (seedMutation kk s₂) = s₂ := by
                have := seedMutation_seedMutation hB₂ s₂.1 kk hne hne'
                exact this
              rw [hs2]
            dsimp only [z]
            rw [hinv]
            change (mutateSeq (kk :: ((l :: k :: k :: w'').map Sum.inl))
                (initialCluster (n ⊕ n), B)).1 i = _
            rw [← mutateHom_mutateSeq B hB kk ((l :: k :: k :: w'').map Sum.inl) i]
            change mutateHom B hB kk ((mutateSeq (ll :: ((k :: k :: w'').map Sum.inl))
                (initialCluster (n ⊕ n), B₁)).1 i) = _
            rw [← mutateHom_mutateSeq B₁ hB₁ ll ((k :: k :: w'').map Sum.inl) i]
            change mutateHom B hB kk (mutateHom B₁ hB₁ ll
                ((mutateSeq (kk :: ((k :: w'').map Sum.inl))
                  (initialCluster (n ⊕ n), B₂)).1 i)) = _
            rw [← mutateHom_mutateSeq B₂ hB₂ kk ((k :: w'').map Sum.inl) i]
          obtain ⟨N_l, N_k, e_l, e_k, hcop_Nl, hcop_Nk, hσ₃_eq⟩ :=
            three_step_caterpillar B hB hInd hkl hBkl
          let σ := (mutateHom B hB kk).comp ((mutateHom B₁ hB₁ ll).comp (mutateHom B₂ hB₂ kk))
          have hσ_app : ∀ x,
              σ x = mutateHom B hB kk (mutateHom B₁ hB₁ ll (mutateHom B₂ hB₂ kk x)) :=
            fun _ => rfl
          have hmap_mon : ∀ e : (n ⊕ n) →₀ ℕ,
              (algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
                (MvPolynomial.monomial e 1)) = ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e j := by
            intro e
            have h1 : MvPolynomial.monomial e (1 : ℤ) = ∏ j : n ⊕ n, MvPolynomial.X j ^ e j := by
              simpa [Finsupp.equivFunOnFinite_symm_coe] using (prod_X_pow_eq_monomial e).symm
            rw [h1, map_prod]
            refine Finset.prod_congr rfl fun j _ => by rw [map_pow]
          have hNl_ne : N_l ≠ 0 := by
            intro h0
            have hne := clusterVar_ne_zero B [kk, ll, kk] ll
            have h1 : (mutateSeq [kk, ll, kk] (initialCluster (n ⊕ n), B)).1 ll =
                σ (initialCluster (n ⊕ n) ll) := by
              have hstep1 := (mutateHom_mutateSeq B hB kk [ll, kk] ll).symm
              have hstep2 := (mutateHom_mutateSeq B₁ hB₁ ll [kk] ll).symm
              have hstep3 := (mutateHom_mutateSeq B₂ hB₂ kk [] ll).symm
              simpa [mutateSeq, hσ_app] using hstep1.trans (congrArg _ (hstep2.trans
                (congrArg _ hstep3)))
            rw [h1, hσ_app, hσ₃_eq ll, ite_eq_right hkkll.symm, ite_eq_left rfl, h0, map_zero,
              zero_div] at hne
            exact hne rfl
          have hNk_ne : N_k ≠ 0 := by
            intro h0
            have hne := clusterVar_ne_zero B [kk, ll, kk] kk
            have h1 : (mutateSeq [kk, ll, kk] (initialCluster (n ⊕ n), B)).1 kk =
                σ (initialCluster (n ⊕ n) kk) := by
              have hstep1 := (mutateHom_mutateSeq B hB kk [ll, kk] kk).symm
              have hstep2 := (mutateHom_mutateSeq B₁ hB₁ ll [kk] kk).symm
              have hstep3 := (mutateHom_mutateSeq B₂ hB₂ kk [] kk).symm
              simpa [mutateSeq, hσ_app] using hstep1.trans (congrArg _ (hstep2.trans
                (congrArg _ hstep3)))
            rw [h1, hσ_app, hσ₃_eq kk, ite_eq_left rfl, h0, map_zero, zero_div] at hne
            exact hne rfl
          obtain ⟨P₃, f₃, e₃, hP₃_eq⟩ := map_laurent_denom σ
            (N := fun j => if j = kk then N_k else if j = ll then N_l else MvPolynomial.X j)
            (e := fun j r => if j = kk then e_k r else if j = ll then e_l r else 0)
            (fun j => by
              by_cases hjk : j = kk
              · subst j; rw [ite_eq_left rfl]; exact hNk_ne
              · by_cases hjl : j = ll
                · subst j; rw [ite_eq_right hkkll.symm, ite_eq_left rfl]; exact hNl_ne
                · rw [ite_eq_right hjk, ite_eq_right hjl]; exact MvPolynomial.X_ne_zero j)
            (fun j => by
              rw [hσ_app, hσ₃_eq j]
              by_cases hjk : j = kk
              · subst j; simp only [kk, ↓reduceIte, hmap_mon]
              · by_cases hjl : j = ll
                · subst j; simp only [kk, ll, Sum.inl.injEq, ↓reduceIte, Ne.symm hkl, hmap_mon]
                · simp [kk, ll, show j ≠ Sum.inl k from hjk,
                    show j ≠ Sum.inl l from hjl, initialCluster])
            hmem3
          rw [hσ_app, ← hz3] at hP₃_eq
          let D₂ : MvPolynomial (n ⊕ n) ℤ := N_k ^ f₃ kk * N_l ^ f₃ ll
          have hD₂_ne : D₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hNk_ne) (pow_ne_zero _ hNl_ne)
          have hden3 : ∃ (P3' : MvPolynomial (n ⊕ n) ℤ) (e3' : (n ⊕ n) → ℕ),
              z = algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P3' /
                (algebraMap (MvPolynomial (n ⊕ n) ℤ) _ D₂ *
                  ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e3' j) := by
            refine ⟨P₃, fun j => e₃ j + (if j = kk ∨ j = ll then 0 else f₃ j), ?_⟩
            rw [hP₃_eq]
            congr 1
            have hsplit :
                algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
                (∏ j : n ⊕ n,
                  (if j = kk then N_k else if j = ll then N_l else MvPolynomial.X j) ^ f₃ j) =
                algebraMap (MvPolynomial (n ⊕ n) ℤ) _ D₂ *
                  ∏ j : n ⊕ n,
                    initialCluster (n ⊕ n) j ^ (if j = kk ∨ j = ll then 0 else f₃ j) := by
              rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kk),
              ite_eq_left rfl]
              have hll_mem : ll ∈ Finset.univ.erase kk :=
                Finset.mem_erase.mpr ⟨hkkll.symm, Finset.mem_univ ll⟩
              rw [← Finset.mul_prod_erase (Finset.univ.erase kk) _ hll_mem, ite_eq_right hkkll.symm,
                ite_eq_left rfl]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kk),
                ite_eq_left (Or.inl rfl), pow_zero, one_mul]
              rw [← Finset.mul_prod_erase (Finset.univ.erase kk) _ hll_mem,
                ite_eq_left (Or.inr rfl), pow_zero, one_mul]
              rw [← mul_assoc]
              congr 1
              · simp [D₂]
              · refine Finset.prod_congr rfl fun j hj => ?_
                have hjl : j ≠ ll := (Finset.mem_erase.mp hj).1
                have hjk : j ≠ kk := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                rw [ite_eq_right hjk, ite_eq_right hjl, ite_eq_right (by tauto), map_pow]
            rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ => by rw [pow_add]; ring
          obtain ⟨P3', e3', hz_den3⟩ := hden3
          refine mem_laurent_of_two_denoms
            (pow_ne_zero _ (exchPoly_ne_zero B kk)) hD₂_ne
            ?_ ⟨P1', e1', hz_den1⟩ ⟨P3', e3', hz_den3⟩
          intro q hq hqd1 hqd2
          have hqFk : q ∣ exchPoly B kk := hq.dvd_of_dvd_pow hqd1
          rcases hq.dvd_or_dvd hqd2 with h1 | h2
          · exact hcop_Nk q hq hqFk (hq.dvd_of_dvd_pow h1)
          · exact hcop_Nl q hq hqFk (hq.dvd_of_dvd_pow h2)

/-! ### Section 7: Specialization from principal-coefficient seed to coefficient-free seed -/

private noncomputable def specPoly (n : Type*) [Fintype n] [DecidableEq n] :
    MvPolynomial (n ⊕ n) ℤ →+* FractionRing (MvPolynomial n ℤ) :=
  (MvPolynomial.aeval
    (Sum.elim (initialCluster n) (fun _ => (1 : FractionRing (MvPolynomial n ℤ))))).toRingHom

private lemma specPoly_mem_laurent {n : Type*} [Fintype n] [DecidableEq n]
    (P : MvPolynomial (n ⊕ n) ℤ) (e : (n ⊕ n) →₀ ℕ) :
    specPoly n P / (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e j) ∈
      laurentSubalgebra n := by
  have hP : specPoly n P ∈ laurentSubalgebra n := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      cases j with
      | inl i =>
        simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          Sum.elim_inl]
        exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
      | inr i =>
        simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          Sum.elim_inr]
        exact Subalgebra.one_mem _
  have hden : (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e j)⁻¹ ∈ laurentSubalgebra n := by
    rw [← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem _ fun j _ => ?_
    rw [← inv_pow]
    refine Subalgebra.pow_mem _ ?_ _
    cases j with
    | inl i =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Sum.elim_inl]
      exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    | inr i =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Sum.elim_inr, inv_one]
      exact Subalgebra.one_mem _
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ hP hden

/-- For a Laurent polynomial `z ∈ laurentSubalgebra (n ⊕ n)`, its specialization `specVal z`
is well-defined and agrees with substituting `Sum.inl i ↦ initialCluster n i`, `Sum.inr j ↦ 1`. -/
private lemma spec_eq_of_laurent {n : Type*} [Fintype n] [DecidableEq n]
    {z : FractionRing (MvPolynomial (n ⊕ n) ℤ)}
    {P₁ P₂ : MvPolynomial (n ⊕ n) ℤ} {e₁ e₂ : (n ⊕ n) →₀ ℕ}
    (h1 : z = algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P₁ /
      ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e₁ j)
    (h2 : z = algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P₂ /
      ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e₂ j) :
    specPoly n P₁ / (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e₁ j) =
      specPoly n P₂ / (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e₂ j) := by
  have he1_ne : (∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e₁ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (initialCluster_ne_zero j)
  have he2_ne : (∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e₂ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (initialCluster_ne_zero j)
  have hpoly : P₁ * MvPolynomial.monomial e₂ 1 = P₂ * MvPolynomial.monomial e₁ 1 := by
    apply IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
    have hmap : ∀ e : (n ⊕ n) →₀ ℕ,
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
          (MvPolynomial.monomial e 1) = ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e j := by
      intro e
      have h1 : MvPolynomial.monomial e (1 : ℤ) = ∏ j : n ⊕ n, MvPolynomial.X j ^ e j := by
        simpa [Finsupp.equivFunOnFinite_symm_coe] using (prod_X_pow_eq_monomial e).symm
      rw [h1, map_prod]
      refine Finset.prod_congr rfl fun j _ => by rw [map_pow]
    rw [map_mul, map_mul, hmap e₂, hmap e₁]
    have heq := h1.symm.trans h2
    rw [div_eq_div_iff he1_ne he2_ne] at heq
    exact heq
  have hspec_mon : ∀ e : (n ⊕ n) →₀ ℕ,
      specPoly n (MvPolynomial.monomial e 1) =
        ∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e j := by
    intro e
    have h1 : MvPolynomial.monomial e (1 : ℤ) = ∏ j : n ⊕ n, MvPolynomial.X j ^ e j := by
      simpa [Finsupp.equivFunOnFinite_symm_coe] using (prod_X_pow_eq_monomial e).symm
    rw [h1, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow]
  have hs1_ne : (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e₁ j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_
    cases j with
    | inl i =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Sum.elim_inl]
      exact initialCluster_ne_zero i
    | inr i =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Sum.elim_inr]
      exact one_ne_zero
  have hs2_ne : (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e₂ j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_
    cases j with
    | inl i =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Sum.elim_inl]
      exact initialCluster_ne_zero i
    | inr i =>
      simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Sum.elim_inr]
      exact one_ne_zero
  rw [div_eq_div_iff hs1_ne hs2_ne]
  have hsp := congrArg (specPoly n) hpoly
  rw [map_mul, map_mul, hspec_mon e₂, hspec_mon e₁] at hsp
  exact hsp

private lemma extMatrix_mutateSeq_topLeft {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) :
    ∀ (w : List n) (i j : n),
      (mutateSeq (w.map Sum.inl) (initialCluster (n ⊕ n), extMatrix B)).2 (Sum.inl i) (Sum.inl j) =
        (mutateSeq w (initialCluster n, B)).2 i j := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro i j
    simp [mutateSeq, extMatrix]
  | append_singleton w k ih =>
    intro i j
    rw [List.map_append, List.map_singleton, mutateSeq_append, mutateSeq_append]
    simp only [mutateSeq, List.foldl_cons, List.foldl_nil, seedMutation, matrixMutation,
      Matrix.of_apply, Sum.inl.injEq]
    let swE := (mutateSeq (w.map Sum.inl) (initialCluster (n ⊕ n), extMatrix B)).2
    change (if i = k ∨ j = k then -swE (Sum.inl i) (Sum.inl j)
      else if 0 < swE (Sum.inl i) (Sum.inl k) ∧ 0 < swE (Sum.inl k) (Sum.inl j) then
        swE (Sum.inl i) (Sum.inl j) + swE (Sum.inl i) (Sum.inl k) * swE (Sum.inl k) (Sum.inl j)
      else if swE (Sum.inl i) (Sum.inl k) < 0 ∧ swE (Sum.inl k) (Sum.inl j) < 0 then
        swE (Sum.inl i) (Sum.inl j) - swE (Sum.inl i) (Sum.inl k) * swE (Sum.inl k) (Sum.inl j)
      else swE (Sum.inl i) (Sum.inl j)) = _
    simp only [swE, ih]; rfl

private lemma extMatrix_mutateSeq_spec {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (hB : IsSkewSymmetrizable B) :
    ∀ (w : List n),
      ∀ (i : n ⊕ n),
        ∃ (P : MvPolynomial (n ⊕ n) ℤ) (e : (n ⊕ n) →₀ ℕ),
          (mutateSeq (w.map Sum.inl) (initialCluster (n ⊕ n), extMatrix B)).1 i =
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P /
              ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e j ∧
          specPoly n P / (∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e j) =
            match i with
            | Sum.inl i₀ => (mutateSeq w (initialCluster n, B)).1 i₀
            | Sum.inr _ => 1 := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro i
    refine ⟨MvPolynomial.X i, 0, ?_, ?_⟩
    · simp [mutateSeq, initialCluster]
    · cases i with
      | inl i₀ => simp [mutateSeq, specPoly]
      | inr i₀ => simp [specPoly]
  | append_singleton w k ih =>
    intro i
    -- First obtain the Laurent representation from laurent_phenomenon_of_mutColLinIndep!
    have hmem := laurent_phenomenon_of_mutColLinIndep (w ++ [k]).length (w ++ [k]) le_rfl
      (extMatrix B) (isSkewSymmetrizable_extMatrix hB) (mutColLinIndep_extMatrix B) i
    obtain ⟨P, e₀, hPe⟩ := (mem_laurentSubalgebra_iff _).mp hmem
    let e : (n ⊕ n) →₀ ℕ := Finsupp.equivFunOnFinite.symm e₀
    have hPe' : (mutateSeq ((w ++ [k]).map Sum.inl) (initialCluster (n ⊕ n), extMatrix B)).1 i =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P /
          ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e j := hPe
    refine ⟨P, e, hPe', ?_⟩
    -- Prove that the specialization of P / X^e equals the mutated variable
    rw [List.map_append, List.map_singleton, mutateSeq_append] at hPe'
    simp only [mutateSeq, List.foldl_cons, List.foldl_nil] at hPe'
    rw [mutateSeq_append]
    simp only [mutateSeq, List.foldl_cons, List.foldl_nil]
    let sw := mutateSeq w (initialCluster n, B)
    let swE := mutateSeq (w.map Sum.inl) (initialCluster (n ⊕ n), extMatrix B)
    have hPe : (seedMutation (Sum.inl k) swE).1 i =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) _ P /
          ∏ j : n ⊕ n, initialCluster (n ⊕ n) j ^ e j := hPe'
    by_cases hik : i = Sum.inl k
    · subst hik
      -- Use the exchange relation in swE and specialize both sides!
      have hexch : swE.1 (Sum.inl k) * (seedMutation (Sum.inl k) swE).1 (Sum.inl k) =
          (∏ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
            swE.1 j ^ (swE.2 j (Sum.inl k)).toNat) +
          (∏ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
            swE.1 j ^ (-swE.2 j (Sum.inl k)).toNat) := by
        have hne : swE.1 (Sum.inl k) ≠ 0 :=
          clusterVar_ne_zero (extMatrix B) (w.map Sum.inl) (Sum.inl k)
        simp only [seedMutation, Function.update_self, Finset.prod_filter]
        rw [mul_div_cancel₀ _ hne]
      -- Pick Laurent representations for every j from ih
      choose Pj ej hPj_eq hPj_spec using ih
      have finsupp_sum_apply : ∀ (S : Finset (n ⊕ n)) (g : (n ⊕ n) → (n ⊕ n) →₀ ℕ) (r : n ⊕ n),
          (∑ j ∈ S, g j) r = ∑ j ∈ S, g j r := by
        intro S g r
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a t ha ihS => simp [Finset.sum_insert ha]
      -- Common denominator for the products and LHS
      let E : (n ⊕ n) →₀ ℕ := e + ej (Sum.inl k) +
        ∑ j : n ⊕ n, (swE.2 j (Sum.inl k)).natAbs • ej j
      -- Express each swE.1 j as Pj j / X^(ej j), clear denominators in hexch, and apply specPoly!
      have hspec_eq :
          sw.1 k * (specPoly n P / ∏ j : n ⊕ n, specPoly n (MvPolynomial.X j) ^ e j) =
            (∏ j ∈ Finset.univ.filter (fun j => 0 < sw.2 j k),
              sw.1 j ^ (sw.2 j k).toNat) +
            (∏ j ∈ Finset.univ.filter (fun j => sw.2 j k < 0),
              sw.1 j ^ (-sw.2 j k).toNat) := by
        -- Build explicit numerator polynomials for LHS and RHS over common denominator E
        let lhsP : MvPolynomial (n ⊕ n) ℤ :=
          Pj (Sum.inl k) * P * MvPolynomial.monomial (E - (ej (Sum.inl k) + e)) 1
        let posE : (n ⊕ n) →₀ ℕ :=
          ∑ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
            (swE.2 j (Sum.inl k)).toNat • ej j
        let negE : (n ⊕ n) →₀ ℕ :=
          ∑ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
            (-swE.2 j (Sum.inl k)).toNat • ej j
        let rhsP : MvPolynomial (n ⊕ n) ℤ :=
          (∏ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
            Pj j ^ (swE.2 j (Sum.inl k)).toNat) * MvPolynomial.monomial (E - posE) 1 +
          (∏ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
            Pj j ^ (-swE.2 j (Sum.inl k)).toNat) * MvPolynomial.monomial (E - negE) 1
        have hle_lhs : ej (Sum.inl k) + e ≤ E := by
          intro r
          simp only [E, Finsupp.add_apply]
          omega
        have hle_pos : posE ≤ E := by
          intro r
          dsimp only [posE, E]
          simp only [Finsupp.add_apply]
          rw [finsupp_sum_apply, finsupp_sum_apply]
          simp only [Finsupp.smul_apply, smul_eq_mul]
          have hsub : ∑ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
              (swE.2 j (Sum.inl k)).toNat * ej j r ≤
              ∑ j : n ⊕ n, (swE.2 j (Sum.inl k)).natAbs * ej j r := by
            calc ∑ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
                  (swE.2 j (Sum.inl k)).toNat * ej j r
                ≤ ∑ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
                    (swE.2 j (Sum.inl k)).natAbs * ej j r := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hpos : 0 < swE.2 j (Sum.inl k) := (Finset.mem_filter.mp hj).2
                  have : (swE.2 j (Sum.inl k)).toNat = (swE.2 j (Sum.inl k)).natAbs := by omega
                  rw [this]
              _ ≤ ∑ j : n ⊕ n, (swE.2 j (Sum.inl k)).natAbs * ej j r :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          omega
        have hle_neg : negE ≤ E := by
          intro r
          dsimp only [negE, E]
          simp only [Finsupp.add_apply]
          rw [finsupp_sum_apply, finsupp_sum_apply]
          simp only [Finsupp.smul_apply, smul_eq_mul]
          have hsub : ∑ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
              (-swE.2 j (Sum.inl k)).toNat * ej j r ≤
              ∑ j : n ⊕ n, (swE.2 j (Sum.inl k)).natAbs * ej j r := by
            calc ∑ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
                  (-swE.2 j (Sum.inl k)).toNat * ej j r
                ≤ ∑ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
                    (swE.2 j (Sum.inl k)).natAbs * ej j r := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hneg : swE.2 j (Sum.inl k) < 0 := (Finset.mem_filter.mp hj).2
                  have : (-swE.2 j (Sum.inl k)).toNat = (swE.2 j (Sum.inl k)).natAbs := by omega
                  rw [this]
              _ ≤ ∑ j : n ⊕ n, (swE.2 j (Sum.inl k)).natAbs * ej j r :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          omega
        -- Helper: product of X^e
        have hprod_add : ∀ a b : (n ⊕ n) →₀ ℕ,
            (∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ (a + b) r) =
              (∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ a r) *
                (∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ b r) := by
          intro a b
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => by rw [Finsupp.add_apply, pow_add]
        have hmap_mon : ∀ a : (n ⊕ n) →₀ ℕ,
            algebraMap (MvPolynomial (n ⊕ n) ℤ) (FractionRing (MvPolynomial (n ⊕ n) ℤ))
              (MvPolynomial.monomial a 1) = ∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ a r := by
          intro a
          have h1 : MvPolynomial.monomial a (1 : ℤ) = ∏ r : n ⊕ n, MvPolynomial.X r ^ a r := by
            simpa [Finsupp.equivFunOnFinite_symm_coe] using (prod_X_pow_eq_monomial a).symm
          rw [h1, map_prod]
          refine Finset.prod_congr rfl fun r _ => by rw [map_pow]
        have hprod_ne : ∀ a : (n ⊕ n) →₀ ℕ,
            (∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ a r) ≠ 0 := fun a =>
          Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (initialCluster_ne_zero r)
        have hlhs_eq : swE.1 (Sum.inl k) * (seedMutation (Sum.inl k) swE).1 (Sum.inl k) =
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ lhsP /
              ∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ E r := by
          rw [hPj_eq (Sum.inl k), hPe]
          dsimp only [lhsP]
          rw [map_mul, map_mul, hmap_mon]
          have hE_split : E = (ej (Sum.inl k) + e) + (E - (ej (Sum.inl k) + e)) := by
            ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            have := hle_lhs r; simp only [Finsupp.add_apply] at this; omega
          conv_rhs => rhs; rw [hE_split, hprod_add, hprod_add]
          rw [div_mul_div_comm, mul_div_mul_right _ _ (hprod_ne _)]
        have hrhs_eq :
            (∏ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
              swE.1 j ^ (swE.2 j (Sum.inl k)).toNat) +
            (∏ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
              swE.1 j ^ (-swE.2 j (Sum.inl k)).toNat) =
            algebraMap (MvPolynomial (n ⊕ n) ℤ) _ rhsP /
              ∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ E r := by
          have hprod_div : ∀ (S : Finset (n ⊕ n)) (f : (n ⊕ n) → ℕ),
              (∏ j ∈ S, swE.1 j ^ f j) =
                algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (∏ j ∈ S, Pj j ^ f j) /
                  ∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ (∑ j ∈ S, f j • ej j) r := by
            intro S f
            have h1 : ∀ j ∈ S, swE.1 j ^ f j =
                algebraMap (MvPolynomial (n ⊕ n) ℤ) _ (Pj j ^ f j) /
                  ∏ r : n ⊕ n, initialCluster (n ⊕ n) r ^ (f j • ej j) r := by
              intro j _
              rw [hPj_eq j, div_pow, map_pow, ← Finset.prod_pow]
              congr 1
              refine Finset.prod_congr rfl fun r _ => by
                rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul, mul_comm]
            rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, map_prod]
            congr 1
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun r _ => by
              rw [finsupp_sum_apply]
              exact Finset.prod_pow_eq_pow_sum S (fun j => (f j • ej j) r)
                (initialCluster (n ⊕ n) r)
          rw [hprod_div, hprod_div]
          dsimp only [rhsP]
          rw [map_add, map_mul, map_mul, hmap_mon, hmap_mon, add_div]
          have hE_pos : E = posE + (E - posE) := by
            ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hle_pos r; omega
          have hE_neg : E = negE + (E - negE) := by
            ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hle_neg r; omega
          congr 1
          · conv_rhs => rhs; rw [hE_pos, hprod_add]
            rw [mul_div_mul_right _ _ (hprod_ne _)]
          · conv_rhs => rhs; rw [hE_neg, hprod_add]
            rw [mul_div_mul_right _ _ (hprod_ne _)]
        have hpoly_eq : lhsP = rhsP := by
          apply IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ)
            (FractionRing (MvPolynomial (n ⊕ n) ℤ))
          have hdiv := hlhs_eq.symm.trans (hexch.trans hrhs_eq)
          exact (div_left_inj₀ (hprod_ne E)).mp hdiv
        -- Now apply specPoly n to hpoly_eq and divide by ∏ specPoly n (X r) ^ E r!
        have hs_ne : ∀ a : (n ⊕ n) →₀ ℕ,
            (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ a r) ≠ 0 := by
          intro a
          refine Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ ?_
          cases r with
          | inl r₀ =>
            simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
              Sum.elim_inl]
            exact initialCluster_ne_zero r₀
          | inr r₀ =>
            simp only [specPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
              Sum.elim_inr]
            exact one_ne_zero
        have hs_add : ∀ a b : (n ⊕ n) →₀ ℕ,
            (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ (a + b) r) =
              (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ a r) *
                (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ b r) := by
          intro a b
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => by rw [Finsupp.add_apply, pow_add]
        have hspec_mon : ∀ a : (n ⊕ n) →₀ ℕ,
            specPoly n (MvPolynomial.monomial a 1) =
              ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ a r := by
          intro a
          have h1 : MvPolynomial.monomial a (1 : ℤ) = ∏ r : n ⊕ n, MvPolynomial.X r ^ a r := by
            simpa [Finsupp.equivFunOnFinite_symm_coe] using (prod_X_pow_eq_monomial a).symm
          rw [h1, map_prod]
          refine Finset.prod_congr rfl fun r _ => by rw [map_pow]
        have hsp_div :
            specPoly n lhsP / (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ E r) =
              specPoly n rhsP / (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ E r) := by
          rw [hpoly_eq]
        -- Simplify LHS of hsp_div
        have hsp_lhs : specPoly n lhsP / (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ E r) =
            sw.1 k * (specPoly n P / ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ e r) := by
          have hE_split : E = (ej (Sum.inl k) + e) + (E - (ej (Sum.inl k) + e)) := by
            ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            have := hle_lhs r; simp only [Finsupp.add_apply] at this; omega
          have hk_spec : specPoly n (Pj (Sum.inl k)) /
              (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ ej (Sum.inl k) r) = sw.1 k :=
            hPj_spec (Sum.inl k)
          rw [← hk_spec]
          dsimp only [lhsP]
          rw [map_mul, map_mul, hspec_mon]
          conv_lhs => rhs; rw [hE_split, hs_add, hs_add]
          rw [mul_div_mul_right _ _ (hs_ne _), div_mul_div_comm]
        -- Simplify RHS of hsp_div
        have hsp_prod : ∀ (S : Finset (n ⊕ n)) (f : (n ⊕ n) → ℕ),
            specPoly n (∏ j ∈ S, Pj j ^ f j) /
              (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ (∑ j ∈ S, f j • ej j) r) =
            ∏ j ∈ S, (match j with | Sum.inl j₀ => sw.1 j₀ | Sum.inr _ => 1) ^ f j := by
          intro S f
          have h1 : ∀ j ∈ S,
              (match j with | Sum.inl j₀ => sw.1 j₀ | Sum.inr _ => 1) ^ f j =
                specPoly n (Pj j ^ f j) /
                  ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ (f j • ej j) r := by
            intro j _
            rw [← hPj_spec j, div_pow, map_pow, ← Finset.prod_pow]
            congr 1
            refine Finset.prod_congr rfl fun r _ => by
              rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul, mul_comm]
          rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, map_prod]
          congr 1
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun r _ => by
            rw [finsupp_sum_apply]
            exact (Finset.prod_pow_eq_pow_sum S (fun j => (f j • ej j) r)
              (specPoly n (MvPolynomial.X r))).symm
        have hsp_rhs : specPoly n rhsP / (∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ E r) =
            (∏ j ∈ Finset.univ.filter (fun j => 0 < sw.2 j k),
              sw.1 j ^ (sw.2 j k).toNat) +
            (∏ j ∈ Finset.univ.filter (fun j => sw.2 j k < 0),
              sw.1 j ^ (-sw.2 j k).toNat) := by
          dsimp only [rhsP]
          rw [map_add, map_mul, map_mul, hspec_mon, hspec_mon, add_div]
          have hE_pos : E = posE + (E - posE) := by
            ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hle_pos r; omega
          have hE_neg : E = negE + (E - negE) := by
            ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hle_neg r; omega
          have hterm1 : (specPoly n (∏ j ∈ Finset.univ.filter (fun j => 0 < swE.2 j (Sum.inl k)),
                Pj j ^ (swE.2 j (Sum.inl k)).toNat) *
                ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ (E - posE) r) /
                ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ E r =
              ∏ j ∈ Finset.univ.filter (fun j => 0 < sw.2 j k),
                sw.1 j ^ (sw.2 j k).toNat := by
            conv_lhs => rhs; rw [hE_pos, hs_add]
            rw [mul_div_mul_right _ _ (hs_ne _), hsp_prod]
            rw [Finset.prod_filter, Fintype.prod_sum_type]
            have hinr : (∏ j : n,
                if 0 < swE.2 (Sum.inr j) (Sum.inl k) then
                  (1 : FractionRing (MvPolynomial n ℤ)) ^ (swE.2 (Sum.inr j) (Sum.inl k)).toNat
                else 1) = 1 := by
              refine Finset.prod_eq_one fun j _ => by split_ifs <;> simp
            rw [hinr, mul_one, Finset.prod_filter]
            refine Finset.prod_congr rfl fun j _ => ?_
            have htl := extMatrix_mutateSeq_topLeft B w j k
            change swE.2 (Sum.inl j) (Sum.inl k) = sw.2 j k at htl
            rw [htl]
          have hterm2 : (specPoly n (∏ j ∈ Finset.univ.filter (fun j => swE.2 j (Sum.inl k) < 0),
                Pj j ^ (-swE.2 j (Sum.inl k)).toNat) *
                ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ (E - negE) r) /
                ∏ r : n ⊕ n, specPoly n (MvPolynomial.X r) ^ E r =
              ∏ j ∈ Finset.univ.filter (fun j => sw.2 j k < 0),
                sw.1 j ^ (-sw.2 j k).toNat := by
            conv_lhs => rhs; rw [hE_neg, hs_add]
            rw [mul_div_mul_right _ _ (hs_ne _), hsp_prod]
            rw [Finset.prod_filter, Fintype.prod_sum_type]
            have hinr : (∏ j : n,
                if swE.2 (Sum.inr j) (Sum.inl k) < 0 then
                  (1 : FractionRing (MvPolynomial n ℤ)) ^ (-swE.2 (Sum.inr j) (Sum.inl k)).toNat
                else 1) = 1 := by
              refine Finset.prod_eq_one fun j _ => by split_ifs <;> simp
            rw [hinr, mul_one, Finset.prod_filter]
            refine Finset.prod_congr rfl fun j _ => ?_
            have htl := extMatrix_mutateSeq_topLeft B w j k
            change swE.2 (Sum.inl j) (Sum.inl k) = sw.2 j k at htl
            rw [htl]
          rw [hterm1, hterm2]
        rw [← hsp_lhs, hsp_div, hsp_rhs]
      -- Divide both sides by sw.1 k ≠ 0!
      have hswk_ne : sw.1 k ≠ 0 := clusterVar_ne_zero B w k
      have hdef : (seedMutation k sw).1 k =
          ((∏ j ∈ Finset.univ.filter (fun j => 0 < sw.2 j k),
              sw.1 j ^ (sw.2 j k).toNat) +
            (∏ j ∈ Finset.univ.filter (fun j => sw.2 j k < 0),
              sw.1 j ^ (-sw.2 j k).toNat)) / sw.1 k := by
        simp [seedMutation, Finset.prod_filter]
      change _ = (seedMutation k sw).1 k
      rw [hdef]
      exact (eq_div_iff_mul_eq hswk_ne).mpr (by rw [mul_comm]; exact hspec_eq)
    · -- i ≠ Sum.inl k: unchanged by seedMutation (Sum.inl k)!
      obtain ⟨P', e', hP'eq, hP'spec⟩ := ih i
      have hunch : (seedMutation (Sum.inl k) swE).1 i = swE.1 i := by
        simp [seedMutation, hik]
      rw [hunch] at hPe
      rw [spec_eq_of_laurent hPe hP'eq, hP'spec]
      cases i with
      | inl i₀ =>
        have hi₀k : i₀ ≠ k := fun h => hik (congrArg Sum.inl h)
        change sw.1 i₀ = (seedMutation k sw).1 i₀
        simp [seedMutation, hi₀k]
      | inr i₀ => rfl

end laurentPhenomenonProof

open laurentPhenomenonProof in
/-- **Laurent phenomenon (coefficient-free).** Let `B` be a skew-symmetrizable integer
`n × n` matrix and start from the seed `((X_i), B)` in `ℚ(X_i : i ∈ n)`. Every cluster variable
of every seed obtained by iterated mutation is a Laurent polynomial in the `X_i` with integer
coefficients (Fomin, Williams and Zelevinsky, *Introduction to cluster algebras, Chapters 1–3*,
arXiv:1608.05735v5, Theorem 3.3.1, in the case without frozen variables; Fomin and
Zelevinsky, *Cluster algebras I*, J. Amer. Math. Soc. 15 (2002), Theorem 3.1). The source
theorem also allows frozen variables and expands in every extended cluster; this statement is
the coefficient-free case, relative to the initial cluster, which by relabelling the initial seed
covers expansions in any cluster of the pattern. -/
theorem laurent_phenomenon {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (hB : IsSkewSymmetrizable B) (w : List n) (i : n) :
    (mutateSeq w (initialCluster n, B)).1 i ∈ laurentSubalgebra n := by
  obtain ⟨P, e, _, hspec⟩ := extMatrix_mutateSeq_spec B hB w (Sum.inl i)
  dsimp only at hspec
  rw [← hspec]
  exact specPoly_mem_laurent P e

end MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted
