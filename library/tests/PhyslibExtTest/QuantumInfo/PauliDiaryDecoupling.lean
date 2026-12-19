/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PauliDiaryDecoupling
import QuantumInfo.ForMathlib.Isometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open PauliDiary Matrix Complex Finset
open scoped Matrix Kronecker ComplexOrder

namespace PauliDiaryExamples

/-- Complex matrices on a finite basis. -/
private abbrev M (a : Type) := Matrix a a ℂ

/-- One-qubit Pauli matrices used to verify conjugations entrywise. -/
private def singleP : Fin 4 → M (Fin 2) := ![1, Qubit.X.val, Qubit.Y.val, Qubit.Z.val]

/-- The negative flag determines the sign of a conjugated string. -/
private def sgn (s : Bool) : ℂ := if s then -1 else 1

/-- Computational basis of one qubit. -/
private abbrev Q :=
  Fin 2

/-- One-site Pauli labels in identity, X, Y, Z order. -/
private abbrev P :=
  Fin 4

/-- Ordered pair of Pauli labels. -/
private abbrev S :=
  P × P

/-- Two local rotation choices and a swap bit. -/
private abbrev T :=
  Fin 3 × Fin 3 × Bool

/-- Concrete two-qubit Pauli matrix. -/
private def P2 (p : S) : M (Q × Q) :=
  singleP p.1 ⊗ₖ singleP p.2

/-- Conjugation by a circuit unitary. -/
private def conj {a : Type} [Fintype a] [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (X : M a) :=
  U.val * X * U.valᴴ

/-- Conjugation implements the proposed label map up to a sign. -/
private def PM {a p : Type} [Fintype a] [DecidableEq a] (P : p → M a)
    (U : Matrix.unitaryGroup a ℂ) (im : p → p) : Prop :=
  ∀ i, ∃ s : Bool, conj U (P i) = sgn s • P (im i)

private lemma pmid {a p : Type} [Fintype a] [DecidableEq a] (P : p → M a) : PM P 1 id :=
  by intro i; exact ⟨false, by simp [conj, sgn]⟩

private lemma pmcomp {a p : Type} [Fintype a] [DecidableEq a] {P : p → M a}
    {U V : Matrix.unitaryGroup a ℂ} {f g : p → p} (h : PM P U f) (h' : PM P V g) :
    PM P (V * U) (g ∘ f) := by
  intro i; obtain ⟨s, e⟩ := h i; obtain ⟨t, d⟩ := h' (f i)
  refine ⟨(xor s t), ?_⟩; change (V.val * U.val) * P i * (V.val * U.val)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = V.val * conj U (P i) * V.valᴴ := by simp only [conj, Matrix.mul_assoc]
    _ = _ := by
      rw [e, Matrix.mul_smul, Matrix.smul_mul]
      change _ • conj V (P (f i)) = _; rw [d, smul_smul]
      cases s <;> cases t <;> simp [sgn]

private lemma pmtensor {U V : Matrix.unitaryGroup Q ℂ} {f g : P → P}
    (h : PM singleP U f) (h' : PM singleP V g) : PM P2 (U ⊗ᵤ V) (Prod.map f g) := by
  intro ⟨i, j⟩; obtain ⟨s, e⟩ := h i; obtain ⟨t, d⟩ := h' j; refine ⟨(xor s t), ?_⟩
  change ((U.val ⊗ₖ V.val) * (singleP i ⊗ₖ singleP j)) * (U.val ⊗ₖ V.val)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ←
    Matrix.mul_kronecker_mul]
  change (conj U (singleP i) ⊗ₖ conj V (singleP j)) = _
  rw [e, d, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  cases s <;> cases t <;> simp [sgn, P2]

/-- Unsigned nonidentity cycle induced by H after S. -/
private def cyc : P → P :=
  ![0, 2, 3, 1]

/-- Apply the phase gate, then Hadamard. -/
private def V :=
  Qubit.H * Qubit.S

private lemma pmv : PM singleP V cyc := by
  intro i; refine ⟨decide (i = 1 ∨ i = 2), ?_⟩
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
          norm_num [conj, V, Qubit.H, Qubit.S, cyc, singleP, Qubit.X, Qubit.Y, Qubit.Z,
            sgn, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Matrix.one_apply, Complex.star_def] <;>
        ring_nf <;>
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt] <;>
    ring

/-- One of the identity, HS, or its square. -/
private def rot (k : Fin 3) : Matrix.unitaryGroup Q ℂ :=
  ![1, V, V * V] k

/-- The three corresponding unsigned Pauli permutations. -/
private def rotI (k : Fin 3) : P → P :=
  ![id, cyc, cyc ∘ cyc] k

private lemma pmrot (k : Fin 3) : PM singleP (rot k) (rotI k) := by
  fin_cases k
  · exact pmid _
  · exact pmv
  · exact pmcomp (f := cyc) (g := cyc) pmv pmv

/-- Unsigned label table of the first-qubit-controlled NOT. -/
private def cn : S → S := fun p ↦
  ![![(0, 0), (0, 1), (3, 2), (3, 3)], ![(1, 1), (1, 0), (2, 3), (2, 2)],
      ![(2, 1), (2, 0), (1, 3), (1, 2)], ![(3, 0), (3, 1), (0, 2), (0, 3)]]
    p.1 p.2

/-- The two CNOT input labels whose conjugation has a minus sign. -/
private def negcn (p : S) : Bool :=
  decide (p = (1, 3) ∨ p = (2, 2))

private lemma cnotEntry (a b : Q × Q) :
    Qubit.CNOT.val a b = (if b = (a.1, a.2 + a.1) then 1 else 0) := by
  rcases a with ⟨i, j⟩; rcases b with ⟨u, v⟩
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
    norm_num [Qubit.CNOT, Qubit.controllize, Qubit.X]

private lemma reentry {a : Type} [Fintype a] [DecidableEq a]
    (U : Matrix.unitaryGroup a ℂ) (f : a → a)
    (e : ∀ i j, U.val i j = if j = f i then 1 else 0) (X : M a) (i j : a) :
    conj U X i j = X (f i) (f j) := by
  simp [conj, Matrix.mul_apply, e, Matrix.conjTranspose_apply, ite_mul, apply_ite]

set_option maxHeartbeats 1600000 in
-- Compare the matrix entries for all sixteen signed CNOT conjugations.
private lemma cnotAct (p : S) : conj Qubit.CNOT (P2 p) = sgn (negcn p) • P2 (cn p) := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [reentry _ _ cnotEntry]; rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      fin_cases l <;>
    norm_num [P2, negcn, cn, sgn, singleP, Qubit.X, Qubit.Y, Qubit.Z, Matrix.one_apply]

/-- Register SWAP as a permutation unitary. -/
private def swapU : Matrix.unitaryGroup (Q × Q) ℂ :=
  ⟨Equiv.Perm.permMatrix ℂ (Equiv.prodComm Q Q),
    Equiv.Perm.permMatrix_mem_unitaryGroup (Equiv.prodComm Q Q)⟩

private lemma swapEnt (a b : Q × Q) : swapU.val a b = if b = a.swap then 1 else 0 := by
  rcases a with ⟨i, j⟩; rcases b with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

private lemma swapAct : PM P2 swapU Prod.swap := by
  intro p; refine ⟨false, ?_⟩
  ext i j; rw [reentry _ _ swapEnt]; simp [P2, sgn, mul_comm]

/-- Independent one-qubit rotations followed by an optional SWAP. -/
private def localU (t : T) :=
  (if t.2.2 then swapU else 1) * (rot t.1 ⊗ᵤ rot t.2.1)

/-- Unsigned label map of the local rotation and swap layer. -/
private def localI (t : T) : S → S :=
  (if t.2.2 then Prod.swap else id) ∘ Prod.map (rotI t.1) (rotI t.2.1)

private lemma localA (t : T) : PM P2 (localU t) (localI t) := by
  apply pmcomp (pmtensor (pmrot _) (pmrot _)); split <;> simp_all [swapAct, pmid]

/-- Two independent local layers and ten equiprobable middle choices. -/
private abbrev sample :=
  T × Fin 10 × T

/-- CNOT on nine of the ten middle choices, identity on the other. -/
private def circuit (s : sample) :=
  localU s.2.2 * (if s.2.1 = 0 then 1 else Qubit.CNOT) * localU s.1

/-- Action of the middle choice on a Pauli label. -/
private def mid (j : Fin 10) (p : S) : S :=
  if j = 0 then p else cn p

/-- Composition of the three unsigned conjugation maps. -/
private def image (s : sample) : S → S :=
  (localI s.2.2 ∘ mid s.2.1) ∘ localI s.1

private lemma actual (s : sample) : PM P2 (circuit s) (image s) := by
  apply pmcomp (localA s.1); apply pmcomp _ (localA s.2.2); by_cases e : s.2.1 = 0
  · simp only [e, ite_true]; intro i
    exact (pmid P2 i : ∃ b, conj 1 (P2 i) = sgn b • P2 i)
  · simp only [e, ite_false]; intro p
    simpa [mid, e] using
      (show ∃ b, conj Qubit.CNOT (P2 p) = sgn b • P2 (cn p) from ⟨_, cnotAct p⟩)

/-- Number of nonidentity factors. -/
private def weight (p : S) : ℕ :=
  (if p.1 = 0 then 0 else 1) + (if p.2 = 0 then 0 else 1)

/-- Local-layer count within a permutation orbit of fixed Pauli weight. -/
private def mult (p q : S) : ℕ :=
  if weight p = weight q then
    (if weight p = 0 then 18 else if weight p = 1 then 3 else 2)
  else 0

private lemma layerCount (p q : S) :
    (∑ u : T, if localI u p = q then 1 else 0 : ℕ) = mult p q := by decide +revert

private lemma midCount (p q : S) :
    (∑ j : Fin 10, mult (mid j p) q) = mult p q + 9 * mult (cn p) q := by decide +revert

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- Count the 18 local choices for each nonidentity input and output pair.
private lemma combined (p q : S) (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    (∑ u : T, (mult (localI u p) q + 9 * mult (cn (localI u p)) q)) = 216 := by
  decide +revert

private lemma preserves {p : S} (hp : p ≠ (0, 0)) (j : sample) : image j p ≠ (0, 0) := by
  have le : ∀ (t : T) (a : S), localI t a = (0, 0) ↔ a = (0, 0) := by decide
  have me : ∀ (t : Fin 10) (a : S), mid t a = (0, 0) ↔ a = (0, 0) := by decide
  change localI j.2.2 (mid j.2.1 (localI j.1 p)) ≠ _
  simpa only [ne_eq, le, me] using hp

private lemma uniformCount (p q : S) (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    (∑ j : sample, if image j p = q then 1 else 0 : ℕ) = 216 := by
  have sub (u : T) :
    (∑ v : Fin 10 × T, if image (u, v) p = q then 1 else 0 : ℕ) =
      (∑ j : Fin 10, ∑ v : T, if localI v (mid j (localI u p)) = q then 1 else 0 : ℕ) :=
    Fintype.sum_prod_type _
  rw [Fintype.sum_prod_type]; simp_rw [sub]
  change
    (∑ u : T,
          ∑ j : Fin 10, ∑ v : T, if localI v (mid j (localI u p)) = q then 1 else 0 :
        ℕ) =
      216
  simp_rw [layerCount, midCount]; exact combined p q hp hq

private lemma mixed :
    UniformImages (k := .bit) (h := .bit) (c := .bit) (d := .bit) ProbDistribution.uniform
      image := by
  constructor
  · intro t p hp; exact preserves hp t
  · intro p hp q hq; change S at p q; have eq := uniformCount p q hp hq
    change
      ∑ t : sample,
          (ProbDistribution.uniform (α := sample) t : ℝ) *
            (if image t p = q then 1 else 0) =
        1 / ((4 : ℝ) ^ 2 - 1)
    have cc : Fintype.card sample = 3240 := by norm_num [sample, T, Fintype.card_prod]
    simp only [ProbDistribution.uniform_def, ← Finset.mul_sum]
    have rn : (∑ t : sample, if image t p = q then (1 : ℝ) else 0) = 216 := by
      exact_mod_cast eq
    rw [rn]; norm_num

attribute [local irreducible] circuit PauliDiary.residual ProbDistribution.uniform in
-- Check the concrete 3/20 and 3/5 predictions on actual circuit matrices.
example :
    ∃ neg : sample → S → Bool,
      (∀ t,
          SignedAction (k := .bit) (h := .bit) (c := .bit) (d := .bit) (Equiv.refl _)
            (circuit t) (image t) (neg t)) ∧
        (∑ t : sample,
              (ProbDistribution.uniform (α := sample) t : ℝ) *
                hsSquared
                  (PauliDiary.residual (k := .bit) (h := .bit) (c := .bit) (d := .bit)
                    (Equiv.refl _) (circuit t))) =
            3 / 20 ∧
          (∑ t : sample,
              (ProbDistribution.uniform (α := sample) t : ℝ) *
                (PauliDiary.residual (k := .bit) (h := .bit) (c := .bit) (d := .bit) (Equiv.refl _)
                      (circuit t)).traceNorm ^
                  2) ≤
            3 / 5 := by
  choose neg en using fun (t : sample) (p : S) ↦ actual t p
  have ac (t : sample) :
    SignedAction (k := .bit) (h := .bit) (c := .bit) (d := .bit) (Equiv.refl _) (circuit t)
      (image t) (neg t) :=
    fun p ↦ en t p
  have m :=
    finite_decoupling (k := .bit) (h := .bit) (c := .bit) (d := .bit) (Equiv.refl _)
      (ProbDistribution.uniform (α := sample)) circuit image neg ac mixed
      (show 1 < 4 by decide)
  refine ⟨neg, ac, ?_, ?_⟩
  · apply m.1.trans; symm
    change (3 / 20 : ℝ) = ((2 ^ 2 - 1) * (2 ^ 2 - 1) / ((2 * 2) ^ 2 - 1)) / (2 * 2)
    norm_num
  · apply m.2.1.trans_eq; symm
    change (3 / 5 : ℝ) = (2 ^ 2 - 1) * (2 ^ 2 - 1) / ((2 * 2) ^ 2 - 1); norm_num

end PauliDiaryExamples
