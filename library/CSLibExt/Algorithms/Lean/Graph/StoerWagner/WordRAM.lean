/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StoerWagner.Cuts
public import CSLibExt.Computability.Machines.MECWordRAM
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! # Matrix input and finite-word output specification for Stoer–Wagner -/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.Graph.StoerWagner

/-- Total input weight counts each undirected entry once, including any diagonal entry once.
Loops are included in the input word bound but do not contribute to a cut.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§1–2.

The upper-triangular encoding of input weight is derived here. -/
def totalWeight {n : ℕ} (G : WeightedGraph (Fin n)) : ℕ :=
  ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2), G.weight p.1 p.2

/-- Every cut weight is bounded by the total input weight, with no factor of two for symmetric
matrix entries.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §1, cut weight.

Derived here by orienting each crossing pair into the upper triangle. -/
theorem cutWeight_le_totalWeight {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) :
    cutWeight G S ≤ totalWeight G := by
  let T : Finset (Fin n × Fin n) := S ×ˢ (univ \ S)
  let F (p : Fin n × Fin n) := if p.1 ≤ p.2 then p else p.swap
  have hon (p : Fin n × Fin n) : G.weight (F p).1 (F p).2 = G.weight p.1 p.2 := by
    by_cases h : p.1 ≤ p.2
    · simp [F, h]
    · simpa [F, h] using G.symmetric p.2 p.1
  have hinj : Set.InjOn F ↑T := by
    intro p hp q hq he
    have hp' := Finset.mem_product.mp (show p ∈ T from hp)
    have hq' := Finset.mem_product.mp (show q ∈ T from hq)
    by_cases hpp : p.1 ≤ p.2 <;> by_cases hqq : q.1 ≤ q.2
    · simpa [F, hpp, hqq] using he
    · have h : p.1 = q.2 := congrArg Prod.fst (show p = q.swap by simpa [F, hpp, hqq] using he)
      exact ((Finset.mem_sdiff.mp hq'.2).2 (h ▸ hp'.1)).elim
    · have h : p.2 = q.1 := congrArg Prod.fst (show p.swap = q by simpa [F, hpp, hqq] using he)
      exact ((Finset.mem_sdiff.mp hp'.2).2 (h.symm ▸ hq'.1)).elim
    · have h : p.swap = q.swap := by simpa [F, hpp, hqq] using he
      exact Prod.swap_injective h
  have hsub : T.image F ⊆ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2) := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    by_cases h : q.1 ≤ q.2
    · simp [F, h]
    · simpa [F, h] using le_of_not_ge h
  calc
    cutWeight G S = ∑ p ∈ T, G.weight p.1 p.2 := by rw [Finset.sum_product]; rfl
    _ = ∑ p ∈ T.image F, G.weight p.1 p.2 := by
      rw [Finset.sum_image hinj]
      exact sum_congr rfl (fun p _ => (hon p).symm)
    _ ≤ totalWeight G := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- At a word size storing the total, no lifted cut weight wraps modulo the word range. In
particular this applies to the singleton phase cut in any graph of super-vertices.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2;
E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

Derived here from the cut bound and the contraction identity. -/
theorem quotient_cutWeight_mod {n bits : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : WeightedGraph (Fin n)) (π : Fin n → U) (S : Finset U)
    (h : totalWeight G < 2 ^ bits) :
    cutWeight (quotientWeights G π) S % 2 ^ bits = cutWeight (quotientWeights G π) S := by
  rw [cutWeight_quotientWeights]
  exact Nat.mod_eq_of_lt ((cutWeight_le_totalWeight G _).trans_lt h)

/-- A maximum-adjacency search key is the weight from an unselected vertex to the prefix.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2,
`MinimumCutPhase`. -/
def prefixKey {V : Type*} (G : WeightedGraph V) (S : Finset V) (v : V) : ℕ :=
  ∑ u ∈ S, G.weight v u

/-- Adding a newly selected vertex increments each remaining key by its edge weight to that
vertex. It does not recompute a prefix sum from scratch.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§2 and 4.

Derived here as the dense-matrix key update. -/
theorem prefixKey_insert {V : Type*} [DecidableEq V] (G : WeightedGraph V) (S : Finset V)
    {u v : V} (hu : u ∉ S) : prefixKey G (insert u S) v = prefixKey G S v + G.weight v u := by
  rw [prefixKey, sum_insert hu, add_comm, prefixKey]

/-- A quotient key for a vertex outside the prefix fits whenever the original total fits.
This includes off-diagonal matrix entries as the one-element prefix case, but makes no claim
about the unused quotient diagonal.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§2 and 4;
E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

Derived here by bounding the prefix by the entire cut about the unselected vertex. -/
theorem quotient_prefixKey_mod {n bits : ℕ} {U : Type*} [Finite U] [DecidableEq U]
    (G : WeightedGraph (Fin n)) (π : Fin n → U) (S : Finset U) (v : U) (hv : v ∉ S)
    (h : totalWeight G < 2 ^ bits) :
    prefixKey (quotientWeights G π) S v % 2 ^ bits = prefixKey (quotientWeights G π) S v := by
  let _ := Fintype.ofFinite U
  have hsub : S ⊆ univ \ ({v} : Finset U) := by
    intro x hx
    simp only [mem_sdiff, mem_univ, mem_singleton, true_and]
    exact fun he => hv (he ▸ hx)
  have hk : prefixKey (quotientWeights G π) S v ≤ cutWeight (quotientWeights G π) {v} := by
    simp only [prefixKey, cutWeight, sum_singleton]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [cutWeight_quotientWeights] at hk
  exact Nat.mod_eq_of_lt ((hk.trans (cutWeight_le_totalWeight G _)).trans_lt h)

/-- The number of vertex visits allowing one maximum-key scan and one key-update scan per
selection in a dense phase, over phase sizes through `n`. This counts visits, not RAM instructions.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§2 and 4.

The dense-scan count is derived here. -/
def scanVisits (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), 2 * k * k

/-- The two dense scans per selection give a cubic bound on the number of visits. This is
not the compilation or instruction-count theorem for a word-RAM program.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§2 and 4.

The bound for the dense matrix strategy is derived here. -/
theorem scanVisits_le (n : ℕ) : scanVisits n ≤ 2 * (n + 1) ^ 3 := by
  unfold scanVisits
  calc
    _ ≤ ∑ _ ∈ range (n + 1), 2 * (n + 1) * (n + 1) := by
      refine sum_le_sum fun k hk => ?_
      have h := (mem_range.mp hk).le
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
      ring

namespace MatrixRAM

open Cslib.Computability.Machines.MECWordRAM (Instruction Configuration step writeWord)

/-- The word-addressed model requires all input matrix addresses to fit. This requirement on
memory is separate from the bound on stored weights; the ABI does not require extra scratch words.

Source: E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §2.1.

Derived here for a row-major matrix. -/
def Addressable (n bits : ℕ) : Prop := n * n ≤ 2 ^ bits

/-- A fixed list of finite-word instructions, with no input oracle. The imported instruction
`input` is excluded; input is already in ordinary memory and registers. There is no instruction
for querying the word size.

Source: E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

Derived here as the memory-only fragment of the existing finite-word RAM. -/
structure Program where
  code : List Instruction
  noOracle : ∀ d field i j, Instruction.input d field i j ∉ code

/-- Initial words for the matrix ABI: register zero is `n`; memory address `i*n+j` contains
entry `(i,j)`. Registers and memory not used by this layout start at zero. This is input encoding,
not a primitive that the program may call.

Source: E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

The matrix ABI is derived here. -/
def initial {n : ℕ} (G : WeightedGraph (Fin n)) (bits : ℕ) : Configuration where
  pc := 0
  registers := writeWord (fun _ => 0) 0 (n % 2 ^ bits)
  memory a := if hi : a / n < n then
    if hj : a % n < n then G.weight ⟨a / n, hi⟩ ⟨a % n, hj⟩ % 2 ^ bits else 0
    else 0
  halted := false

/-- Run the same finite program at the given word size for the given instruction budget.
The step semantics are the existing modulo-word RAM semantics. The ignored input hook is
constant and cannot be used by a `Program`.

Source: E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

Derived here by iterating the existing single-instruction transition. -/
def run {n : ℕ} (P : Program) (G : WeightedGraph (Fin n)) (bits steps : ℕ) : Configuration :=
  (step (2 ^ bits) P.code (fun _ _ _ => 0))^[steps] (initial G bits)

/-- The output vertex set uses a marker for each original vertex in the first `n` memory words.
The program may overwrite its input. Register one supplies the cut value.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§1–2.

The output ABI is derived here. -/
def outputSide (n : ℕ) (c : Configuration) : Finset (Fin n) :=
  univ.filter (fun i => c.memory i.val ≠ 0)

/-- A uniform cubic instruction specification for weighted global minimum cut. The program
comes before the graph and word size; it must halt and return both a value and an attaining
nontrivial set. The input layout needs only addressability and a word holding total weight.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§2–4;
E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

The exact instruction and output contract is derived here. -/
def SolvesWithin (P : Program) (C : ℕ) : Prop :=
  ∀ (n bits : ℕ) (G : WeightedGraph (Fin n)), 2 ≤ n → Addressable n bits →
    totalWeight G < 2 ^ bits →
    ∃ steps ≤ C * (n + 1) ^ 3,
      let out := run P G bits steps
      out.halted = true ∧ IsGlobalMin G (outputSide n out) ∧
        out.registers 1 = cutWeight G (outputSide n out)

/-- The two-vertex base case is a six-instruction program. It reads matrix entry `(0,1)`,
puts it in the result register, and writes the characteristic words of the cut `{0}`.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2.

The fixed instruction sequence for the base case is derived here. -/
def twoVertexProgram : Program where
  code := [.literal 2 1, .load 1 2, .literal 3 0, .store 3 2, .store 2 3, .halt]
  noOracle := by simp

/-- On two vertices the only nontrivial cuts are the two singletons, and their common weight
is the off-diagonal matrix entry.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§1–2.

Derived here for the word-RAM base case. -/
theorem twoVertex_minCut (G : WeightedGraph (Fin 2)) :
    IsGlobalMin G {0} ∧ cutWeight G {0} = G.weight 0 1 := by
  have hcompl : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hcut : cutWeight G {0} = G.weight 0 1 := by simp [cutWeight, hcompl]
  refine ⟨⟨⟨⟨0, by simp⟩, ⟨1, by simp [hcompl]⟩⟩, fun S hs => ?_⟩, hcut⟩
  have hS : ∀ T : Finset (Fin 2), IsCut T → T = {0} ∨ T = {1} := by
    unfold IsCut
    decide
  rcases hS S hs with rfl | rfl
  · exact le_rfl
  · simpa [hcompl] using (cutWeight_compl G {0}).le

/-- The base-case program halts in six instructions and returns the correct value and side
at every width that can hold the input and its total weight. This does not execute the general
multi-phase algorithm.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2;
E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

Derived here by evaluating the six finite-word instructions. -/
theorem run_twoVertexProgram (G : WeightedGraph (Fin 2)) (bits : ℕ)
    (haddr : Addressable 2 bits) (hw : totalWeight G < 2 ^ bits) :
    let c := run twoVertexProgram G bits 6
    c.halted = true ∧ outputSide 2 c = {0} ∧ c.registers 1 = cutWeight G {0} := by
  have hrange : 1 < 2 ^ bits := by
    unfold Addressable at haddr
    omega
  have hcut := (twoVertex_minCut G).2
  have hv : G.weight 0 1 < 2 ^ bits := by
    rw [← hcut]
    exact (cutWeight_le_totalWeight G _).trans_lt hw
  let c := run twoVertexProgram G bits 6
  have hc : c.halted = true ∧ c.memory 0 = 1 ∧ c.memory 1 = 0 ∧
      c.registers 1 = G.weight 0 1 := by
    simp [c, run, Function.iterate_succ_apply', step, twoVertexProgram, writeWord,
      initial, Nat.mod_eq_of_lt hrange, Nat.mod_eq_of_lt hv]
  refine ⟨hc.1, ?_, hc.2.2.2.trans hcut.symm⟩
  ext i
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hi i with rfl | rfl
  · simp [show (run twoVertexProgram G bits 6).memory 0 = 1 from hc.2.1, outputSide]
  · simp [show (run twoVertexProgram G bits 6).memory 1 = 0 from hc.2.2.1, outputSide]

end MatrixRAM
end Cslib.Algorithms.Lean.Graph.StoerWagner
