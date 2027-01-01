/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Star.Rat
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Measure-once quantum finite automata with rational entries

A measure-once quantum finite automaton has a unitary matrix for each letter, a row vector of
norm one as its initial configuration and an orthogonal projection onto its accepting subspace.
It reads a word without end-markers, and the value of the word is the probability of accepting
it. Here all entries are rational, so an automaton has a finite description, its code.

## Main declarations

* `MeasureOnceQFA`, `MeasureOnceQFA.value`: the automata and the value of a word.
* `MeasureOnceQFA.value_mem_Icc`: the value lies in `[0, 1]`.
* `MeasureOnceQFA.code`, `MeasureOnceQFA.code_injective`: the finite input that describes an
  automaton, and the fact that it determines the automaton.
-/

@[expose] public section

namespace Cslib.Automata

open scoped Matrix

/-- **Measure-once quantum finite automaton with rational entries.** For natural numbers $k$ and
$n$, an automaton with $n$ states over the alphabet $\{0, \dots, k-1\}$ consists of a unitary
$n \times n$ matrix $X_a$ for each letter $a$, a row vector $s$ of Euclidean norm one (the initial
configuration) and an $n \times n$ matrix $P$ with $P^2 = P$ and $P^* = P$, the orthogonal
projection onto the accepting subspace. All entries are rational, so $X_a$ is unitary when
$X_a X_a^{\mathsf T} = I$, the condition on $P$ is $P^2 = P = P^{\mathsf T}$, and $s$ has norm one
when the sum of the squares of its entries is $1$. The alphabet may be empty; no automaton has
$n = 0$ states, as the empty vector does not have norm one. -/
structure MeasureOnceQFA (k n : ℕ) where
  /-- The unitary matrix applied when a letter is read. -/
  step : Fin k → Matrix.unitaryGroup (Fin n) ℚ
  /-- The initial configuration, a row vector. -/
  initial : Fin n → ℚ
  /-- The projection onto the accepting subspace. -/
  accepting : Matrix (Fin n) (Fin n) ℚ
  /-- The initial configuration has Euclidean norm one. -/
  initial_norm : initial ⬝ᵥ initial = 1
  /-- The accepting matrix is an orthogonal projection. -/
  accepting_projection : IsStarProjection accepting

namespace MeasureOnceQFA

variable {k n : ℕ}

/-- **Value of a word.** Let $A$ be a measure-once quantum finite automaton with rational entries,
with matrix $X_a$ for each letter $a$, initial configuration $s$ and accepting projection $P$. The
value of a word $w = w_1 \cdots w_m$ over its alphabet is the squared Euclidean norm
$\lVert s X_{w_1} \cdots X_{w_m} P \rVert^2$, the probability of accepting $w$. The empty word
has value $\lVert s P \rVert^2$. -/
def value (A : MeasureOnceQFA k n) (w : List (Fin k)) : ℚ :=
  let v := A.initial ᵥ* ((w.map fun a ↦ (A.step a).val).prod * A.accepting)
  v ⬝ᵥ v

/-- **Values are probabilities.** For every measure-once quantum finite automaton $A$ with
rational entries and every word $w$ over its alphabet, the value of $w$ lies in $[0, 1]$. -/
theorem value_mem_Icc (A : MeasureOnceQFA k n) (w : List (Fin k)) :
    A.value w ∈ Set.Icc 0 1 := by
  have hU : (w.map fun a ↦ (A.step a).val).prod ∈ Matrix.unitaryGroup (Fin n) ℚ :=
    list_prod_mem fun M hM ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hM
      exact (A.step a).2
  have hsq (x : Fin n → ℚ) (M : Matrix (Fin n) (Fin n) ℚ) :
      (x ᵥ* M) ⬝ᵥ (x ᵥ* M) = x ⬝ᵥ ((M * star M) *ᵥ x) := by
    rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnonneg (x : Fin n → ℚ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  simp only [value, ← Matrix.vecMul_vecMul]
  generalize (w.map fun a ↦ (A.step a).val).prod = U at hU
  have hu : (A.initial ᵥ* U) ⬝ᵥ (A.initial ᵥ* U) = 1 := by
    rw [hsq, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mulVec, A.initial_norm]
  generalize A.initial ᵥ* U = u at hu
  have hP : star A.accepting = A.accepting := A.accepting_projection.isSelfAdjoint
  have hv : (u ᵥ* A.accepting) ⬝ᵥ (u ᵥ* A.accepting) = u ⬝ᵥ (u ᵥ* A.accepting) := by
    rw [hsq, hP, A.accepting_projection.isIdempotentElem.eq, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  refine ⟨hnonneg _, ?_⟩
  have h := hnonneg (u - u ᵥ* A.accepting)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (u ᵥ* A.accepting) u,
    hv, hu] at h
  linarith

/-- **Codes of automata.** An input that can describe an automaton consists of a list of matrices,
a row vector and a matrix, where a matrix is a list of rows, a row is a list of entries, and an
entry is a pair of an integer and a natural number. -/
abbrev Code : Type := List (List (List (ℤ × ℕ))) × List (ℤ × ℕ) × List (List (ℤ × ℕ))

/-- **Code of an automaton.** The finite input that describes a measure-once quantum finite
automaton with rational entries over the alphabet $\{0, \dots, k-1\}$: the list of the matrices
$X_0, \dots, X_{k-1}$ of its letters, each the list of its rows, then the list of the entries of
its initial configuration, then its accepting projection as the list of its rows. Each entry is
given by its numerator and denominator in lowest terms. -/
def code (A : MeasureOnceQFA k n) : Code :=
  (List.ofFn fun a ↦ List.ofFn fun i ↦ List.ofFn fun j ↦
      (((A.step a).val i j).num, ((A.step a).val i j).den),
    List.ofFn fun i ↦ ((A.initial i).num, (A.initial i).den),
    List.ofFn fun i ↦ List.ofFn fun j ↦ ((A.accepting i j).num, (A.accepting i j).den))

/-- **The code determines the automaton.** Two measure-once quantum finite automata with rational
entries, with any alphabet sizes and numbers of states, that have the same code have the same
alphabet size and number of states, and are equal. -/
theorem code_injective :
    Function.Injective fun A : Σ d : ℕ × ℕ, MeasureOnceQFA d.1 d.2 ↦ A.2.code := by
  rintro ⟨⟨k, n⟩, A⟩ ⟨⟨k', n'⟩, B⟩ h
  have hrat : Function.Injective fun q : ℚ ↦ (q.num, q.den) := fun q r hqr ↦
    Rat.ext (congrArg Prod.fst hqr) (congrArg Prod.snd hqr)
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨hstep, hinitial, haccepting⟩ := h
  obtain rfl : k = k' := by simpa using congrArg List.length hstep
  obtain rfl : n = n' := by simpa using congrArg List.length hinitial
  have hstep' : A.step = B.step := funext fun a ↦ Subtype.ext <| Matrix.ext fun i j ↦
    hrat <| congrFun (List.ofFn_injective (congrFun (List.ofFn_injective
      (congrFun (List.ofFn_injective hstep) a)) i)) j
  have hinitial' : A.initial = B.initial := funext fun i ↦
    hrat <| congrFun (List.ofFn_injective hinitial) i
  have haccepting' : A.accepting = B.accepting := Matrix.ext fun i j ↦
    hrat <| congrFun (List.ofFn_injective (congrFun (List.ofFn_injective haccepting) i)) j
  obtain ⟨X, s, P, _, _⟩ := A
  obtain ⟨X', s', P', _, _⟩ := B
  obtain rfl : X = X' := hstep'
  obtain rfl : s = s' := hinitial'
  obtain rfl : P = P' := haccepting'
  rfl

end MeasureOnceQFA

end Cslib.Automata
