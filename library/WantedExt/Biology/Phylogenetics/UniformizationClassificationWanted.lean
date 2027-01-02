/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UniformizationStability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import MathlibExt.GroupTheory.Perm.FiberSubgroup

/-!
# Uniformization stable models with full permutation symmetry

The classification concerns sets of rate matrices. Dimensions and the action of the symmetric
group refer to real subspaces of matrices, with simultaneous relabelling of rows and columns.
-/

noncomputable section

namespace WantedExt.Biology.Phylogenetics.UniformizationClassification

open WantedExt.Biology.UniformizationStabilityWanted
open Equiv (Perm)
open Module (finrank)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Space (n : ℕ) := Submodule ℝ (Mat n)

variable {n : ℕ}

def generalMarkov (n : ℕ) : Space n where
  carrier := zeroRowSum n
  zero_mem' := by intro i; simp
  add_mem' := by
    intro A B hA hB i
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hA i, hB i, add_zero]
  smul_mem' := by
    intro r A hA i
    simp only [Matrix.smul_apply, ← Finset.smul_sum, hA i, smul_zero]

def ratePart (L : Space n) : Set (Mat n) :=
  (L : Set (Mat n)) ∩ {Q | ProbabilityTheory.IsRateMatrix Q}

def relabel (σ : Perm (Fin n)) (X : Mat n) : Mat n :=
  (σ.permMatrix ℝ).transpose * X * σ.permMatrix ℝ

def Invariant (L : Space n) : Prop :=
  ∀ σ : Perm (Fin n), ∀ X ∈ L, relabel σ X ∈ L

-- Full permutation symmetry for the Jordan algebras of stable linear models.
def invariantJordanAlgebras (n : ℕ) : Set {L : Space n // IsJordanAlgebra n L} :=
  {L | Invariant L.val}

-- The generators J, Rᵢ, Lᵢⱼ and Lσ, respectively. The diagonal case Lᵢᵢ contributes zero.
def constantRate (n : ℕ) : Mat n := Matrix.of (fun _ _ => (n : ℝ)⁻¹) - 1

def columnRate (i : Fin n) : Mat n := Matrix.of (fun _ j => if j = i then 1 else 0) - 1

def elementaryRate (i j : Fin n) : Mat n := Matrix.single i j 1 - Matrix.single i i 1

def permRate (σ : Perm (Fin n)) : Mat n := σ.permMatrix ℝ - 1

def constantInput (n : ℕ) : Space n := Submodule.span ℝ {constantRate n}

def equalInput (n : ℕ) : Space n := Submodule.span ℝ (Set.range columnRate)

def symmetric (n : ℕ) : Space n :=
  Submodule.span ℝ (Set.range fun p : Fin n × Fin n =>
    elementaryRate p.1 p.2 + elementaryRate p.2 p.1)

def doublyStochastic (n : ℕ) : Space n := Submodule.span ℝ (Set.range permRate)

def cyclic : Space 3 :=
  Submodule.span ℝ (Set.range fun σ : alternatingGroup (Fin 3) => permRate σ.val)

def klein : Space 4 :=
  Submodule.span ℝ (Set.range fun σ : alternatingGroup.kleinFour (Fin 4) => permRate σ.val.val)

def standardSpaces (n : ℕ) : Set (Space n) :=
  {constantInput n, equalInput n, symmetric n, equalInput n ⊔ symmetric n,
    doublyStochastic n, generalMarkov n}

def StandardDimensions (n : ℕ) : Prop :=
  finrank ℝ (constantInput n) = 1 ∧ finrank ℝ (equalInput n) = n ∧
  2 * finrank ℝ (symmetric n) = n * (n - 1) ∧
  2 * finrank ℝ ↥(equalInput n ⊔ symmetric n) = (n + 2) * (n - 1) ∧
  finrank ℝ (doublyStochastic n) = (n - 1) ^ 2 ∧ finrank ℝ (generalMarkov n) = n * (n - 1)

-- Real tabloid coordinates: a row assignment records the row of each label. For the shape
-- (n - a - b, a, b) fill the rows in order, starting at label zero. Only partitions occur below.
def specht (n : ℕ) (tail : ℕ × ℕ) : Submodule ℝ ((Fin n → ℕ) → ℝ) := by
  classical
  let m := n - tail.1 - tail.2
  let row := fun i : Fin n => if i.val < m then 0 else if i.val < m + tail.1 then 1 else 2
  let col := fun i : Fin n => if i.val < m then i.val else if i.val < m + tail.1 then
    i.val - m else i.val - (m + tail.1)
  -- All relabellings of the column-alternating sum of the base tabloid.
  exact Submodule.span ℝ (Set.range fun σ : Perm (Fin n) =>
    ∑ τ : Perm.fiberSubgroup col,
      Pi.single (fun i => row ((σ * τ.val)⁻¹ i)) (((Perm.sign τ.val : ℤˣ) : ℤ) : ℝ))

-- A finite direct sum, with the same permutation acting on every summand. At row assignment
-- t the coefficient after relabelling by σ is the old coefficient at t ∘ σ.
def HasSpechtType {k : ℕ} (L : Space n) (tails : Fin k → ℕ × ℕ) : Prop :=
  ∃ e : L ≃ₗ[ℝ] ((i : Fin k) → ↥(specht n (tails i))),
    ∀ (σ : Perm (Fin n)) (X : L), ∃ Y : L, Y.val = relabel σ X.val ∧
      ∀ i t, (e Y i).val t = (e X i).val (t ∘ σ)

/-- Cooper and Sumner state the following classification. For $n>3$ the real zero-row-sum
matrices, under $X \mapsto K_\sigma^T X K_\sigma$, have Specht types $(n)$, twice $(n-1,1)$,
$(n-2,2)$ and $(n-2,1,1)$. The constant-input line spanned by $J=\mathbf 1\mathbf 1^T/n-I$
has type $(n)$. A nonzero invariant subspace gives a nonzero rate matrix exactly when it
contains this line.

A linear model is the intersection of a real subspace of the zero-row-sum matrices with the
rate matrices (nonnegative off the diagonal). It has full symmetry if its real span is invariant,
and is uniformization stable if $e^{tQ}-I$ belongs to it for every member $Q$ and $t\geq0$.
For $n>4$ the nonzero linear models with both properties are exactly the rate parts of:
constant input (Jukes–Cantor), equal input (spanned by the rate matrices with ones off the
diagonal in one column and zeros in the other off-diagonal positions), symmetric (spanned by
$L_{ij}+L_{ji}$ for $L_{ij}=E_{ij}-E_{ii}$), equal input plus symmetric, doubly stochastic
(spanned by $K_\sigma-I$), and the whole zero-row-sum space. Their dimensions are
$1,n,n(n-1)/2,(n+2)(n-1)/2,(n-1)^2,n(n-1)$.

For two states only constant and general Markov occur, with equal input equal to general
Markov. For three and four states the six spaces with the same dimensions are supplemented
by the span of $K_\sigma-I$ over $C_3$ or $V_4$ and its sum with equal input: dimensions
$2,4$ for three states and $3,6$ for four states (K3ST and K3ST+F81).

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan
algebraic structure* (§4, Definitions 4.1–4.2, Theorems 4.4 and 4.15, Lemmas 4.5–4.6 and
4.11–4.14) (not read; unverified)][cooper2021uniformization]. -/
public theorem_wanted classification :
    let models (n : ℕ) := {M : Set (Mat n) | (∃ Q ∈ M, Q ≠ 0) ∧
      ∃ (h : IsLinearMarkovModel n M) (s : IsUniformizationStable n M),
        ⟨Submodule.span ℝ M, (isUniformizationStable_iff_span_isJordanAlgebra n M h).mp s⟩ ∈
          invariantJordanAlgebras n}
    (∀ n : ℕ, 3 < n →
      HasSpechtType (generalMarkov n) ![(0, 0), (1, 0), (1, 0), (2, 0), (1, 1)] ∧
      HasSpechtType (constantInput n) ![(0, 0)] ∧
      ∀ L : Space n, L ≤ generalMarkov n → L ≠ ⊥ → Invariant L →
        ((∃ Q ∈ ratePart L, Q ≠ 0) ↔ constantInput n ≤ L)) ∧
    (∀ n : ℕ, 3 ≤ n → StandardDimensions n) ∧
    (∀ n : ℕ, 4 < n → models n = ratePart '' standardSpaces n) ∧
    models 2 = {ratePart (constantInput 2), ratePart (generalMarkov 2)} ∧
    generalMarkov 2 = equalInput 2 ∧
    models 3 = ratePart '' (standardSpaces 3 ∪ {cyclic, cyclic ⊔ equalInput 3}) ∧
    finrank ℝ cyclic = 2 ∧ finrank ℝ ↥(cyclic ⊔ equalInput 3) = 4 ∧
    models 4 = ratePart '' (standardSpaces 4 ∪ {klein, klein ⊔ equalInput 4}) ∧
    finrank ℝ klein = 3 ∧ finrank ℝ ↥(klein ⊔ equalInput 4) = 6

end WantedExt.Biology.Phylogenetics.UniformizationClassification
