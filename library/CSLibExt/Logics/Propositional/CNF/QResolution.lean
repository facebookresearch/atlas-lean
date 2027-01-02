/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.TQBFDefs
public import Mathlib.Data.Finset.Prod

/-! # Q-resolution calculi

Prefixes use the ordered variable-list representation of `EvalQBF`; maximal consecutive
runs of the same quantifier give the quantifier blocks. The calculus uses finite sets of
literals, in particular treating duplicates in a matrix clause as one literal.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.QResolution

/-- A closed prenex CNF: distinct bound variables in order and a matrix mentioning only them.
In the prefix, `true` is existential and `false` is universal. -/
structure Formula where
  quantifiers : List (Bool × ℕ)
  matrix : CNF
  distinct : (quantifiers.map Prod.snd).Nodup
  closed : ∀ C ∈ matrix, ∀ l ∈ C, ∃ q : Bool, (q, l.1) ∈ quantifiers

/-- The truth of a closed prenex CNF, evaluated by the existing `EvalQBF`. -/
def Formula.Holds (Φ : Formula) : Prop :=
  MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete.EvalQBF
    Φ.quantifiers Φ.matrix (fun _ ↦ false)

/-- The position of a variable in the ordered prefix (starting at zero). Rules compare positions
only for variables known to be bound by the prefix. -/
def Formula.position (Φ : Formula) (x : ℕ) : ℕ := (Φ.quantifiers.map Prod.snd).idxOf x

/-- An ordinary signed variable or the special merged universal literal `u*`. -/
inductive Literal
  | signed (var : ℕ) (positive : Bool)
  | merged (var : ℕ)
  deriving DecidableEq

/-- The variable named by a signed or merged literal. -/
def Literal.var : Literal → ℕ
  | .signed x _ => x
  | .merged x => x

/-- Whether this is a merged literal. -/
def Literal.isMerged : Literal → Bool
  | .signed _ _ => false
  | .merged _ => true

/-- Clauses in derivations are finite sets of signed or merged literals. -/
abbrev Clause := Finset Literal

/-- The ordinary literals in a matrix clause, forgetting their order and repetitions. -/
def Clause.ofCNF (C : CNFClause) : Clause := (C.map fun l ↦ Literal.signed l.1 l.2).toFinset

/-- A clause contains at most one literal of each variable. An allowed universal tautology is
encoded by a single merged literal, not by both signs. -/
def Clause.Consistent (C : Clause) : Prop :=
  ∀ l ∈ C, ∀ m ∈ C, l.var = m.var → l = m

instance (C : Clause) : Decidable C.Consistent := by
  unfold Clause.Consistent
  infer_instance

/-- The four resolution calculi, distinguished by which pivots and merges are allowed. -/
inductive Calculus
  | qRes
  | quRes
  | ldQRes
  | lquPlusRes
  deriving DecidableEq

/-- Whether a calculus admits universal pivots. -/
def Calculus.allowsUniversalPivot : Calculus → Bool
  | .qRes | .ldQRes => false
  | .quRes | .lquPlusRes => true

/-- Whether a calculus admits long-distance merges. -/
def Calculus.allowsMerge : Calculus → Bool
  | .qRes | .quRes => false
  | .ldQRes | .lquPlusRes => true

/-- Variables that occur in both premise tails with different literals, or with two merged
literals. A merged literal in just one premise tail is carried over without a new merge. -/
def mergeVariables (C D : Clause) : Finset ℕ :=
  ((C ×ˢ D).filter fun p ↦ p.1.var = p.2.var ∧ (p.1 ≠ p.2 ∨ p.1.isMerged = true)).image
    fun p ↦ p.1.var

/-- **Resolution in the four Q-resolution calculi.** Remove opposite ordinary pivot literals
from the two consistent premises and union the tails. Q-Res and LD-Q-Res take an existential
pivot; QU-Res and LQU⁺-Res also take a universal pivot. An overlap of different literals of a
variable, or of two copies of its merged literal, requires a long-distance rule. Such a variable
must be universal and strictly later in the prefix than the pivot, and appears in the conclusion
as one merged literal. Common identical signed literals are kept without that condition. For an
existential pivot the positional condition is the same as the strict block-level condition on a
universal variable; LQU⁺-Res uses individual prefix positions even within a universal block.

Source: [O. Beyersdorff, L. Chew and M. Janota, *Proof Complexity of Resolution-based QBF Calculi*
(STACS 2015, §2 and Fig. 2, pp. 79–80)][beyersdorffChewJanota2015qbf]. -/
def ResolutionStep (k : Calculus) (Φ : Formula) (x : ℕ) (C D R : Clause) : Prop :=
  C.Consistent ∧ D.Consistent ∧ Literal.signed x true ∈ C ∧ Literal.signed x false ∈ D ∧
  ((true, x) ∈ Φ.quantifiers ∨ (k.allowsUniversalPivot = true ∧ (false, x) ∈ Φ.quantifiers)) ∧
  let C' := C.erase (Literal.signed x true)
  let D' := D.erase (Literal.signed x false)
  let M := mergeVariables C' D'
  (∀ u ∈ M, k.allowsMerge = true ∧ (false, u) ∈ Φ.quantifiers ∧ Φ.position x < Φ.position u) ∧
    R = ((C' ∪ D').filter fun l ↦ l.var ∉ M) ∪ M.image Literal.merged

instance (k : Calculus) (Φ : Formula) (x : ℕ) (C D R : Clause) :
    Decidable (ResolutionStep k Φ x C D R) := by
  unfold ResolutionStep
  infer_instance

/-- **Universal reduction.** Delete one universal literal (ordinary or merged) that lies
strictly to the right of every existential variable in the remaining clause. On opposite
quantifier kinds, strict prefix comparison is equivalent to comparing their block levels.
This variant removes one universal at a time, comparing only with existentials; it can produce
intermediate clauses admitted by neither cited rule. With prefix `∃x ∀u ∃y ∀v`, deleting `u`
from `{x, u, v}` leaves `{x, v}`, whereas the last-block rule must remove `v` first and full
reduction removes both.

Source: [O. Beyersdorff and B. Böhm, *Understanding the Relative Strength of QBF CDCL Solvers
and QBF Resolution* (arXiv:2109.04862v5, §2.3, p. 2:11)][beyersdorffBohm2023qbf]. -/
def ReductionStep (Φ : Formula) (C : Clause) (l : Literal) (D : Clause) : Prop :=
  l ∈ C ∧ (false, l.var) ∈ Φ.quantifiers ∧ D = C.erase l ∧
    ∀ m ∈ D, (true, m.var) ∈ Φ.quantifiers → Φ.position m.var < Φ.position l.var

instance (Φ : Formula) (C : Clause) (l : Literal) (D : Clause) :
    Decidable (ReductionStep Φ C l D) := by
  unfold ReductionStep
  infer_instance

/-- **Variants of Q-resolution, QU-resolution, long-distance Q-resolution, and LQU⁺-resolution
with the single-literal `ReductionStep`.**
Derivability from a closed prenex CNF in the chosen calculus is generated by non-tautological
matrix clauses, its resolution rule, and universal reduction. The calculus parameter selects
whether universal pivots, long-distance merges, both, or neither are allowed. The `reduce`
constructor admits the extra intermediate clauses described at `ReductionStep`; equivalence of
refutations is not asserted.

Source: [O. Beyersdorff, L. Chew and M. Janota, *Proof Complexity of Resolution-based QBF Calculi*
(STACS 2015, §2 and Fig. 2, pp. 79–80)][beyersdorffChewJanota2015qbf].
Source: [O. Beyersdorff and B. Böhm, *Understanding the Relative Strength of QBF CDCL Solvers
and QBF Resolution* (arXiv:2109.04862v5, §2.3, p. 2:11)][beyersdorffBohm2023qbf]. -/
inductive Derives (k : Calculus) (Φ : Formula) : Clause → Prop
  | ax {C : CNFClause} : C ∈ Φ.matrix → (Clause.ofCNF C).Consistent →
      Derives k Φ (Clause.ofCNF C)
  | resolve {x : ℕ} {C D R : Clause} : Derives k Φ C → Derives k Φ D →
      ResolutionStep k Φ x C D R → Derives k Φ R
  | reduce {C D : Clause} {l : Literal} : Derives k Φ C → ReductionStep Φ C l D → Derives k Φ D

/-- The formula has a refutation in the indicated calculus when it derives the empty clause. -/
def Refutable (k : Calculus) (Φ : Formula) : Prop := Derives k Φ ∅

end Cslib.Logic.LegacyPL.QResolution
