/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-7.27`), CC BY 4.0.
# Diagonal matrices avoiding proper irreducible subgroups of SL_n(q)

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 7.27 (V. M. Levchuk).

`SL_n(q)` is `Matrix.SpecialLinearGroup (Fin n) F` for a finite field `F` with `q` elements, acting
on `Fⁿ`. A subgroup is irreducible if it leaves no subspace other than `0` and `Fⁿ` invariant, and
block-monomial if it permutes the summands of some decomposition `Fⁿ = V₁ ⊕ ⋯ ⊕ V_k` into `k ≥ 2`
non-zero subspaces. The closing remark on other Chevalley groups is not formalized.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Order.SupIndep
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka7Problem27Wanted

variable {n : ℕ} {F : Type} [Field F]

/-- The subgroup `H` of `SL_n(F)` is irreducible: the only `H`-invariant subspaces of `Fⁿ` are `0`
and `Fⁿ`. -/
def IsIrreducible (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)) : Prop :=
  ∀ W : Submodule F (Fin n → F),
    (∀ h ∈ H, W.map (Matrix.toLin' (h : Matrix (Fin n) (Fin n) F)) ≤ W) → W = ⊥ ∨ W = ⊤

/-- The subgroup `H` of `SL_n(F)` is block-monomial: it permutes the summands of a direct sum
decomposition of `Fⁿ` into at least two non-zero subspaces. -/
def IsBlockMonomial (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)) : Prop :=
  ∃ (k : ℕ) (V : Fin k → Submodule F (Fin n → F)), 2 ≤ k ∧ (∀ i, V i ≠ ⊥) ∧ iSupIndep V ∧
    iSup V = ⊤ ∧
      ∀ h ∈ H, ∀ i, ∃ j, (V i).map (Matrix.toLin' (h : Matrix (Fin n) (Fin n) F)) = V j

/-- Kourovka 7.27: for each `n`, if `q` is sufficiently large then `SL_n(q)` contains a diagonal
matrix that lies in no proper irreducible subgroup of `SL_n(q)` other than block-monomial ones. -/
def conjecture : Prop :=
  ∀ n : ℕ, ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
    ∃ d : Matrix.SpecialLinearGroup (Fin n) F, (d : Matrix (Fin n) (Fin n) F).IsDiag ∧
      ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin n) F), d ∈ H → IsIrreducible H → H ≠ ⊤ →
        IsBlockMonomial H

-- Carried source audit `KOU-7.27` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes, via Fulman-Guralnick density theorems (confirmed by R. Guralnick). Entry
partial_scope only drops the open-ended closing sentence. Kourovka Notebook v50 (2 Nov 2026),
Problem 7.27 marked solved: see note; entry status dated 2026-10-20 cites the v48 (6 Oct)
revision. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November
2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka7Problem27`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka7Problem27Wanted
