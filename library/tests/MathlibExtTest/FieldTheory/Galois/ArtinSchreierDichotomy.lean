/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Galois.ArtinSchreierDichotomy

open Polynomial IntermediateField

/-- `X ^ p - X` splits over any field of characteristic `p` (the case `a = 0 = 0 ^ p - 0`). -/
example {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (X ^ p - X - C 0 : K[X]).Splits :=
  (artinSchreier_splits_or_irreducible (L := K) p 0).1 ⟨0, by simp [(Fact.out : p.Prime).ne_zero]⟩

/-- Without a solution of `b ^ p - b = a`, adjoining a root gives a cyclic extension of
degree `p`. -/
example {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (hna : ¬ ∃ b : K, b ^ p - b = a) (α : L) (hα : α ^ p - α - algebraMap K L a = 0) :
    Module.finrank K K⟮α⟯ = p ∧ IsCyclic Gal(K⟮α⟯/K) :=
  have h := ((artinSchreier_splits_or_irreducible (L := L) p a).2 hna).2 α hα
  ⟨h.2.1, h.2.2⟩
