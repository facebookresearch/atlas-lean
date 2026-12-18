/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.IncidenceLineMultigraph

open SimpleGraph

variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

-- The multiplicity is exact: the fiber at {e,f} is in bijection with the shared endpoints.
private def sharedEndsEquiv {e f : E} (h : e ≠ f) :
    {i // M.lineMultigraph.ends i = s(e, f)} ≃ {v // M.Inc v e ∧ M.Inc v f} where
  toFun i := ⟨i.val.val.2, by
    apply Sym2.forall_mem_pair.mp
    have hi : i.val.val.1 = s(e, f) := i.property
    intro g hg
    apply i.val.property.2 g
    rw [hi]
    exact hg⟩
  invFun v := ⟨⟨(s(e, f), v.val), fun hd => h (Sym2.mk_isDiag_iff.mp hd),
    Sym2.forall_mem_pair.mpr v.property⟩, rfl⟩
  left_inv i := Subtype.ext (Subtype.ext (Prod.ext i.property.symm rfl))
  right_inv _ := rfl

-- Forgetting the multiplicities recovers the existing simple line graph on the same vertices.
example : M.lineMultigraph.underlying = M.lineGraph := by
  ext e f
  rw [EdgeIndexedMultigraph.underlying_adj, EdgeIndexedMultigraph.lineGraph_adj]
  constructor
  · rintro ⟨i, hi⟩
    have h : e ≠ f := fun h => M.lineMultigraph.loopless i e (h ▸ hi)
    exact ⟨h, ⟨_, (sharedEndsEquiv M h ⟨i, hi⟩).property⟩⟩
  · rintro ⟨h, v, he, hf⟩
    let i := (sharedEndsEquiv M h).symm ⟨v, he, hf⟩
    exact ⟨i.val, i.property⟩

-- Parallel edges have exactly two shared endpoints since loops are excluded.
example {e f : E} (hne : e ≠ f) (hpar : M.ends e = M.ends f) :
    Nat.card {i // M.lineMultigraph.ends i = s(e, f)} = 2 := by
  classical
  rw [Nat.card_congr (sharedEndsEquiv M hne)]
  let p := M.ends e
  have h : ¬p.IsDiag := by
    intro hd
    exact M.loopless e _ (Sym2.diag_diagElem hd).symm
  let equiv : {v // M.Inc v e ∧ M.Inc v f} ≃ ↥p.toFinset :=
    Equiv.subtypeEquivRight fun v => by simp [p, ← hpar, Sym2.mem_toFinset]
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact p.card_toFinset_of_not_isDiag h

-- An edge identity is never joined to itself, even when both endpoints are present.
example (e : E) : IsEmpty {i // M.lineMultigraph.ends i = s(e, e)} :=
  ⟨fun i => M.lineMultigraph.loopless i.val e i.property⟩
