/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.KernelPerfectOrientation

open SimpleGraph

-- For an explicit ordering of each edge's endpoints, check the property with finite sets.
private def fromEnds {V E : Type*} (a b : E → V) (h : ∀ e, a e ≠ b e) :
    EdgeIndexedMultigraph V E where
  ends e := s(a e, b e)
  loopless e v he := by
    have hv : a e = v ∧ b e = v := by simpa [Sym2.eq_iff] using he
    exact h e (hv.1.trans hv.2.symm)

private def fromEndsTail {V E : Type*} (a b : E → V) (h : ∀ e, a e ≠ b e) (e : E) :
    {v // (fromEnds a b h).Inc v e} := ⟨a e, Sym2.mem_mk_left _ _⟩

private theorem finite_check {V E : Type*} [Fintype V] (a b : E → V) (h : ∀ e, a e ≠ b e) :
    (fromEnds a b h).IsKernelPerfectOrientation (fromEndsTail a b h) ↔
      ∀ S : Finset V, ∃ K : Finset V, K ⊆ S ∧ (∀ e, a e ∈ K → b e ∉ K) ∧
        ∀ v ∈ S, v ∉ K → ∃ e, a e = v ∧ b e ∈ K := by
  classical
  let M := fromEnds a b h
  have head_eq (e : E) : Sym2.Mem.other (fromEndsTail a b h e).property = b e :=
    Sym2.congr_right.mp (Sym2.other_spec (fromEndsTail a b h e).property)
  have indep (K : Set V) : M.underlying.IsIndepSet K ↔ ∀ e, a e ∈ K → b e ∉ K := by
    rw [isIndepSet_iff]
    constructor
    · intro hi e ha hb
      exact hi ha hb (h e) (M.underlying_adj.mpr ⟨e, rfl⟩)
    · intro hi x hx y hy _ hadj
      obtain ⟨e, he⟩ := M.underlying_adj.mp hadj
      change s(a e, b e) = s(x, y) at he
      rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hi e (ha ▸ hx) (hb ▸ hy)
      · exact hi e (ha ▸ hy) (hb ▸ hx)
  constructor
  · intro hp S
    obtain ⟨K, hKS, hi, ha⟩ := hp (S : Set V)
    refine ⟨K.toFinset, by simpa using hKS, by simpa using (indep K).mp hi, ?_⟩
    intro v hv hn
    obtain ⟨e, he, hb⟩ := ha v ⟨hv, fun hk => hn (by simpa using hk)⟩
    exact ⟨e, he, by simpa only [Set.mem_toFinset, ← head_eq] using hb⟩
  · intro hp S
    obtain ⟨K, hKS, hi, ha⟩ := hp S.toFinset
    refine ⟨(K : Set V), by simpa using hKS, (indep _).mpr hi, ?_⟩
    intro v hv
    obtain ⟨e, he, hb⟩ := ha v (by simpa using hv.1) hv.2
    exact ⟨e, he, by simpa only [head_eq, Finset.mem_coe] using hb⟩

-- Three vertices with a cyclic triangle and a second copy of its 0–1 edge.
-- Reversing only that copy changes kernel-perfectness, not the underlying multigraph.
private def tail (reverseCopy : Bool) (e : Fin 4) : Fin 3 :=
  if e = 3 then (if reverseCopy then 1 else 0) else ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩

private def head (reverseCopy : Bool) (e : Fin 4) : Fin 3 :=
  if e = 3 then (if reverseCopy then 0 else 1) else (tail reverseCopy e + 1)

private lemma distinct (rev : Bool) : ∀ e, tail rev e ≠ head rev e := by cases rev <;> decide

example : ∀ e, (fromEnds (tail true) (head true) (distinct true)).ends e =
    (fromEnds (tail false) (head false) (distinct false)).ends e := by decide

example : (fromEnds (tail true) (head true) (distinct true)).IsKernelPerfectOrientation
    (fromEndsTail _ _ _) := (finite_check _ _ _).mpr (by decide)

example : ¬ (fromEnds (tail false) (head false) (distinct false)).IsKernelPerfectOrientation
    (fromEndsTail _ _ _) := (finite_check _ _ _).not.mpr (by decide)

-- A cyclic triangle pointing into a fourth vertex has a kernel (the fourth vertex alone),
-- but the induced triangle has none. A check only on the full vertex set would accept it.
private def coneTail (e : Fin 6) : Fin 4 := ⟨e.val % 3, by omega⟩
private def coneHead (e : Fin 6) : Fin 4 :=
  if e.val < 3 then ⟨(e.val + 1) % 3, by omega⟩ else 3
private lemma cone_distinct : ∀ e, coneTail e ≠ coneHead e := by decide

example : (∀ e, coneTail e ≠ 3) ∧ (∀ v : Fin 4, v ≠ 3 → ∃ e, coneTail e = v ∧ coneHead e = 3) :=
  by decide

example : ¬ (fromEnds coneTail coneHead cone_distinct).IsKernelPerfectOrientation
    (fromEndsTail _ _ _) := (finite_check _ _ _).not.mpr (by decide)
