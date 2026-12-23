/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraphHardness
import Mathlib.Data.Fin.Tuple.Sort

/-! # Tests for the SAT reduction to CONNECTED OUTERPLANAR SUBGRAPH -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

/-- The public reduction theorem has the required type. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec connectedOuterplanarSubgraphDec :=
  satDec_polyManyOneRed_connectedOuterplanarSubgraph

/-- The edges of the complete graph on four vertices. -/
private abbrev k4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The complete graph on four vertices has a connected outerplanar subgraph with five edges:
drop the edge `0 - 2`. -/
example : connectedOuterplanarSubgraphDec
    (bitEncode ((4, k4, 5) : ConnectedOuterplanarSubgraphInstance)) = true := by
  have hw : WellFormed (4, k4, 5) := by unfold WellFormed; decide
  let es : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)]
  have h₃ : ∀ v : Fin 4, v ≠ 3 → (edgeGraph 4 es).Adj 3 v := by
    intro v hv
    refine ⟨hv.symm, ?_⟩
    revert v
    decide
  have hf : ConnectedOuterplanarSubgraphFeasible (4, k4, 5) := by
    refine ⟨es, by decide, le_rfl, ?_, fun v => v.1.val,
      fun u v h => Subtype.ext (Fin.ext h), fun _ => 0, ?_⟩
    · refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        ⟨⟨3, 0, h₃ 0 (by decide)⟩, fun v => ?_⟩
      by_cases hv : v.1 = 3
      · exact (show ⟨3, 0, h₃ 0 (by decide)⟩ = v from Subtype.ext hv.symm) ▸ .refl _
      · exact SimpleGraph.Adj.reachable (h₃ v.1 hv)
    · rintro e₁ e₂ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, h⟩
      have h₁ := e₁.2
      have h₂ := e₂.2
      rw [(Sym2.mem_and_mem_iff hvw).mp ⟨hv, hw⟩] at h₁
      rw [(Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩] at h₂
      have h₁ : (v.1.val, w.1.val) ∈ es ∨ (w.1.val, v.1.val) ∈ es := h₁.2
      have h₂ : (x.1.val, y.1.val) ∈ es ∨ (y.1.val, x.1.val) ∈ es := h₂.2
      simp only [es, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h h₁ h₂
      omega
  simp [connectedOuterplanarSubgraphDec, bitDecode_bitEncode, hw, hf]

/-- The complete graph on four vertices is not outerplanar: the edges joining the first to the
third and the second to the fourth vertex on the spine cross. -/
example : WellFormed (4, k4, 6) ∧ connectedOuterplanarSubgraphDec
    (bitEncode ((4, k4, 6) : ConnectedOuterplanarSubgraphInstance)) = false := by
  have hw : WellFormed (4, k4, 6) := by unfold WellFormed; decide
  have hf : ¬ConnectedOuterplanarSubgraphFeasible (4, k4, 6) := by
    rintro ⟨es, hs, hl, -, pos, hpos, col, hcol⟩
    obtain rfl := hs.eq_of_length_le hl
    have hadj : ∀ u v : Fin 4, u ≠ v → (edgeGraph 4 k4).Adj u v := by
      intro u v h
      refine ⟨h, ?_⟩
      revert u v
      decide
    have hv (v : Fin 4) : v ∈ (edgeGraph 4 k4).support :=
      ⟨v + 1, hadj _ _ (by revert v; decide)⟩
    let σ := Tuple.sort fun v => pos ⟨v, hv v⟩
    have hσ : StrictMono fun i => pos ⟨σ i, hv _⟩ :=
      (Tuple.monotone_sort fun v => pos ⟨v, hv v⟩).strictMono_of_injective
        ((hpos.comp fun _ _ h => congrArg Subtype.val h).comp σ.injective)
    have hne {i j : Fin 4} (h : i ≠ j) : σ i ≠ σ j := σ.injective.ne h
    have h₀₂ := hne (show (0 : Fin 4) ≠ 2 by decide)
    have h₁₃ := hne (show (1 : Fin 4) ≠ 3 by decide)
    exact hcol ⟨s(⟨σ 0, hv _⟩, ⟨σ 2, hv _⟩), hadj _ _ h₀₂⟩
      ⟨s(⟨σ 1, hv _⟩, ⟨σ 3, hv _⟩), hadj _ _ h₁₃⟩
      ⟨_, _, _, _, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
        fun h => h₀₂ (congrArg Subtype.val h), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
        fun h => h₁₃ (congrArg Subtype.val h), Or.inl ⟨hσ (by decide), hσ (by decide),
          hσ (by decide)⟩⟩ (Subsingleton.elim _ _)
  exact ⟨hw, by simp [connectedOuterplanarSubgraphDec, bitDecode_bitEncode, hf]⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph
