/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DiametersDecompositionHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for SAT reduces to DIAMETERS DECOMPOSITION -/

namespace CSLibExtTest.Complexity.NPComplete.DiametersDecompositionHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec diametersDecompositionDec :=
  satDec_polyManyOneRed_diametersDecomposition

-- Combining membership in NP with the reduction from SAT yields NP-completeness.
example : Cslib.Complexity.NPComplete diametersDecompositionDec :=
  ⟨diametersDecomposition_mem_NP, fun _ hL => by
    obtain ⟨g, hg, h1⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard _ hL
    obtain ⟨f, hf, h2⟩ := satDec_polyManyOneRed_diametersDecomposition
    exact ⟨f ∘ g, hg.comp hf, fun x => (h1 x).trans (h2 (g x))⟩⟩

-- The reduction preserves yes, no, and malformed SAT inputs.
example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    diametersDecompositionDec (f (Cslib.CookLevin.encodeCNF [])) = true ∧
    diametersDecompositionDec (f (Cslib.CookLevin.encodeCNF [[]])) = false ∧
    diametersDecompositionDec (f [true]) = false := by
  classical
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_diametersDecomposition
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hred, Cslib.CookLevin.satDec]
    split_ifs with h
    · rfl
    · exact absurd ⟨[], rfl, fun _ => false, by decide⟩ h
  · rw [← hred, Cslib.CookLevin.satDec]
    split_ifs with h
    · obtain ⟨φ, heq, v, hv⟩ := h
      have hφ : φ = [[]] := Cslib.CookLevin.encodeCNF_injective heq
      subst hφ
      simp at hv
    · rfl
  · rw [← hred, Cslib.CookLevin.satDec]
    split_ifs with h
    · obtain ⟨φ, heq, -⟩ := h
      have hdec := congrArg Cslib.CookLevin.decodeCNF heq
      rw [Cslib.CookLevin.decodeCNF_encodeCNF] at hdec
      have : Cslib.CookLevin.decodeCNF [true] = none := rfl
      rw [this] at hdec
      cases hdec
    · rfl

-- K_5 decomposes into two edge-disjoint 5-cycles, each of diameter 2.
private def k5Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private def c5Adj (a b : Fin 5) : Bool :=
  decide ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val)

private def c5CompAdj (a b : Fin 5) : Bool :=
  decide (a ≠ b) && !c5Adj a b

private theorem k5_wf_edges :
    k5Edges.Nodup ∧ ∀ e ∈ k5Edges, e.1 < 5 ∧ e.2 < 5 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ k5Edges := by
  decide

private theorem c5_props :
    (∀ a b : Fin 5, c5Adj a b = true → c5Adj b a = true) ∧
    (∀ a : Fin 5, c5Adj a a ≠ true) ∧
    (∀ a b : Fin 5, c5CompAdj a b = true → c5CompAdj b a = true) ∧
    (∀ a : Fin 5, c5CompAdj a a ≠ true) ∧
    (∀ a b : Fin 5, (c5Adj a b = true ∨ c5CompAdj a b = true) ↔
      (a ≠ b ∧ ((a.val, b.val) ∈ k5Edges ∨ (b.val, a.val) ∈ k5Edges))) ∧
    (∀ a b : Fin 5, c5Adj a b = true → c5CompAdj a b ≠ true) ∧
    (∀ u v : Fin 5, u = v ∨ c5Adj u v = true ∨ ∃ w : Fin 5, c5Adj u w = true ∧ c5Adj w v = true) ∧
    (∀ u v : Fin 5, u = v ∨ c5CompAdj u v = true ∨
      ∃ w : Fin 5, c5CompAdj u w = true ∧ c5CompAdj w v = true) := by
  decide

example : diametersDecompositionDec (bitEncode ((5, k5Edges, 2) : GraphColoringInstance)) =
    true := by
  classical
  simp only [diametersDecompositionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hwf : WellFormed (5, k5Edges, 2) := ⟨k5_wf_edges, Nat.zero_lt_succ 4, Nat.zero_lt_succ 1⟩
  let F₁ : SimpleGraph (Fin 5) :=
    { Adj := fun a b => c5Adj a b = true
      symm := ⟨fun a b h => c5_props.1 a b h⟩
      loopless := ⟨fun a h => c5_props.2.1 a h⟩ }
  let F₂ : SimpleGraph (Fin 5) :=
    { Adj := fun a b => c5CompAdj a b = true
      symm := ⟨fun a b h => c5_props.2.2.1 a b h⟩
      loopless := ⟨fun a h => c5_props.2.2.2.1 a h⟩ }
  have hsup : F₁ ⊔ F₂ = Graph (5, k5Edges, 2) := by
    ext a b
    exact c5_props.2.2.2.2.1 a b
  have hdisj : Disjoint F₁ F₂ :=
    SimpleGraph.disjoint_left.mpr fun a b h1 h2 => c5_props.2.2.2.2.2.1 a b h1 h2
  have hdiam (H : SimpleGraph (Fin 5))
      (hle : ∀ u v : Fin 5, u = v ∨ H.Adj u v ∨ ∃ w, H.Adj u w ∧ H.Adj w v)
      (hnon : ∃ u v : Fin 5, u ≠ v ∧ ¬ H.Adj u v) : H.ediam = 2 := by
    apply le_antisymm
    · apply SimpleGraph.ediam_le_of_edist_le
      intro u v
      rcases hle u v with rfl | huv | ⟨w, h1, h2⟩
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr huv).le.trans (by decide)
      · calc
          H.edist u v ≤ H.edist u w + H.edist w v := H.edist_triangle
          _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1, SimpleGraph.edist_eq_one_iff_adj.mpr h2]
          _ = 2 := by norm_num
    · obtain ⟨u, v, hne, hna⟩ := hnon
      refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := v))
      have h1 : ¬ H.edist u v ≤ 1 := fun h => (H.edist_le_one_iff_adj_or_eq.mp h).elim hna hne
      exact Order.add_one_le_of_lt (not_le.mp h1)
  have h1 : F₁.ediam = 2 := hdiam F₁ c5_props.2.2.2.2.2.2.1 ⟨0, 2, by decide, by decide⟩
  have h2 : F₂.ediam = 2 := hdiam F₂ c5_props.2.2.2.2.2.2.2 ⟨0, 1, by decide, by decide⟩
  exact ⟨hwf, F₁, F₂, hsup, hdisj, h1.trans h2.symm, by rw [h1]; exact le_rfl⟩

-- K_3 has only 3 edges, so it cannot decompose into two disjoint factors of diameter at most 2.
example : diametersDecompositionDec
    (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 2) : GraphColoringInstance)) = false := by
  classical
  simp only [diametersDecompositionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, F₁, F₂, -, hdisj, heq, hle⟩
  change F₁.ediam ≤ (2 : ℕ∞) at hle
  have hle₂ : F₂.ediam ≤ 2 := heq ▸ hle
  have step (H : SimpleGraph (Fin 3)) (h : H.ediam ≤ 2) (u v : Fin 3) (hne : u ≠ v) :
      H.Adj u v ∨ ∃ w : Fin 3, H.Adj u w ∧ H.Adj w v := by
    by_cases hadj : H.Adj u v
    · exact .inl hadj
    · have hd : H.edist u v ≤ 2 := SimpleGraph.edist_le_ediam.trans h
      have h1 : ¬ H.edist u v ≤ 1 := fun h' => (H.edist_le_one_iff_adj_or_eq.mp h').elim hadj hne
      have h2 : H.edist u v = 2 := le_antisymm hd (Order.add_one_le_of_lt (not_le.mp h1))
      obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.mp h2).2.2
      exact .inr ⟨w, (H.mem_commonNeighbors.mp hw).1, (H.mem_commonNeighbors.mp hw).2.symm⟩
  have hconn (H : SimpleGraph (Fin 3)) (h : H.ediam ≤ 2) :
      (H.Adj 0 1 ∧ H.Adj 0 2) ∨ (H.Adj 0 1 ∧ H.Adj 1 2) ∨ (H.Adj 0 2 ∧ H.Adj 1 2) := by
    rcases step H h 0 1 (by decide) with a01 | ⟨w, hw1, hw2⟩
    · rcases step H h 0 2 (by decide) with a02 | ⟨w, hw1, hw2⟩
      · exact .inl ⟨a01, a02⟩
      · fin_cases w
        · exact absurd hw1 (H.loopless.irrefl _)
        · exact .inr (.inl ⟨a01, hw2⟩)
        · exact absurd hw2 (H.loopless.irrefl _)
    · fin_cases w
      · exact absurd hw1 (H.loopless.irrefl _)
      · exact absurd hw2 (H.loopless.irrefl _)
      · exact .inr (.inr ⟨hw1, hw2.symm⟩)
  have hd (u v : Fin 3) : ¬ (F₁.Adj u v ∧ F₂.Adj u v) :=
    fun h => SimpleGraph.disjoint_left.mp hdisj u v h.1 h.2
  rcases hconn F₁ hle with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases hconn F₂ hle₂ with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩
  · exact hd 0 1 ⟨a, c⟩
  · exact hd 0 1 ⟨a, c⟩
  · exact hd 0 2 ⟨b, c⟩
  · exact hd 0 1 ⟨a, c⟩
  · exact hd 0 1 ⟨a, c⟩
  · exact hd 1 2 ⟨b, d⟩
  · exact hd 0 2 ⟨a, d⟩
  · exact hd 1 2 ⟨b, d⟩
  · exact hd 0 2 ⟨a, c⟩

-- Reversed duplicate edges fail WellFormed.
example : diametersDecompositionDec
    (bitEncode ((5, (1, 0) :: k5Edges, 2) : GraphColoringInstance)) = false := by
  classical
  simp only [diametersDecompositionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (h.1.1.2 (0, 1) (by simp [k5Edges])).2.2.2 (by simp)

end CSLibExtTest.Complexity.NPComplete.DiametersDecompositionHardness
