/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.UnaryClique
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to DEFECTIVE SUPERCONCENTRATOR

Compose the SAT-to-CLIQUE reduction (`Cslib.Complexity.Karp.reduceClique`) with a polynomial-time
map (`convertGraph`) that preserves acceptance on well-formed CLIQUE encodings, as produced by
`reduceClique` (including the fixed no-instance that `reduceClique` emits on malformed SAT inputs).
On arbitrary malformed strings such as `[]`, `convertGraph` does not preserve `cliqueDec`; only the
composition `convertGraph ∘ reduceClique` is a reduction on all bit strings.

For degenerate clique targets (`k = 0`, `k = 1`, or `k > n`), map directly to fixed well-formed
yes- and no-instances `(2, [], [0], [1])` and `(2, [(0, 1)], [0], [1])`. For `2 ≤ k ≤ n`, add one
isolated vertex (`n' = n + 1`), set vertex multiplicity `wV = k.choose 2`, edge multiplicity
`wE = n' - k`, threshold `M = wE * wV`, and bypass size `b = M - 1`. Build a three-layer acyclic
digraph on `N + b + N` vertices, where `N = max (n' * wV) (|es| * wE)`:

- inputs `0, …, N - 1`, consisting of `wV` copies of each vertex in `0, …, n' - 1` followed by
  dummy inputs;
- bypass vertices `N, …, N + b - 1`, with all arcs from inputs to bypass vertices and from bypass
  vertices to outputs;
- outputs `N + b, …, N + b + N - 1`, consisting of `wE` copies of each edge of `es` followed by
  dummy outputs;
- direct arcs from input `x` to output `N + b + y` whenever `x` or `y` is a dummy vertex, or
  the vertex represented by `x` is an endpoint of the edge represented by `y`.

If the input graph has a `k`-clique `U`, taking all `wV` copies of the `n' - k` vertices outside
`U` and all `wE` copies of `k.choose 2` edges inside `U` gives `M` inputs and `M` outputs with no
direct arcs between them, so at most `b = M - 1` vertex-disjoint paths can join them. Conversely,
if the digraph is not a superconcentrator, Hall's marriage theorem applied to the union of direct
neighbors in `T` and the `b` bypass vertices yields subsets `A ⊆ I` and `B' ⊆ O` of size at least
`M` with no direct arcs between them; dummy vertices are excluded, so `A` omits at most `k`
vertices of `0, …, n' - 1` while `B'` selects at least `k.choose 2` edges whose endpoints all lie
in those omitted vertices, forcing a `k`-clique via `DensestKSubgraphFeasible`.

The polynomial-time map uses the shared unary arithmetic and range-concatenation helpers of
`Cslib.Complexity.DensestKSubgraph.Internal.UnaryClique` (built on
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyRange` and `Cslib.Complexity.Karp.UnaryGraph`)
and the CLIQUE edge extraction `Cslib.Complexity.Karp.UnaryGraph.polySourceEdges`.

The reduction and proof are derived here.

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(1) (1985),
  145-159, doi:10.1016/0196-6774(85)90025-2, problem DEFECTIVE SUPERCONCENTRATOR (not read;
  unverified).
- M. Blum, R. M. Karp, O. Vornberger, C. H. Papadimitriou and M. Yannakakis, "The complexity of
  testing whether a graph is a superconcentrator", Information Processing Letters 13(4-5) (1981),
  164-167, doi:10.1016/0020-0190(81)90050-8 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction UnaryClique
open DensestKSubgraph (DensestKSubgraphFeasible)
open Cslib.Complexity.Karp.UnaryGraph (sourceEdges polySourceEdges)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open DirectedTwoDisjointConnectingPaths (IsDirectedPath)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ### Fixed degenerate instances -/

private def yesInst : DefectiveSuperconcentratorInstance := (2, [], [0], [1])
private def noInst : DefectiveSuperconcentratorInstance := (2, [(0, 1)], [0], [1])

private theorem acyclic_of_lt (A : Edges) (h : ∀ e ∈ A, e.1 < e.2) (v : ℕ) :
    ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v := by
  intro hv
  have hlt : ∀ {u w}, Relation.TransGen (fun u w => (u, w) ∈ A) u w → u < w := fun h' =>
    h'.trans_induction_on (fun huw => h _ huw) (fun _ _ => lt_trans)
  exact lt_irrefl v (hlt hv)

private theorem yesInst_dec : defectiveSuperconcentratorDec (bitEncode yesInst) = true := by
  have hwf : WellFormed yesInst :=
    ⟨by decide, acyclic_of_lt _ (by decide), by decide, by decide, by decide, by decide,
      List.disjoint_left.mpr (by decide), rfl⟩
  have hfeas : DefectiveSuperconcentratorFeasible yesInst := by
    intro hsc
    obtain ⟨P, hP, -⟩ := hsc {0} {1} (by decide) (by decide) rfl
    obtain ⟨s, hs, t, ht, hp⟩ := hP ⟨0, by decide⟩
    have hs0 : s = 0 := Finset.mem_singleton.mp hs
    have ht1 : t = 1 := Finset.mem_singleton.mp ht
    match hEq : P ⟨0, by decide⟩, hp with
    | [], ⟨hh, _, _, _⟩ => cases hh
    | [a], ⟨hh, hl, _, _⟩ =>
      have ha0 : a = 0 := by simpa [hs0] using hh
      have ha1 : a = 1 := by simpa [ht1] using hl
      omega
    | _ :: _ :: _, ⟨_, _, _, hc⟩ => exact List.not_mem_nil (List.isChain_cons_cons.mp hc).1
  simp [defectiveSuperconcentratorDec, bitDecode_bitEncode, hwf, hfeas]

private theorem noInst_dec : defectiveSuperconcentratorDec (bitEncode noInst) = false := by
  have hsc : IsSuperconcentrator noInst := by
    intro S T hS hT hcard
    by_cases hE : S = ∅
    · subst hE
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    · have hS0 : S = {0} :=
        (Finset.subset_singleton_iff.mp (by simpa [noInst] using hS)).resolve_left hE
      have hTne : T ≠ ∅ := by
        intro hT0; rw [hS0, hT0] at hcard; simp at hcard
      have hT1 : T = {1} :=
        (Finset.subset_singleton_iff.mp (by simpa [noInst] using hT)).resolve_left hTne
      subst hS0 hT1
      refine ⟨fun _ => [0, 1],
        fun _ => ⟨0, Finset.mem_singleton_self 0, 1, Finset.mem_singleton_self 1,
          rfl, rfl, by dsimp only; decide, by simp [noInst]⟩,
        fun j k hjk => ?_⟩
      have hj : j.1 < 1 := by simpa using j.2
      have hk : k.1 < 1 := by simpa using k.2
      exact absurd (Fin.ext (by omega)) hjk
  simp [defectiveSuperconcentratorDec, bitDecode_bitEncode, DefectiveSuperconcentratorFeasible, hsc]

/-! ### Three-layer digraph construction -/

private def wV (k : ℕ) : ℕ := k.choose 2
private def wE (n k : ℕ) : ℕ := n + 1 - k
private def thr (n k : ℕ) : ℕ := wE n k * wV k
private def bypass (n k : ℕ) : ℕ := thr n k - 1
private def leftReal (n k : ℕ) : ℕ := (n + 1) * wV k
private def rightReal (n k m : ℕ) : ℕ := m * wE n k
private def sideSize (n k m : ℕ) : ℕ := max (leftReal n k) (rightReal n k m)

private def arcsIB (N b : ℕ) : Edges :=
  (List.range N).flatMap fun x => (List.range b).map fun j => (x, N + j)

private def arcsBO (N b : ℕ) : Edges :=
  (List.range b).flatMap fun j => (List.range N).map fun y => (N + j, N + b + y)

private def arcsReal (n k : ℕ) (es : Edges) : Edges :=
  let wv := wV k
  let we := wE n k
  let N := sideSize n k es.length
  let b := bypass n k
  (List.range (n + 1)).flatMap fun v =>
    (List.range wv).flatMap fun i =>
      (List.range es.length).flatMap fun idx =>
        (List.range we).flatMap fun j =>
          let e := es.getD idx (0, 0)
          if v = e.1 ∨ v = e.2 then [(v * wv + i, N + b + (idx * we + j))] else []

private def arcsDummy (l0 r0 N b : ℕ) : Edges :=
  (List.range N).flatMap fun x =>
    (List.range N).flatMap fun y =>
      if l0 ≤ x ∨ r0 ≤ y then [(x, N + b + y)] else []

private def arcs (n k : ℕ) (es : Edges) : Edges :=
  let N := sideSize n k es.length
  let b := bypass n k
  arcsIB N b ++ arcsBO N b ++ arcsReal n k es ++
    arcsDummy (leftReal n k) (rightReal n k es.length) N b

private def target (n k : ℕ) (es : Edges) : DefectiveSuperconcentratorInstance :=
  let N := sideSize n k es.length
  let b := bypass n k
  (N + b + N, arcs n k es, List.range N, (List.range N).map (· + (N + b)))

private theorem mem_arcsIB {N b u w : ℕ} :
    (u, w) ∈ arcsIB N b ↔ u < N ∧ N ≤ w ∧ w < N + b := by
  simp only [arcsIB, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, j, hj, rfl, rfl⟩; omega
  · rintro ⟨hu, hw₁, hw₂⟩; exact ⟨u, hu, w - N, by omega, rfl, by omega⟩

private theorem mem_arcsBO {N b u w : ℕ} :
    (u, w) ∈ arcsBO N b ↔ N ≤ u ∧ u < N + b ∧ N + b ≤ w ∧ w < N + b + N := by
  simp only [arcsBO, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, y, hy, rfl, rfl⟩; omega
  · rintro ⟨hu₁, hu₂, hw₁, hw₂⟩
    exact ⟨u - N, by omega, w - (N + b), by omega, by omega, by omega⟩

private theorem mem_arcsReal {n k u w : ℕ} {es : Edges} :
    (u, w) ∈ arcsReal n k es ↔
      ∃ v < n + 1, ∃ i < wV k, ∃ idx < es.length, ∃ j < wE n k,
        u = v * wV k + i ∧ w = sideSize n k es.length + bypass n k + (idx * wE n k + j) ∧
        (v = (es.getD idx (0, 0)).1 ∨ v = (es.getD idx (0, 0)).2) := by
  simp only [arcsReal, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨v, hv, i, hi, idx, hidx, j, hj, h⟩
    split_ifs at h with hve
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨v, hv, i, hi, idx, hidx, j, hj, h.1, h.2, hve⟩
    · simp at h
  · rintro ⟨v, hv, i, hi, idx, hidx, j, hj, rfl, rfl, hve⟩
    refine ⟨v, hv, i, hi, idx, hidx, j, hj, ?_⟩
    rw [ite_eq_left hve]
    simp

private theorem mem_arcsDummy {l0 r0 N b u w : ℕ} :
    (u, w) ∈ arcsDummy l0 r0 N b ↔
      u < N ∧ N + b ≤ w ∧ w < N + b + N ∧ (l0 ≤ u ∨ r0 ≤ w - (N + b)) := by
  simp only [arcsDummy, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    split_ifs at h with hd
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hx, by omega, by omega, by simpa using hd⟩
    · simp at h
  · rintro ⟨hu, hw₁, hw₂, hd⟩
    exact ⟨u, hu, w - (N + b), by omega, by simp [hd, Nat.add_sub_cancel' hw₁]⟩

private theorem arcs_bounds {n k : ℕ} {es : Edges} {e : ℕ × ℕ} (he : e ∈ arcs n k es) :
    e.1 < e.2 ∧ e.2 < sideSize n k es.length + bypass n k + sideSize n k es.length ∧
      e.1 < sideSize n k es.length + bypass n k := by
  rcases e with ⟨u, w⟩
  unfold arcs at he
  simp only [List.mem_append] at he
  rcases he with ((h | h) | h) | h
  · obtain ⟨hu, hw₁, hw₂⟩ := mem_arcsIB.mp h; omega
  · obtain ⟨hu₁, hu₂, hw₁, hw₂⟩ := mem_arcsBO.mp h; omega
  · obtain ⟨v, hv, i, hi, idx, hidx, j, hj, rfl, rfl, -⟩ := mem_arcsReal.mp h
    have h1 : v * wV k + i < sideSize n k es.length := by
      have hlt : v * wV k + i < (n + 1) * wV k := by
        simpa [Nat.mul_comm, Nat.add_comm] using (finProdFinEquiv (⟨v, hv⟩, ⟨i, hi⟩)).isLt
      exact hlt.trans_le (le_max_left _ _)
    have h2 : idx * wE n k + j < sideSize n k es.length := by
      have hlt : idx * wE n k + j < es.length * wE n k := by
        simpa [Nat.mul_comm, Nat.add_comm] using (finProdFinEquiv (⟨idx, hidx⟩, ⟨j, hj⟩)).isLt
      exact hlt.trans_le (le_max_right _ _)
    omega
  · obtain ⟨hu, hw₁, hw₂, -⟩ := mem_arcsDummy.mp h; omega

private theorem nodup_arcsIB (N b : ℕ) : (arcsIB N b).Nodup := by
  refine List.nodup_flatMap.mpr
    ⟨fun x _ => List.nodup_range.map (fun _ _ h => Nat.add_left_cancel (Prod.mk.inj h).2), ?_⟩
  apply List.nodup_range.imp_of_mem
  intro x y _ _ hne e hx hy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, h⟩ := hy
  exact hne (Prod.mk.inj h).1.symm

private theorem nodup_arcsBO (N b : ℕ) : (arcsBO N b).Nodup := by
  refine List.nodup_flatMap.mpr
    ⟨fun j _ => List.nodup_range.map (fun _ _ h => Nat.add_left_cancel (Prod.mk.inj h).2), ?_⟩
  apply List.nodup_range.imp_of_mem
  intro j₁ j₂ _ _ hne e h₁ h₂
  simp only [List.mem_map] at h₁ h₂
  obtain ⟨_, _, rfl⟩ := h₁
  obtain ⟨_, _, h⟩ := h₂
  have := (Prod.mk.inj h).1
  omega

private theorem nodup_arcsReal (n k : ℕ) (es : Edges) : (arcsReal n k es).Nodup := by
  unfold arcsReal
  dsimp only
  refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun idx _ => ?_, ?_⟩
      · refine List.nodup_flatMap.mpr ⟨fun j _ => by split_ifs <;> simp, ?_⟩
        apply List.nodup_range.imp_of_mem
        intro j₁ j₂ _ _ hne e h₁ h₂
        split_ifs at h₁ <;> split_ifs at h₂ <;>
          simp only [List.mem_singleton, List.not_mem_nil] at h₁ h₂
        rw [h₁] at h₂
        have := (Prod.mk.inj h₂).2
        omega
      · apply List.nodup_range.imp_of_mem
        intro idx₁ idx₂ _ _ hne e h₁ h₂
        simp only [List.mem_flatMap, List.mem_range] at h₁ h₂
        obtain ⟨j₁, hj₁, h₁⟩ := h₁
        obtain ⟨j₂, hj₂, h₂⟩ := h₂
        split_ifs at h₁ <;> split_ifs at h₂ <;>
          simp only [List.mem_singleton, List.not_mem_nil] at h₁ h₂
        rw [h₁] at h₂
        have hw : idx₁ * wE n k + j₁ = idx₂ * wE n k + j₂ := by
          have := (Prod.mk.inj h₂).2; omega
        have hq := congrArg (· / wE n k) hw
        have h1 : (idx₁ * wE n k + j₁) / wE n k = idx₁ := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj₁, Nat.add_zero]
        have h2 : (idx₂ * wE n k + j₂) / wE n k = idx₂ := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj₂, Nat.add_zero]
        rw [h1, h2] at hq
        exact hne hq
    · apply List.nodup_range.imp_of_mem
      intro i₁ i₂ _ _ hne e h₁ h₂
      simp only [List.mem_flatMap, List.mem_range] at h₁ h₂
      obtain ⟨_, _, _, _, h₁⟩ := h₁
      obtain ⟨_, _, _, _, h₂⟩ := h₂
      split_ifs at h₁ <;> split_ifs at h₂ <;>
        simp only [List.mem_singleton, List.not_mem_nil] at h₁ h₂
      rw [h₁] at h₂
      have := (Prod.mk.inj h₂).1
      omega
  · apply List.nodup_range.imp_of_mem
    intro v₁ v₂ _ _ hne e h₁ h₂
    simp only [List.mem_flatMap, List.mem_range] at h₁ h₂
    obtain ⟨i₁, hi₁, _, _, _, _, h₁⟩ := h₁
    obtain ⟨i₂, hi₂, _, _, _, _, h₂⟩ := h₂
    split_ifs at h₁ <;> split_ifs at h₂ <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h₁ h₂
    rw [h₁] at h₂
    have hu : v₁ * wV k + i₁ = v₂ * wV k + i₂ := (Prod.mk.inj h₂).1
    have hq := congrArg (· / wV k) hu
    have h1 : (v₁ * wV k + i₁) / wV k = v₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₁, Nat.add_zero]
    have h2 : (v₂ * wV k + i₂) / wV k = v₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₂, Nat.add_zero]
    rw [h1, h2] at hq
    exact hne hq

private theorem nodup_arcsDummy (l0 r0 N b : ℕ) : (arcsDummy l0 r0 N b).Nodup := by
  unfold arcsDummy
  refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun y _ => by split_ifs <;> simp, ?_⟩
    apply List.nodup_range.imp_of_mem
    intro y₁ y₂ _ _ hne e h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ <;> split_ifs at h₂ <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h₁ h₂
    rw [h₁] at h₂
    have := (Prod.mk.inj h₂).2
    omega
  · apply List.nodup_range.imp_of_mem
    intro x₁ x₂ _ _ hne e h₁ h₂
    simp only [List.mem_flatMap, List.mem_range] at h₁ h₂
    obtain ⟨_, _, h₁⟩ := h₁
    obtain ⟨_, _, h₂⟩ := h₂
    split_ifs at h₁ <;> split_ifs at h₂ <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h₁ h₂
    rw [h₁] at h₂
    exact hne (Prod.mk.inj h₂).1

private theorem target_wellFormed (n k : ℕ) (es : Edges) : WellFormed (target n k es) := by
  let N := sideSize n k es.length
  let b := bypass n k
  have hnd : (arcs n k es).Nodup := by
    unfold arcs
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨nodup_arcsIB N b, nodup_arcsBO N b, ?_⟩, nodup_arcsReal n k es, ?_⟩,
      nodup_arcsDummy (leftReal n k) (rightReal n k es.length) N b, ?_⟩
    · rintro ⟨u, w⟩ h₁ ⟨u', w'⟩ h₂ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have := mem_arcsIB.mp h₁; have := mem_arcsBO.mp h₂; omega
    · rintro ⟨u, w⟩ h₁ ⟨u', w'⟩ h₂ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      obtain ⟨v, hv, i, hi, idx, hidx, j, hj, rfl, rfl, -⟩ := mem_arcsReal.mp h₂
      rcases List.mem_append.mp h₁ with h₁ | h₁
      · have := mem_arcsIB.mp h₁; omega
      · have := mem_arcsBO.mp h₁
        have hlt : v * wV k + i < N := by
          have h0 : v * wV k + i < (n + 1) * wV k := by
            simpa [Nat.mul_comm, Nat.add_comm] using (finProdFinEquiv (⟨v, hv⟩, ⟨i, hi⟩)).isLt
          exact h0.trans_le (le_max_left _ _)
        omega
    · rintro ⟨u, w⟩ h₁ ⟨u', w'⟩ h₂ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      obtain ⟨hu, hw₁, hw₂, hd⟩ := mem_arcsDummy.mp h₂
      rcases List.mem_append.mp h₁ with h₁ | h₁
      · rcases List.mem_append.mp h₁ with h₁ | h₁
        · have := mem_arcsIB.mp h₁; omega
        · have := mem_arcsBO.mp h₁; omega
      · obtain ⟨v, hv, i, hi, idx, hidx, j, hj, rfl, rfl, -⟩ := mem_arcsReal.mp h₁
        have h1 : v * wV k + i < leftReal n k := by
          simpa [leftReal, Nat.mul_comm, Nat.add_comm] using
            (finProdFinEquiv (⟨v, hv⟩, ⟨i, hi⟩)).isLt
        have h2 : idx * wE n k + j < rightReal n k es.length := by
          simpa [rightReal, Nat.mul_comm, Nat.add_comm] using
            (finProdFinEquiv (⟨idx, hidx⟩, ⟨j, hj⟩)).isLt
        change leftReal n k ≤ v * wV k + i ∨
          rightReal n k es.length ≤ N + b + (idx * wE n k + j) - (N + b) at hd
        omega
  refine ⟨⟨hnd, fun e he => ?_⟩, acyclic_of_lt _ (fun e he => (arcs_bounds he).1),
    List.nodup_range, List.nodup_range.map (fun _ _ h => by omega), ?_, ?_, ?_, by simp [target]⟩
  · have hb := arcs_bounds he
    exact ⟨hb.1.trans hb.2.1, hb.2.1, hb.1.ne⟩
  · intro v hv
    dsimp only [target] at hv ⊢
    simp only [List.mem_range] at hv
    omega
  · intro v hv
    dsimp only [target] at hv ⊢
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    omega
  · refine List.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    simp only [target, List.mem_range, List.mem_map] at hv₁ hv₂
    obtain ⟨y, _, rfl⟩ := hv₂
    omega

/-! ### Combinatorial equivalence between CLIQUE and DEFECTIVE SUPERCONCENTRATOR -/

private theorem choose_two_lt {a k : ℕ} (hk : 2 ≤ k) (h : a < k) : a.choose 2 < k.choose 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hsucc : (m + 1).choose 2 = m.choose 2 + m := by
      simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ m 1
    rw [hsucc]
    by_cases hm : a = m
    · subst hm; omega
    · by_cases hm2 : 2 ≤ m
      · have h1 : a.choose 2 < m.choose 2 := ih hm2 (by omega)
        omega
      · have ha0 : a = 0 := by omega
        subst ha0
        simp only [Nat.choose_zero_succ]
        omega

private theorem path_uses_bypass_or_direct {n k s t : ℕ} {es : Edges} {p : List ℕ}
    (hs : s < sideSize n k es.length)
    (ht : sideSize n k es.length + bypass n k ≤ t)
    (hp : IsDirectedPath (arcs n k es) s t p) :
    (s, t) ∈ arcs n k es ∨
      ∃ m ∈ p, sideSize n k es.length ≤ m ∧ m < sideSize n k es.length + bypass n k := by
  obtain ⟨hh, hl, -, hc⟩ := hp
  rcases p with _ | ⟨a, _ | ⟨m, rest⟩⟩
  · simp at hh
  · simp at hh hl; omega
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    have hsm : (s, m) ∈ arcs n k es := (List.isChain_cons_cons.mp hc).1
    by_cases hm : sideSize n k es.length + bypass n k ≤ m
    · rcases rest with _ | ⟨z, rest'⟩
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact Or.inl hsm
      · have hmz : (m, z) ∈ arcs n k es :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
        have := (arcs_bounds hmz).2.2
        omega
    · refine Or.inr ⟨m, by simp, ?_, by omega⟩
      unfold arcs at hsm
      simp only [List.mem_append] at hsm
      rcases hsm with ((h | h) | h) | h
      · exact (mem_arcsIB.mp h).2.1
      · have := mem_arcsBO.mp h; omega
      · obtain ⟨_, _, _, _, _, _, _, _, _, hw, -⟩ := mem_arcsReal.mp h; omega
      · have := mem_arcsDummy.mp h; omega

private theorem defective_of_dense {n k : ℕ} {es : Edges} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hnd : es.Nodup) (hfeas : DensestKSubgraphFeasible (n, es, k, k.choose 2)) :
    DefectiveSuperconcentratorFeasible (target n k es) := by
  obtain ⟨U, hUn, hUc, fs, hsub, hflen, hfU⟩ := hfeas
  let wv := wV k
  let we := wE n k
  let M := thr n k
  let b := bypass n k
  let N := sideSize n k es.length
  have hwv : 0 < wv := Nat.choose_pos hk
  have hwe : 0 < we := by unfold we wE; omega
  have hM : 0 < M := Nat.mul_pos hwe hwv
  let V_A := Finset.range (n + 1) \ U
  have hUsub : U ⊆ Finset.range (n + 1) :=
    fun v hv => Finset.mem_range.mpr (by have := hUn v hv; omega)
  have hVA_card : V_A.card = we := by
    rw [Finset.card_sdiff_of_subset hUsub, Finset.card_range, hUc]; rfl
  let S := V_A.biUnion fun v => (Finset.range wv).image fun i => v * wv + i
  have hS_card : S.card = M := by
    rw [Finset.card_biUnion]
    · have hrow : ∀ v ∈ V_A, ((Finset.range wv).image fun i => v * wv + i).card = wv :=
        fun v _ => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hVA_card]
      rfl
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp h₂
      have hq := congrArg (· / wv) heq
      have h1 : (v₁ * wv + i₁) / wv = v₁ := by
        rw [Nat.mul_comm, Nat.mul_add_div hwv, Nat.div_eq_of_lt (Finset.mem_range.mp hi₁),
          Nat.add_zero]
      have h2 : (v₂ * wv + i₂) / wv = v₂ := by
        rw [Nat.mul_comm, Nat.mul_add_div hwv, Nat.div_eq_of_lt (Finset.mem_range.mp hi₂),
          Nat.add_zero]
      rw [h1, h2] at hq
      exact hne hq.symm
  have hS_sub : S ⊆ (List.range N).toFinset := by
    intro x hx
    obtain ⟨v, hv, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    rw [List.mem_toFinset, List.mem_range]
    have hlt : v * wv + i < (n + 1) * wv := by
      simpa [Nat.mul_comm, Nat.add_comm] using
        (finProdFinEquiv (⟨v, Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1⟩,
          ⟨i, Finset.mem_range.mp hi⟩)).isLt
    exact hlt.trans_le (le_max_left _ _)
  let E_idx := (Finset.range es.length).filter fun idx =>
    (es.getD idx (0, 0)).1 ∈ U ∧ (es.getD idx (0, 0)).2 ∈ U
  have hE_card : wv ≤ E_idx.card := by
    have hcov : fs.toFinset ⊆ E_idx.image fun idx => es.getD idx (0, 0) := by
      intro e he
      have hef : e ∈ fs := List.mem_toFinset.mp he
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hsub.subset hef)
      have hgd : es.getD idx (0, 0) = e := by rw [List.getD_eq_getElem _ _ hidx, hget]
      refine Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hidx, ?_⟩, hgd⟩
      rw [hgd]
      exact hfU e hef
    calc wv ≤ fs.length := hflen
      _ = fs.toFinset.card := (List.toFinset_card_of_nodup (hnd.sublist hsub)).symm
      _ ≤ (E_idx.image fun idx => es.getD idx (0, 0)).card := Finset.card_le_card hcov
      _ ≤ E_idx.card := Finset.card_image_le
  obtain ⟨E₀, hE₀sub, hE₀card⟩ := Finset.exists_subset_card_eq hE_card
  let T := E₀.biUnion fun idx => (Finset.range we).image fun j => N + b + (idx * we + j)
  have hT_card : T.card = M := by
    rw [Finset.card_biUnion]
    · have hrow : ∀ idx ∈ E₀,
          ((Finset.range we).image fun j => N + b + (idx * we + j)).card = we := fun idx _ => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hE₀card, Nat.mul_comm]
      rfl
    · intro idx₁ _ idx₂ _ hne
      refine Finset.disjoint_left.mpr fun y h₁ h₂ => ?_
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp h₂
      have hw : idx₁ * we + j₁ = idx₂ * we + j₂ := by omega
      have hq := congrArg (· / we) hw
      have h1 : (idx₁ * we + j₁) / we = idx₁ := by
        rw [Nat.mul_comm, Nat.mul_add_div hwe, Nat.div_eq_of_lt (Finset.mem_range.mp hj₁),
          Nat.add_zero]
      have h2 : (idx₂ * we + j₂) / we = idx₂ := by
        rw [Nat.mul_comm, Nat.mul_add_div hwe, Nat.div_eq_of_lt (Finset.mem_range.mp hj₂),
          Nat.add_zero]
      rw [h1, h2] at hq
      exact hne hq
  have hT_sub : T ⊆ ((List.range N).map (· + (N + b))).toFinset := by
    intro y hy
    obtain ⟨idx, hidx, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy'
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨idx * we + j, List.mem_range.mpr ?_, by omega⟩
    have hlt : idx * we + j < es.length * we := by
      simpa [Nat.mul_comm, Nat.add_comm] using
        (finProdFinEquiv (⟨idx, Finset.mem_range.mp (Finset.mem_filter.mp (hE₀sub hidx)).1⟩,
          ⟨j, Finset.mem_range.mp hj⟩)).isLt
    exact hlt.trans_le (le_max_right _ _)
  have hno_direct : ∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ arcs n k es := by
    intro s hs t ht hst
    obtain ⟨v, hv, hs'⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨idx, hidx, ht'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
    have hv_lt : v < n + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
    have hv_notU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    have hidx_lt : idx < es.length := Finset.mem_range.mp (Finset.mem_filter.mp (hE₀sub hidx)).1
    have hidx_U := (Finset.mem_filter.mp (hE₀sub hidx)).2
    have hs_lt : v * wv + i < leftReal n k := by
      simpa [leftReal, wv, Nat.mul_comm, Nat.add_comm] using
        (finProdFinEquiv (⟨v, hv_lt⟩, ⟨i, Finset.mem_range.mp hi⟩)).isLt
    have ht_lt : idx * we + j < rightReal n k es.length := by
      simpa [rightReal, we, Nat.mul_comm, Nat.add_comm] using
        (finProdFinEquiv (⟨idx, hidx_lt⟩, ⟨j, Finset.mem_range.mp hj⟩)).isLt
    unfold arcs at hst
    simp only [List.mem_append] at hst
    rcases hst with ((h | h) | h) | h
    · have := mem_arcsIB.mp h; omega
    · have := mem_arcsBO.mp h
      have : v * wv + i < N := hs_lt.trans_le (le_max_left _ _)
      omega
    · obtain ⟨v', _, i', hi', idx', _, j', hj', huv, htw, hve⟩ := mem_arcsReal.mp h
      have hv_eq : v = v' := by
        have hq := congrArg (· / wv) huv
        have h1 : (v * wv + i) / wv = v := by
          rw [Nat.mul_comm, Nat.mul_add_div hwv, Nat.div_eq_of_lt (Finset.mem_range.mp hi),
            Nat.add_zero]
        have h2 : (v' * wv + i') / wv = v' := by
          rw [Nat.mul_comm, Nat.mul_add_div hwv, Nat.div_eq_of_lt hi', Nat.add_zero]
        rw [h1, h2] at hq
        exact hq
      have hidx_eq : idx = idx' := by
        have hw : idx * we + j = idx' * we + j' := by
          dsimp only [N, b, we] at htw ⊢; omega
        have hq := congrArg (· / we) hw
        have h1 : (idx * we + j) / we = idx := by
          rw [Nat.mul_comm, Nat.mul_add_div hwe, Nat.div_eq_of_lt (Finset.mem_range.mp hj),
            Nat.add_zero]
        have h2 : (idx' * we + j') / we = idx' := by
          rw [Nat.mul_comm, Nat.mul_add_div hwe, Nat.div_eq_of_lt hj', Nat.add_zero]
        rw [h1, h2] at hq
        exact hq
      subst hv_eq hidx_eq
      rcases hve with h1 | h2
      · exact hv_notU (h1 ▸ hidx_U.1)
      · exact hv_notU (h2 ▸ hidx_U.2)
    · obtain ⟨-, -, -, hd⟩ := mem_arcsDummy.mp h
      change leftReal n k ≤ v * wv + i ∨
        rightReal n k es.length ≤ N + b + (idx * we + j) - (N + b) at hd
      omega
  intro hsc
  obtain ⟨P, hP, hdisj⟩ := hsc S T hS_sub hT_sub (hS_card.trans hT_card.symm)
  have hmid : ∀ q : Fin S.card, ∃ m ∈ P q, N ≤ m ∧ m < N + b := by
    intro q
    obtain ⟨s, hs, t, ht, hp⟩ := hP q
    have hs_lt : s < N := List.mem_range.mp (List.mem_toFinset.mp (hS_sub hs))
    have ht_ge : N + b ≤ t := by
      obtain ⟨y, _, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp (hT_sub ht))
      omega
    exact (path_uses_bypass_or_direct hs_lt ht_ge hp).resolve_left (hno_direct s hs t ht)
  choose mid hmid_mem hmid_lo hmid_hi using hmid
  have hinj : Function.Injective mid := by
    intro q₁ q₂ heq
    by_contra hne
    exact hdisj q₁ q₂ hne (hmid_mem q₁) (heq ▸ hmid_mem q₂)
  have hsub_ico : (Finset.univ : Finset (Fin S.card)).image mid ⊆ Finset.Ico N (N + b) := by
    intro m hm
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Ico.mpr ⟨hmid_lo q, hmid_hi q⟩
  have hle := Finset.card_le_card hsub_ico
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Nat.card_Ico, hS_card] at hle
  unfold b bypass at hle
  omega

private theorem dense_of_defective {n k : ℕ} {es : Edges} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hnd : es.Nodup) (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hdef : DefectiveSuperconcentratorFeasible (target n k es)) :
    DensestKSubgraphFeasible (n, es, k, k.choose 2) := by
  classical
  by_contra hno
  apply hdef
  let wv := wV k
  let we := wE n k
  let M := thr n k
  let b := bypass n k
  let N := sideSize n k es.length
  let A := arcs n k es
  have hwv : 0 < wv := Nat.choose_pos hk
  have hwe : 0 < we := by unfold we wE; omega
  have hM : 0 < M := Nat.mul_pos hwe hwv
  intro S T hS hT hST
  have hS_lt : ∀ x ∈ S, x < N := fun x hx => List.mem_range.mp (List.mem_toFinset.mp (hS hx))
  have hT_bounds : ∀ t ∈ T, N + b ≤ t ∧ t < N + b + N := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hT ht))
    rw [List.mem_range] at hy
    omega
  let B : Finset ℕ := Finset.Ico N (N + b)
  let nbr : S → Finset ℕ := fun x => (T.filter fun t => (x.1, t) ∈ A) ∪ B
  have hHall : ∀ s : Finset S, s.card ≤ (s.biUnion nbr).card := by
    intro s
    by_cases hs : s.Nonempty
    · let A' : Finset ℕ := s.image Subtype.val
      have hA'_card : A'.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hA'_sub : A' ⊆ S := fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
      let NT : Finset ℕ := A'.biUnion fun x => T.filter fun t => (x, t) ∈ A
      have hbi : s.biUnion nbr = NT ∪ B := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_union, nbr, NT, A', Finset.mem_image]
        constructor
        · rintro ⟨x, hx, hxz | hzB⟩
          · exact Or.inl ⟨x.1, ⟨x, hx, rfl⟩, hxz⟩
          · exact Or.inr hzB
        · rintro (⟨x, ⟨y, hy, rfl⟩, hxz⟩ | hzB)
          · exact ⟨y, hy, Or.inl hxz⟩
          · obtain ⟨y, hy⟩ := hs
            exact ⟨y, hy, Or.inr hzB⟩
      have hdisj_NB : Disjoint NT B := by
        refine Finset.disjoint_left.mpr fun z hzN hzB => ?_
        obtain ⟨_, _, hzT⟩ := Finset.mem_biUnion.mp hzN
        have := (hT_bounds z (Finset.mem_filter.mp hzT).1).1
        have := (Finset.mem_Ico.mp hzB).2
        omega
      rw [hbi, Finset.card_union_of_disjoint hdisj_NB, Nat.card_Ico, ← hA'_card]
      by_contra hlt
      push Not at hlt
      have hM_le_A' : NT.card + M ≤ A'.card := by unfold b bypass at hlt; omega
      let B' : Finset ℕ := T \ NT
      have hNT_sub : NT ⊆ T := by
        intro t ht
        obtain ⟨_, _, ht'⟩ := Finset.mem_biUnion.mp ht
        exact (Finset.mem_filter.mp ht').1
      have hB'_card : M ≤ B'.card := by
        rw [Finset.card_sdiff_of_subset hNT_sub, ← hST]
        have := Finset.card_le_card hA'_sub
        omega
      have hA'_ge : M ≤ A'.card := by omega
      have hno_arc : ∀ x ∈ A', ∀ t ∈ B', (x, t) ∉ A := by
        intro x hx t ht hxt
        exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_biUnion.mpr
          ⟨x, hx, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, hxt⟩⟩)
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hM.trans_le hA'_ge)
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (hM.trans_le hB'_card)
      have hA'_real : ∀ x ∈ A', x < leftReal n k := by
        intro x hx
        by_contra hge
        have htb := hT_bounds t₀ (Finset.mem_sdiff.mp ht₀).1
        have hd : (x, t₀) ∈ A := by
          unfold A arcs
          exact List.mem_append_right _ (mem_arcsDummy.mpr
            ⟨hS_lt x (hA'_sub hx), htb.1, htb.2, Or.inl (by omega)⟩)
        exact hno_arc x hx t₀ ht₀ hd
      have hB'_real : ∀ t ∈ B', t - (N + b) < rightReal n k es.length := by
        intro t ht
        by_contra hge
        have htb := hT_bounds t (Finset.mem_sdiff.mp ht).1
        have hd : (x₀, t) ∈ A := by
          unfold A arcs
          exact List.mem_append_right _ (mem_arcsDummy.mpr
            ⟨hS_lt x₀ (hA'_sub hx₀), htb.1, htb.2, Or.inr (by omega)⟩)
        exact hno_arc x₀ hx₀ t ht hd
      let V_A : Finset ℕ := A'.image (· / wv)
      have hVA_sub : V_A ⊆ Finset.range (n + 1) := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hwv).mpr (hA'_real x hx))
      have hA'_cover : A' ⊆ V_A.biUnion fun v => (Finset.range wv).image fun i => v * wv + i := by
        intro x hx
        refine Finset.mem_biUnion.mpr ⟨x / wv, Finset.mem_image_of_mem _ hx,
          Finset.mem_image.mpr ⟨x % wv, Finset.mem_range.mpr (Nat.mod_lt x hwv), ?_⟩⟩
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hVA_card : we ≤ V_A.card := by
        have h1 : M ≤ V_A.card * wv := by
          calc M ≤ A'.card := hA'_ge
            _ ≤ (V_A.biUnion fun v => (Finset.range wv).image fun i => v * wv + i).card :=
              Finset.card_le_card hA'_cover
            _ ≤ ∑ v ∈ V_A, ((Finset.range wv).image fun i => v * wv + i).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ V_A, wv := Finset.sum_le_sum fun _ _ =>
              Finset.card_image_le.trans (by rw [Finset.card_range])
            _ = V_A.card * wv := by simp
        exact Nat.le_of_mul_le_mul_right h1 hwv
      let U := (Finset.range (n + 1) \ V_A) ∩ Finset.range n
      have hU_le : U.card ≤ k := by
        have h1 : U.card ≤ (Finset.range (n + 1) \ V_A).card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [Finset.card_sdiff_of_subset hVA_sub, Finset.card_range] at h1
        unfold we wE at hVA_card
        omega
      let E_B : Finset ℕ := B'.image fun t => (t - (N + b)) / we
      have hEB_sub : E_B ⊆ Finset.range es.length := by
        intro idx hidx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hidx
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hwe).mpr (hB'_real t ht))
      have hB'_cover : B' ⊆
          E_B.biUnion fun idx => (Finset.range we).image fun j => N + b + (idx * we + j) := by
        intro t ht
        have htb := hT_bounds t (Finset.mem_sdiff.mp ht).1
        refine Finset.mem_biUnion.mpr ⟨(t - (N + b)) / we, Finset.mem_image_of_mem _ ht,
          Finset.mem_image.mpr ⟨(t - (N + b)) % we, Finset.mem_range.mpr (Nat.mod_lt _ hwe), ?_⟩⟩
        have hdm := Nat.div_add_mod (t - (N + b)) we
        rw [Nat.mul_comm] at hdm
        omega
      have hEB_card : wv ≤ E_B.card := by
        have h1 : M ≤ E_B.card * we := by
          calc M ≤ B'.card := hB'_card
            _ ≤ (E_B.biUnion fun idx =>
                  (Finset.range we).image fun j => N + b + (idx * we + j)).card :=
              Finset.card_le_card hB'_cover
            _ ≤ ∑ idx ∈ E_B,
                  ((Finset.range we).image fun j => N + b + (idx * we + j)).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _idx ∈ E_B, we := Finset.sum_le_sum fun _ _ =>
              Finset.card_image_le.trans (by rw [Finset.card_range])
            _ = E_B.card * we := by simp
        have h2 : wv * we ≤ E_B.card * we := by rw [Nat.mul_comm]; exact h1
        exact Nat.le_of_mul_le_mul_right h2 hwe
      have hEB_ends : ∀ idx ∈ E_B,
          (es.getD idx (0, 0)).1 ∈ U ∧ (es.getD idx (0, 0)).2 ∈ U := by
        intro idx hidx
        have hidx_lt : idx < es.length := Finset.mem_range.mp (hEB_sub hidx)
        obtain ⟨t, ht, ht_eq⟩ := Finset.mem_image.mp hidx
        have htb := hT_bounds t (Finset.mem_sdiff.mp ht).1
        have he_mem : es.getD idx (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        have he_inc := hinc _ he_mem
        have hnotVA : ∀ v, (v = (es.getD idx (0, 0)).1 ∨ v = (es.getD idx (0, 0)).2) →
            v ∉ V_A := by
          intro v hve hvVA
          obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp hvVA
          have hx_lt := hA'_real x hx
          have hreal : (x, t) ∈ arcsReal n k es := by
            refine mem_arcsReal.mpr ⟨v, by omega, x % wv, Nat.mod_lt _ hwv, idx, hidx_lt,
              (t - (N + b)) % we, Nat.mod_lt _ hwe, ?_, ?_, hve⟩
            · rw [← hx_eq, Nat.mul_comm, Nat.div_add_mod]
            · have hdm := Nat.div_add_mod (t - (N + b)) we
              rw [Nat.mul_comm, ht_eq] at hdm
              dsimp only [N, b, we] at htb hdm ⊢
              omega
          have harc : (x, t) ∈ A := by
            unfold A arcs
            exact List.mem_append_left _ (List.mem_append_right _ hreal)
          exact hno_arc x hx t ht harc
        constructor
        · exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_range.mpr (by omega), hnotVA _ (Or.inl rfl)⟩,
            Finset.mem_range.mpr (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_range.mpr (by omega), hnotVA _ (Or.inr rfl)⟩,
            Finset.mem_range.mpr (by omega)⟩
      let pairOf (idx : ℕ) : Finset ℕ := {(es.getD idx (0, 0)).1, (es.getD idx (0, 0)).2}
      have hpair_sub : E_B.image pairOf ⊆ U.powersetCard 2 := by
        intro p hp
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
        have hidx_lt : idx < es.length := Finset.mem_range.mp (hEB_sub hidx)
        have he_inc := hinc (es.getD idx (0, 0))
          (by rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt)
        have hends := hEB_ends idx hidx
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_eq_two.mpr ⟨_, _, he_inc.1.ne, rfl⟩⟩
        simpa [pairOf, Finset.insert_subset_iff] using hends
      have hpair_inj : Set.InjOn pairOf E_B := by
        intro idx₁ h₁ idx₂ h₂ heq
        have hlt₁ : idx₁ < es.length := Finset.mem_range.mp (hEB_sub h₁)
        have hlt₂ : idx₂ < es.length := Finset.mem_range.mp (hEB_sub h₂)
        have hi₁ := hinc (es.getD idx₁ (0, 0))
          (by rw [List.getD_eq_getElem _ _ hlt₁]; exact List.getElem_mem hlt₁)
        have hi₂ := hinc (es.getD idx₂ (0, 0))
          (by rw [List.getD_eq_getElem _ _ hlt₂]; exact List.getElem_mem hlt₂)
        have h1m : (es.getD idx₁ (0, 0)).1 ∈ pairOf idx₂ := heq ▸ by simp [pairOf]
        have h2m : (es.getD idx₁ (0, 0)).2 ∈ pairOf idx₂ := heq ▸ by simp [pairOf]
        have h3m : (es.getD idx₂ (0, 0)).1 ∈ pairOf idx₁ := heq.symm ▸ by simp [pairOf]
        have h4m : (es.getD idx₂ (0, 0)).2 ∈ pairOf idx₁ := heq.symm ▸ by simp [pairOf]
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at h1m h2m h3m h4m
        have hp_eq : es.getD idx₁ (0, 0) = es.getD idx₂ (0, 0) := Prod.ext (by omega) (by omega)
        rw [List.getD_eq_getElem _ _ hlt₁, List.getD_eq_getElem _ _ hlt₂] at hp_eq
        exact (List.Nodup.getElem_inj_iff hnd).mp hp_eq
      have hchoose_le : k.choose 2 ≤ U.card.choose 2 := by
        calc k.choose 2 = wv := rfl
          _ ≤ E_B.card := hEB_card
          _ = (E_B.image pairOf).card := (Finset.card_image_of_injOn hpair_inj).symm
          _ ≤ (U.powersetCard 2).card := Finset.card_le_card hpair_sub
          _ = U.card.choose 2 := Finset.card_powersetCard 2 U
      have hU_card : U.card = k := by
        by_contra hne
        exact (choose_two_lt hk (lt_of_le_of_ne hU_le hne)).not_ge hchoose_le
      let fs := es.filter fun e => decide (e.1 ∈ U ∧ e.2 ∈ U)
      have hfs_sub : E_B.image (fun idx => es.getD idx (0, 0)) ⊆ fs.toFinset := by
        intro e he
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp he
        have hlt : idx < es.length := Finset.mem_range.mp (hEB_sub hidx)
        have hmem : es.getD idx (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hmem, decide_eq_true (hEB_ends idx hidx)⟩
      have hedge_inj : Set.InjOn (fun idx => es.getD idx (0, 0)) E_B := by
        intro idx₁ h₁ idx₂ h₂ heq
        dsimp only at heq
        have hlt₁ : idx₁ < es.length := Finset.mem_range.mp (hEB_sub h₁)
        have hlt₂ : idx₂ < es.length := Finset.mem_range.mp (hEB_sub h₂)
        rw [List.getD_eq_getElem _ _ hlt₁, List.getD_eq_getElem _ _ hlt₂] at heq
        exact (List.Nodup.getElem_inj_iff hnd).mp heq
      apply hno
      refine ⟨U, fun v hv => Finset.mem_range.mp (Finset.mem_inter.mp hv).2, hU_card,
        fs, List.filter_sublist, ?_, fun e he => of_decide_eq_true (List.mem_filter.mp he).2⟩
      calc k.choose 2 = wv := rfl
        _ ≤ E_B.card := hEB_card
        _ = (E_B.image fun idx => es.getD idx (0, 0)).card :=
          (Finset.card_image_of_injOn hedge_inj).symm
        _ ≤ fs.toFinset.card := Finset.card_le_card hfs_sub
        _ ≤ fs.length := List.toFinset_card_le fs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hHall
  let S₁ : Finset S := Finset.univ.filter fun x => f x ∈ T
  let S₂ : Finset S := Finset.univ.filter fun x => f x ∉ T
  let T₁ : Finset ℕ := S₁.image f
  let T₂ : Finset ℕ := T \ T₁
  have hT₁_sub : T₁ ⊆ T := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hx).2
  have hS_split : S₁.card + S₂.card = S.card := by
    simpa [S₁, S₂, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
        (p := fun x => f x ∈ T)
  have hT₂_card : Fintype.card S₂ = Fintype.card T₂ := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hT₁_sub,
      Finset.card_image_of_injective _ hf_inj, ← hST]
    omega
  let g : S₂ ≃ T₂ := Fintype.equivOfCardEq hT₂_card
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let toS₂ (x : S) (h : x ∉ S₁) : S₂ :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ht =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩⟩
  let path (q : Fin S.card) : List ℕ :=
    let x := eS q
    if h : x ∈ S₁ then [x.1, f x]
    else [x.1, f x, (g (toS₂ x h)).1]
  have hf_direct : ∀ x : S, x ∈ S₁ → (x.1, f x) ∈ A := by
    intro x hx
    have hfxT : f x ∈ T := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp (hf_mem x) with hm | hm
    · exact (Finset.mem_filter.mp hm).2
    · have := (hT_bounds (f x) hfxT).1
      have := (Finset.mem_Ico.mp hm).2
      omega
  have hf_bypass : ∀ x : S, x ∉ S₁ → N ≤ f x ∧ f x < N + b := by
    intro x hx
    rcases Finset.mem_union.mp (hf_mem x) with hm | hm
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hm).1⟩) hx
    · exact Finset.mem_Ico.mp hm
  refine ⟨path, ?_, ?_⟩
  · intro q
    dsimp only [path]
    split_ifs with h
    · refine ⟨(eS q).1, (eS q).2, f (eS q), (Finset.mem_filter.mp h).2, rfl, rfl, ?_, ?_⟩
      · have h1 := hS_lt _ (eS q).2
        have h2 := (hT_bounds _ (Finset.mem_filter.mp h).2).1
        simp [show (eS q).1 ≠ f (eS q) by omega]
      · exact List.isChain_cons_cons.mpr ⟨hf_direct _ h, List.isChain_singleton _⟩
    · have hyT : (g (toS₂ (eS q) h)).1 ∈ T := (Finset.mem_sdiff.mp (g (toS₂ (eS q) h)).2).1
      have hx_lt := hS_lt _ (eS q).2
      have hfb := hf_bypass _ h
      have hyb := hT_bounds _ hyT
      refine ⟨(eS q).1, (eS q).2, (g (toS₂ (eS q) h)).1, hyT, rfl, rfl, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.not_mem_nil, List.nodup_nil⟩
        · intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm <;> omega
        · intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          omega
      · refine List.isChain_cons_cons.mpr
          ⟨?_, List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
        · unfold target arcs
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (mem_arcsIB.mpr ⟨hx_lt, hfb.1, hfb.2⟩)))
        · unfold target arcs
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (mem_arcsBO.mpr ⟨hfb.1, hfb.2, hyb.1, hyb.2⟩)))
  · intro q₁ q₂ hne
    have hxe : eS q₁ ≠ eS q₂ := fun h => hne (eS.injective h)
    have hxval : (eS q₁).1 ≠ (eS q₂).1 := fun h => hxe (Subtype.ext h)
    have hfe : f (eS q₁) ≠ f (eS q₂) := fun h => hxe (hf_inj h)
    refine List.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    have hx₁ := hS_lt _ (eS q₁).2
    have hx₂ := hS_lt _ (eS q₂).2
    dsimp only [path] at hv₁ hv₂
    split_ifs at hv₁ with h₁ <;> split_ifs at hv₂ with h₂
    · have ht₁ := (hT_bounds _ (Finset.mem_filter.mp h₁).2).1
      have ht₂ := (hT_bounds _ (Finset.mem_filter.mp h₂).2).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
        first | exact hxval h | exact hfe h | omega
    · have ht₁ := (hT_bounds _ (Finset.mem_filter.mp h₁).2).1
      have hfb₂ := hf_bypass _ h₂
      have hy₂ := hT_bounds _ (Finset.mem_sdiff.mp (g (toS₂ (eS q₂) h₂)).2).1
      have hnotT₁ : (g (toS₂ (eS q₂) h₂)).1 ∉ T₁ :=
        (Finset.mem_sdiff.mp (g (toS₂ (eS q₂) h₂)).2).2
      have hinT₁ : f (eS q₁) ∈ T₁ := Finset.mem_image_of_mem f h₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h | h
      · exact hxval h
      · omega
      · omega
      · omega
      · omega
      · exact hnotT₁ (h ▸ hinT₁)
    · have hfb₁ := hf_bypass _ h₁
      have ht₂ := (hT_bounds _ (Finset.mem_filter.mp h₂).2).1
      have hy₁ := hT_bounds _ (Finset.mem_sdiff.mp (g (toS₂ (eS q₁) h₁)).2).1
      have hnotT₁ : (g (toS₂ (eS q₁) h₁)).1 ∉ T₁ :=
        (Finset.mem_sdiff.mp (g (toS₂ (eS q₁) h₁)).2).2
      have hinT₁ : f (eS q₂) ∈ T₁ := Finset.mem_image_of_mem f h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with h | h
      · exact hxval h
      · omega
      · omega
      · omega
      · omega
      · exact hnotT₁ (h.symm ▸ hinT₁)
    · have hfb₁ := hf_bypass _ h₁
      have hfb₂ := hf_bypass _ h₂
      have hy₁ := hT_bounds _ (Finset.mem_sdiff.mp (g (toS₂ (eS q₁) h₁)).2).1
      have hy₂ := hT_bounds _ (Finset.mem_sdiff.mp (g (toS₂ (eS q₂) h₂)).2).1
      have hge : (g (toS₂ (eS q₁) h₁)).1 ≠ (g (toS₂ (eS q₂) h₂)).1 := fun h =>
        hxe (congrArg Subtype.val (g.injective (Subtype.ext h)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with h | h | h
      · exact hxval h
      · omega
      · omega
      · omega
      · exact hfe h
      · omega
      · omega
      · omega
      · exact hge h

private theorem target_correct {k n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    cliqueDec (encodeKG k n bits) =
      defectiveSuperconcentratorDec (bitEncode (target n k (edgesOfBits n bits))) := by
  classical
  have hsub := edges_sublist n bits
  have hnd : (edgesOfBits n bits).Nodup := (pairs_nodup n).sublist hsub
  have hinc : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n :=
    fun ⟨_, _⟩ h => mem_pairs.mp (hsub.subset h)
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, ← feasible_edges_iff hb,
    defectiveSuperconcentratorDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (target_wellFormed n k _)]
  exact ⟨defective_of_dense hk hkn hnd, dense_of_defective hk hkn hnd hinc⟩

/-! ### Polynomial-time encoding of the construction -/

private def touches (esBits : Bits) (v idx : ℕ) : Bool :=
  let p := frameAt (bitEncode idx) esBits
  decide (decodeNat (bitEncode v) = decodeNat (firstFrame p)) ||
    decide (decodeNat (bitEncode v) = decodeNat (afterFrame p))

private theorem touches_eq {es : Edges} {v idx : ℕ} (hidx : idx < es.length) :
    touches (bitEncode es) v idx =
      decide (v = (es.getD idx (0, 0)).1 ∨ v = (es.getD idx (0, 0)).2) := by
  have hidx_eq : decodeNat (bitEncode idx) = idx := by
    simp [BinaryNatEncoding.bitEncode_nat]
  have hlt : decodeNat (bitEncode idx) < es.length := by rw [hidx_eq]; exact hidx
  have hdec := frameAt_decode (bitDecode_bitEncode es) (j := bitEncode idx) hlt
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hdec
  change some (decodeNat (firstFrame _)) = some (es[decodeNat (bitEncode idx)]'hlt).1 at h₁
  change some (decodeNat (afterFrame _)) = some (es[decodeNat (bitEncode idx)]'hlt).2 at h₂
  have heq : es[decodeNat (bitEncode idx)]'hlt = es.getD idx (0, 0) := by
    rw [List.getD_eq_getElem _ _ hidx]; congr 1
  have h1 : decodeNat (firstFrame (frameAt (bitEncode idx) (bitEncode es))) =
      (es.getD idx (0, 0)).1 := (Option.some.inj h₁).trans (congrArg Prod.fst heq)
  have h2 : decodeNat (afterFrame (frameAt (bitEncode idx) (bitEncode es))) =
      (es.getD idx (0, 0)).2 := (Option.some.inj h₂).trans (congrArg Prod.snd heq)
  dsimp only [touches]
  rw [h1, h2]
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem polyPairFrame {u v : Bits → ℕ} (hu : Unary u) (hv : Unary v) :
    IsPolyTime fun x => delimit (bitEncode (u x, v x)) :=
  (polyPack hu.binary hv.binary).comp polyDelimit

private theorem polyArcsIB {N b : Bits → ℕ} (hN : Unary N) (hb : Unary b) :
    IsPolyTime fun x => bitEncode (arcsIB (N x) (b x)) := by
  have hwire (x : Bits) : bitEncode (arcsIB (N x) (b x)) =
      (List.range (N x)).flatMap fun u => (List.range (b x)).flatMap fun j =>
        delimit (bitEncode (u, N x + j)) := by
    simp [arcsIB, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  simp_rw [hwire]
  apply Unary.flatRange hN
  apply Unary.flatRange hb.lift
  have hj := Unary.of_length polyAfterFrame
  have hu := hj.lift
  exact polyPairFrame hu (hN.lift.lift.add hj)

private theorem polyArcsBO {N b : Bits → ℕ} (hN : Unary N) (hb : Unary b) :
    IsPolyTime fun x => bitEncode (arcsBO (N x) (b x)) := by
  have hwire (x : Bits) : bitEncode (arcsBO (N x) (b x)) =
      (List.range (b x)).flatMap fun j => (List.range (N x)).flatMap fun y =>
        delimit (bitEncode (N x + j, N x + b x + y)) := by
    simp [arcsBO, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  simp_rw [hwire]
  apply Unary.flatRange hb
  apply Unary.flatRange hN.lift
  have hy := Unary.of_length polyAfterFrame
  have hj := hy.lift
  exact polyPairFrame (hN.lift.lift.add hj) ((hN.lift.lift.add hb.lift.lift).add hy)

private theorem polyArcsReal {n k : Bits → ℕ} {es : Bits → Edges}
    (hn : Unary n) (hk : Unary k) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode (arcsReal (n x) (k x) (es x)) := by
  have hm := Unary.of_frameCount he
  have hn1 := hn.add (Unary.const 1)
  have hwv : Unary fun x => wV (k x) := hk.chooseTwo
  have hwe : Unary fun x => wE (n x) (k x) := hn1.sub hk
  have hN : Unary fun x => sideSize (n x) (k x) (es x).length :=
    (hn1.mul hwv).max (hm.mul hwe)
  have hb : Unary fun x => bypass (n x) (k x) := (hwe.mul hwv).pred
  have hwire (x : Bits) : bitEncode (arcsReal (n x) (k x) (es x)) =
      (List.range (n x + 1)).flatMap fun v =>
        (List.range (wV (k x))).flatMap fun i =>
          (List.range (es x).length).flatMap fun idx =>
            (List.range (wE (n x) (k x))).flatMap fun j =>
              if touches (bitEncode (es x)) v idx then
                delimit (bitEncode (v * wV (k x) + i,
                  sideSize (n x) (k x) (es x).length + bypass (n x) (k x) +
                    (idx * wE (n x) (k x) + j)))
              else [] := by
    conv_lhs => unfold arcsReal; rw [bitEncode_eq_flatMap]
    simp only [List.flatMap_assoc]
    refine List.flatMap_congr fun v _ => List.flatMap_congr fun i _ =>
      List.flatMap_congr fun idx hidx => List.flatMap_congr fun j _ => ?_
    rw [touches_eq (List.mem_range.mp hidx)]
    split_ifs <;> simp_all
  simp_rw [hwire]
  apply Unary.flatRange hn1
  apply Unary.flatRange hwv.lift
  apply Unary.flatRange hm.lift.lift
  apply Unary.flatRange hwe.lift.lift.lift
  have hj := Unary.of_length polyAfterFrame
  have hidx := hj.lift
  have hi := hidx.lift
  have hv := hi.lift
  have he4 : IsPolyTime fun y =>
      bitEncode (es (firstFrame (firstFrame (firstFrame (firstFrame y))))) :=
    (polyFirstFrame.comp (polyFirstFrame.comp (polyFirstFrame.comp polyFirstFrame))).comp he
  have hp := polyFrameAt hidx.binary he4
  have hcond := IsPolyTime.combine (· || ·)
    (polyNatEq hv.binary (hp.comp polyFirstFrame))
    (polyNatEq hv.binary (hp.comp polyAfterFrame))
  have hlhs := (hv.mul hwv.lift.lift.lift.lift).add hi
  have hrhs := (hN.lift.lift.lift.lift.add hb.lift.lift.lift.lift).add
    ((hidx.mul hwe.lift.lift.lift.lift).add hj)
  exact polyIte hcond (polyPairFrame hlhs hrhs) (polyConst [])

private theorem polyArcsDummy {l0 r0 N b : Bits → ℕ}
    (hl0 : Unary l0) (hr0 : Unary r0) (hN : Unary N) (hb : Unary b) :
    IsPolyTime fun x => bitEncode (arcsDummy (l0 x) (r0 x) (N x) (b x)) := by
  have hwire (x : Bits) : bitEncode (arcsDummy (l0 x) (r0 x) (N x) (b x)) =
      (List.range (N x)).flatMap fun u => (List.range (N x)).flatMap fun y =>
        if decide (l0 x ≤ u) || decide (r0 x ≤ y) then
          delimit (bitEncode (u, N x + b x + y))
        else [] := by
    unfold arcsDummy
    simp only [bitEncode_eq_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun u _ => List.flatMap_congr fun y _ => ?_
    by_cases h : l0 x ≤ u ∨ r0 x ≤ y <;> simp [h]
  simp_rw [hwire]
  apply Unary.flatRange hN
  apply Unary.flatRange hN.lift
  have hy := Unary.of_length polyAfterFrame
  have hu := hy.lift
  have hcond := IsPolyTime.combine (· || ·) (hl0.lift.lift.le hu) (hr0.lift.lift.le hy)
  exact polyIte hcond (polyPairFrame hu ((hN.lift.lift.add hb.lift.lift).add hy)) (polyConst [])

private theorem polyTarget {n k : Bits → ℕ} {es : Bits → Edges}
    (hn : Unary n) (hk : Unary k) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode (target (n x) (k x) (es x)) := by
  have hm := Unary.of_frameCount he
  have hn1 := hn.add (Unary.const 1)
  have hwv : Unary fun x => wV (k x) := hk.chooseTwo
  have hwe : Unary fun x => wE (n x) (k x) := hn1.sub hk
  have hl0 : Unary fun x => leftReal (n x) (k x) := hn1.mul hwv
  have hr0 : Unary fun x => rightReal (n x) (k x) (es x).length := hm.mul hwe
  have hN : Unary fun x => sideSize (n x) (k x) (es x).length := hl0.max hr0
  have hb : Unary fun x => bypass (n x) (k x) := (hwe.mul hwv).pred
  have hV := ((hN.add hb).add hN).binary
  have hA : IsPolyTime fun x => bitEncode (arcs (n x) (k x) (es x)) := by
    have h1 := polyAppend (polyArcsIB hN hb) (polyArcsBO hN hb)
    have h2 := polyAppend h1 (polyArcsReal hn hk he)
    have h3 := polyAppend h2 (polyArcsDummy hl0 hr0 hN hb)
    convert h3 using 2 with x
    simp [arcs, bitEncode_eq_flatMap, List.flatMap_append]
  have hI : IsPolyTime fun x => bitEncode (List.range (sideSize (n x) (k x) (es x).length)) := by
    have hwire (x : Bits) : bitEncode (List.range (sideSize (n x) (k x) (es x).length)) =
        (List.range (sideSize (n x) (k x) (es x).length)).flatMap fun i =>
          delimit (bitEncode i) := by
      rw [bitEncode_eq_flatMap]
    simp_rw [hwire]
    exact Unary.flatRange hN ((Unary.of_length polyAfterFrame).binary.comp polyDelimit)
  have hO : IsPolyTime fun x =>
      bitEncode ((List.range (sideSize (n x) (k x) (es x).length)).map
        (· + (sideSize (n x) (k x) (es x).length + bypass (n x) (k x)))) := by
    have hwire (x : Bits) :
        bitEncode ((List.range (sideSize (n x) (k x) (es x).length)).map
          (· + (sideSize (n x) (k x) (es x).length + bypass (n x) (k x)))) =
        (List.range (sideSize (n x) (k x) (es x).length)).flatMap fun y =>
          delimit (bitEncode (y + (sideSize (n x) (k x) (es x).length + bypass (n x) (k x)))) := by
      rw [bitEncode_eq_flatMap, List.flatMap_map]
    simp_rw [hwire]
    apply Unary.flatRange hN
    have hy := Unary.of_length polyAfterFrame
    exact ((hy.add (hN.lift.add hb.lift)).binary).comp polyDelimit
  exact polyPack hV (polyPack hA (polyPack hI hO))

/-! ### Reading the CLIQUE encoding and composing with SAT -/

private def firstUnaryStep (q b : Bool) : Bool × Bits :=
  (q && b, if q && b then [true] else [])

private def firstUnary : Bits → Bits := scan firstUnaryStep (fun _ => []) true

private theorem firstUnary_encodeKG (k n : ℕ) (bits : Bits) :
    firstUnary (encodeKG k n bits) = List.replicate k true := by
  have tail (ys : Bits) : scan firstUnaryStep (fun _ => []) false ys = [] := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [scan, firstUnaryStep, ih]
  unfold firstUnary encodeKG
  induction k with
  | zero => simp [scan, firstUnaryStep, tail]
  | succ k ih => simp [List.replicate_succ, scan, firstUnaryStep, ih]

private def secondUnaryStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [true])
  | _, _ => (2, [])

private def secondUnary : Bits → Bits := scan secondUnaryStep (fun _ => []) 0

private theorem secondUnary_encodeKG (k n : ℕ) (bits : Bits) :
    secondUnary (encodeKG k n bits) = List.replicate n true := by
  have done (ys : Bits) : scan secondUnaryStep (fun _ => []) 2 ys = [] := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [scan, secondUnaryStep, ih]
  have mid : ∀ m, scan secondUnaryStep (fun _ => []) 1 (List.replicate m true ++ false :: bits) =
      List.replicate m true := by
    intro m
    induction m with
    | zero => simp [scan, secondUnaryStep, done]
    | succ m ih => simp [List.replicate_succ, scan, secondUnaryStep, ih]
  unfold secondUnary encodeKG
  induction k with
  | zero => simp [scan, secondUnaryStep, mid]
  | succ k ih => simp [List.replicate_succ, scan, secondUnaryStep, ih]

private def convertGraph (x : Bits) : Bits :=
  let k := (firstUnary x).length
  let n := (secondUnary x).length
  if decide (k ≤ 0) then bitEncode yesInst
  else if decide (k ≤ 1) then
    (if decide (1 ≤ n) then bitEncode yesInst else bitEncode noInst)
  else if decide (k ≤ n) then bitEncode (target n k (sourceEdges x))
  else bitEncode noInst

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hk : Unary fun x => (firstUnary x).length := Unary.of_length (polyScan _ _ _)
  have hn : Unary fun x => (secondUnary x).length := Unary.of_length (polyScan _ _ _)
  exact polyIte (hk.le (Unary.const 0)) (polyConst (bitEncode yesInst))
    (polyIte (hk.le (Unary.const 1))
      (polyIte ((Unary.const 1).le hn) (polyConst (bitEncode yesInst))
        (polyConst (bitEncode noInst)))
      (polyIte (hk.le hn) (polyTarget hn hk polySourceEdges) (polyConst (bitEncode noInst))))

private theorem convertGraph_correct (k n : ℕ) (bits : Bits)
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) =
      defectiveSuperconcentratorDec (convertGraph (encodeKG k n bits)) := by
  have hse : sourceEdges (encodeKG k n bits) = edgesOfBits n bits := by
    simp [sourceEdges, decodeKG_encodeKG, hb]
  unfold convertGraph
  rw [firstUnary_encodeKG, secondUnary_encodeKG, List.length_replicate, List.length_replicate, hse]
  by_cases hk0 : k ≤ 0
  · have hk : k = 0 := by omega
    subst hk
    simp only [Nat.le_refl, decide_true, ↓reduceIte, yesInst_dec]
    rw [cliqueDec, kgDec_encodeKG_eq_true]
    exact ⟨hb, ∅, by simp [SimpleGraph.isNClique_iff]⟩
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k ≤ 1
    · have hk : k = 1 := by omega
      subst hk
      simp only [Nat.le_refl, decide_true, ↓reduceIte]
      by_cases hn1 : 1 ≤ n
      · simp only [hn1, decide_true, ↓reduceIte, yesInst_dec]
        rw [cliqueDec, kgDec_encodeKG_eq_true]
        exact ⟨hb, {⟨0, by omega⟩}, by simp [SimpleGraph.isNClique_iff]⟩
      · simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte, noInst_dec]
        rw [Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
        rintro ⟨-, s, hs⟩
        have := Finset.card_le_univ s
        rw [hs.card_eq, Fintype.card_fin] at this
        omega
    · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hkn : k ≤ n
      · simp only [hkn, decide_true, ↓reduceIte]
        exact target_correct hb (by omega) hkn
      · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte, noInst_dec]
        rw [Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
        rintro ⟨-, s, hs⟩
        have := Finset.card_le_univ s
        rw [hs.card_eq, Fintype.card_fin] at this
        omega

/-- **SAT reduces to DEFECTIVE SUPERCONCENTRATOR.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), NP-completeness column; Blum, Karp,
Vornberger, Papadimitriou and Yannakakis (1981). -/
public theorem satDec_polyManyOneRed_defectiveSuperconcentrator :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec defectiveSuperconcentratorDec :=
  polyManyOneRed_of_convertGraph convertGraph polyConvertGraph convertGraph_correct

end MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator
