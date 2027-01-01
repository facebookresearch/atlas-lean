/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to HAMILTONIAN PATH for bipartite graphs

The reduction proved here is derived by composing the directed SAT-to-HAMPATH reduction
`Cslib.Complexity.Karp.reduceHam` with a six-vertex-per-vertex bipartite splitting, reusing the
shared path-characterization, range, and scan helpers from
`HamiltonianPathUndirected.Internal.Paths`.

Each directed vertex `i` splits into a six-vertex path `v0 i - v1 i - v2 i - v3 i - v4 i - v5 i`
on labels `6 * i + 2, ..., 6 * i + 7`, directed arcs `(i, j)` become edges `(v5 i, v0 j)`, and two
degree-1 leaves `1` and `0` attach to `v0 s` and `v5 t` respectively. Every edge joins an even
label to an odd label, so parity is a proper 2-coloring and the resulting graph is bipartite.
The two degree-1 leaves force the endpoints of any Hamiltonian path up to reversal, and the four
degree-2 internal vertices of each block force every block to be traversed in the forward
direction.

For the bit-level reduction we reuse `GraphColoring.Transducer.convF`: one pass on `2 * n` dummy
edges yields the vertex count `6 * n + 2` and pairs of consecutive three-vertex gadgets, from which
a 12-frame finite-state scan extracts the five internal edges of each block; a second pass scales
the arc endpoints and leaf edges by 6, and a 6-frame finite-state scan extracts their binary pairs.

Source (for the underlying NP-hardness result):
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH, p. 199 (not read;
unverified);
M. S. Krishnamoorthy, *An NP-hard problem in bipartite graphs*, SIGACT News 7 (1975), 26,
doi:10.1145/990518.990521 (not read; unverified);
A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, *Hamilton paths in grid graphs*, SIAM Journal
on Computing 11 (1982), 676-686, doi:10.1137/0211056 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBipartite

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph
  HamiltonianPathUndirectedFeasible)
open HamiltonianPathUndirected.Internal (near nodup_split_edges expand_blocks_feasible
  deg2_forced contract_step contract_blocks ham_range scan_run scan_skip scan_edgeBits
  edgeBits_replicate_zero)

private abbrev Edges := List (ℕ × ℕ)

private def v0 (i : ℕ) := 6 * i + 2
private def v1 (i : ℕ) := 6 * i + 3
private def v2 (i : ℕ) := 6 * i + 4
private def v3 (i : ℕ) := 6 * i + 5
private def v4 (i : ℕ) := 6 * i + 6
private def v5 (i : ℕ) := 6 * i + 7

private def links (i : ℕ) : Edges :=
  [(v0 i, v1 i), (v2 i, v1 i), (v2 i, v3 i), (v3 i, v4 i), (v5 i, v4 i)]

private def joins (s t : ℕ) (es : Edges) : Edges :=
  (1, v0 s) :: (0, v5 t) :: es.map fun e => (v5 e.1, v0 e.2)

private def splitGraph (s t n : ℕ) (es : Edges) : HamiltonianPathUndirectedInstance :=
  (6 * n + 2, (List.range n).flatMap links ++ joins s t es)

private theorem mem_split {s t n u v : ℕ} {es : Edges} :
    (u, v) ∈ (splitGraph s t n es).2 ↔
      (∃ i < n,
        (u = v0 i ∧ v = v1 i) ∨ (u = v2 i ∧ v = v1 i) ∨ (u = v2 i ∧ v = v3 i) ∨
        (u = v3 i ∧ v = v4 i) ∨ (u = v5 i ∧ v = v4 i)) ∨
      (u = 1 ∧ v = v0 s) ∨ (u = 0 ∧ v = v5 t) ∨
      ∃ i j, (i, j) ∈ es ∧ u = v5 i ∧ v = v0 j := by
  simp only [splitGraph, List.mem_append, List.mem_flatMap, List.mem_range, links, joins,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_map, Prod.exists]
  simp only [@eq_comm ℕ u, @eq_comm ℕ v]

private theorem split_parity {s t n u v : ℕ} {es : Edges}
    (h : (u, v) ∈ (splitGraph s t n es).2) : u % 2 ≠ v % 2 := by
  rw [mem_split] at h
  rcases h with ⟨i, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, _, rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [v0, v1, v2, v3, v4, v5] <;> omega
  all_goals simp only [v0, v5]; omega

private theorem split_bipartite (s t n : ℕ) (es : Edges) :
    (Graph (splitGraph s t n es)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro a b hab
  have hadj := ((SimpleGraph.fromRel_adj _ _ _).mp hab).2
  intro heq
  have hmod : a.val % 2 = b.val % 2 := congrArg Fin.val heq
  rcases hadj with h | h
  · exact split_parity h hmod
  · exact split_parity h hmod.symm

private theorem split_wf {s t n : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (hd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (splitGraph s t n es) := by
  refine ⟨?_, split_bipartite s t n es⟩
  have hm {u v : ℕ} (h : (u, v) ∈ (splitGraph s t n es).2) :
      u < 6 * n + 2 ∧ v < 6 * n + 2 ∧ u ≠ v ∧ (v, u) ∉ (splitGraph s t n es).2 := by
    rw [mem_split] at h
    rw [mem_split]
    rcases h with ⟨i, hi, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [v0, v1, v2, v3, v4, v5] at *
         refine ⟨by omega, by omega, by omega, ?_⟩
         rintro (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, l, _, _, _⟩) <;> omega)
    · simp only [v0, v1, v2, v3, v4, v5] at *
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, l, _, _, _⟩) <;> omega
    · simp only [v0, v1, v2, v3, v4, v5] at *
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, l, _, _, _⟩) <;> omega
    · have hh : i < n ∧ j < n := hb _ hij
      simp only [v0, v1, v2, v3, v4, v5] at *
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, l, _, _, _⟩) <;> omega
  refine ⟨Nat.zero_lt_succ _, ?_, fun e he => hm he⟩
  refine nodup_split_edges hd (fun i _ => by simp [links, v0, v1, v2, v3, v4, v5]) ?_ ?_ ?_ ?_ ?_
  · rintro i _ j _ h ⟨u, v⟩ hi hj
    simp only [links, v0, v1, v2, v3, v4, v5, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hi hj
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq, v5, v0] at h ⊢
    omega
  · exact ⟨by simp, fun e _ => by simp [v5]⟩
  · exact fun e _ => by simp [v5]
  · rintro i _ ⟨u, v⟩ hi
    simp only [links, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      v0, v1, v2, v3, v4, v5] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (refine ⟨?_, ?_, fun e _ => ?_⟩ <;> simp only [ne_eq, Prod.mk.injEq, v0, v5] <;> omega)

/-! ### Forward direction: directed path to bipartite undirected path -/

private def block (i : ℕ) := [v0 i, v1 i, v2 i, v3 i, v4 i, v5 i]

private theorem expand {s t n : ℕ} {es : Edges} (hw : WellFormed (splitGraph s t n es))
    {p : List ℕ} (h : IsHamPath n es s t p) :
    HamiltonianPathUndirectedFeasible (splitGraph s t n es) :=
  expand_blocks_feasible (block := block) (first := v0) (last := v5) hw.1 rfl (fun _ => rfl)
    (fun u hu => ⟨by
      simp only [block, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨Or.inl (mem_split.mpr (.inl ⟨u, hu, .inl ⟨rfl, rfl⟩⟩)),
        Or.inr (mem_split.mpr (.inl ⟨u, hu, .inr (.inl ⟨rfl, rfl⟩)⟩)),
        Or.inl (mem_split.mpr (.inl ⟨u, hu, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)),
        Or.inl (mem_split.mpr (.inl ⟨u, hu, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩)),
        Or.inr (mem_split.mpr (.inl ⟨u, hu, .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩))⟩, rfl, rfl⟩)
    (.inl (mem_split.mpr (.inr (.inl ⟨rfl, rfl⟩))))
    (fun u v huv => .inl (mem_split.mpr (.inr (.inr (.inr ⟨u, v, huv.1, rfl, rfl⟩)))))
    (.inr (mem_split.mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    (fun v hv => by
      by_cases hv' : v < 2
      · omega
      refine .inr (.inr ⟨(v - 2) / 6, by omega, ?_⟩)
      simp only [block, v0, v1, v2, v3, v4, v5, List.mem_cons, List.not_mem_nil, or_false]
      omega) h

/-! ### Backward direction: recovering the directed path -/

private theorem leaf_one {s t n u : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 1 u) : u = v0 s := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h ⊢
  rcases h with (⟨i, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) |
    (⟨i, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) <;> omega

private theorem leaf_zero {s t n u : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 0 u) : u = v5 t := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h ⊢
  rcases h with (⟨i, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) |
    (⟨i, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) <;> omega

private theorem v1_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (v1 i) u) : u = v0 i ∨ u = v2 i := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h ⊢
  rcases h with (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) |
    (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> omega

private theorem v2_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (v2 i) u) : u = v1 i ∨ u = v3 i := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h ⊢
  rcases h with (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) |
    (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> omega

private theorem v3_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (v3 i) u) : u = v2 i ∨ u = v4 i := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h ⊢
  rcases h with (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) |
    (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> omega

private theorem v4_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (v4 i) u) : u = v3 i ∨ u = v5 i := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h ⊢
  rcases h with (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) |
    (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> omega

private theorem exit_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (v5 i) u) (hne : u ≠ v4 i) :
    (u = 0 ∧ i = t) ∨ ∃ j, (i, j) ∈ es ∧ u = v0 j := by
  simp only [near, mem_split, v0, v1, v2, v3, v4, v5] at h hne ⊢
  rcases h with (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, hkj, he, hu⟩) |
    (⟨k, _, h' | h' | h' | h' | h'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> try omega
  obtain rfl : k = i := by omega
  exact .inr ⟨j, hkj, hu⟩

-- Peel six-vertex blocks from a suffix, keeping the preceding label `z` to exclude a backward step.
private theorem contract_tail {p : List ℕ} {s t n : ℕ} {es : Edges} (hd : p.Nodup)
    (ha : p.IsChain (near (splitGraph s t n es).2)) (hh : p.head? = some 1)
    (hl : p.getLast? = some 0) (hm : ∀ v < 6 * n + 2, v ∈ p)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (k : ℕ) (i z : ℕ) (l : List ℕ)
    (hk : l.length ≤ k) (hi : i < n) (hz : z ≠ v1 i)
    (hs : z :: v0 i :: l <:+ p) (ht : (v0 i :: l).getLast? = some 0) :
    ∃ q : List ℕ, v0 i :: l = q.flatMap block ++ [0] ∧ q.head? = some i ∧
      q.getLast? = some t ∧ (∀ u ∈ q, u < n) ∧ q.IsChain (Path.arc n es) := by
  induction k using Nat.strong_induction_on generalizing i z l with
  | ind k ih =>
    have first : [z, v0 i] <:+: p := (show [z, v0 i] <+: z :: v0 i :: l from
      ⟨l, rfl⟩).isInfix.trans hs.isInfix
    obtain ⟨h01, h12⟩ := deg2_forced hd ha (hm (v1 i) (by unfold v1; omega))
      (by simp [hh, v1]) (by simp [hl, v1]) (fun _ h => v1_near h) hz first
    obtain ⟨_, h23⟩ := deg2_forced hd ha (hm (v2 i) (by unfold v2; omega))
      (by simp [hh, v2]) (by simp [hl, v2]) (fun _ h => v2_near h) (by unfold v0 v2; omega) h01
    obtain ⟨_, h34⟩ := deg2_forced hd ha (hm (v3 i) (by unfold v3; omega))
      (by simp [hh, v3]) (by simp [hl, v3]) (fun _ h => v3_near h) (by unfold v1 v3; omega) h12
    obtain ⟨_, h45⟩ := deg2_forced hd ha (hm (v4 i) (by unfold v4; omega))
      (by simp [hh, v4]) (by simp [hl, v4]) (fun _ h => v4_near h) (by unfold v2 v4; omega) h23
    obtain _ | ⟨x₁, l⟩ := l; · simp [v0] at ht
    obtain rfl := pair_infix_right_unique hd
      ((show [v0 i, x₁] <:+: z :: v0 i :: x₁ :: l from ⟨[z], l, rfl⟩).trans hs.isInfix) h01
    obtain _ | ⟨x₂, l⟩ := l; · simp [v1] at ht
    obtain rfl := pair_infix_right_unique hd
      ((show [v1 i, x₂] <:+: z :: v0 i :: v1 i :: x₂ :: l from
        ⟨[z, v0 i], l, rfl⟩).trans hs.isInfix) h12
    obtain _ | ⟨x₃, l⟩ := l; · simp [v2] at ht
    obtain rfl := pair_infix_right_unique hd
      ((show [v2 i, x₃] <:+: z :: v0 i :: v1 i :: v2 i :: x₃ :: l from
        ⟨[z, v0 i, v1 i], l, rfl⟩).trans hs.isInfix) h23
    obtain _ | ⟨x₄, l⟩ := l; · simp [v3] at ht
    obtain rfl := pair_infix_right_unique hd
      ((show [v3 i, x₄] <:+: z :: v0 i :: v1 i :: v2 i :: v3 i :: x₄ :: l from
        ⟨[z, v0 i, v1 i, v2 i], l, rfl⟩).trans hs.isInfix) h34
    obtain _ | ⟨x₅, l⟩ := l; · simp [v4] at ht
    obtain rfl := pair_infix_right_unique hd
      ((show [v4 i, x₅] <:+: z :: v0 i :: v1 i :: v2 i :: v3 i :: v4 i :: x₅ :: l from
        ⟨[z, v0 i, v1 i, v2 i, v3 i], l, rfl⟩).trans hs.isInfix) h45
    obtain _ | ⟨w, l⟩ := l; · simp [v5] at ht
    have hs' : v5 i :: w :: l <:+ p :=
      (show v5 i :: w :: l <:+ z :: v0 i :: v1 i :: v2 i :: v3 i :: v4 i :: v5 i :: w :: l from
        ⟨[z, v0 i, v1 i, v2 i, v3 i, v4 i], rfl⟩).trans hs
    have hw : [v5 i, w] <:+: p := (show [v5 i, w] <+: v5 i :: w :: l from
      ⟨l, rfl⟩).isInfix.trans hs'.isInfix
    have hne : w ≠ v4 i := fun he => not_pair_infix_swap hd h45 (he ▸ hw)
    exact contract_step hi (List.nodup_cons.mp (hs'.nodup hd)).2 ht
      (exit_near (List.isChain_pair.mp (ha.infix hw)) hne)
      (fun j hij hwf => by
        subst hwf
        exact ih l.length (by simp at hk; omega) j (v5 i) l le_rfl (hb _ hij).2
          (by unfold v5 v1; omega) hs' ht)

private theorem contract {s t n : ℕ} {es : Edges} (hs : s < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (splitGraph s t n es))
    (h : HamiltonianPathUndirectedFeasible (splitGraph s t n es)) :
    ∃ p, IsHamPath n es s t p :=
  contract_blocks (by decide) (by decide) (by omega) (by omega) hw.1 rfl (fun _ => rfl)
    (fun _ h => leaf_one h) (fun _ h => leaf_zero h)
    (fun hq hd ha hm ht => by
      subst hq
      exact contract_tail hd ha rfl ht hm hb _ s 1 _ le_rfl hs (by simp [v1]) ⟨[], rfl⟩ ht) h

/-! ### Unary pre-scans into the graph-coloring transducer -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (delimit_append)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open GraphColoring.Hardness (gad gadget target convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Word := List Bool

private def unaryStep (internal : Bool) (q : Fin 5) (b : Bool) : Fin 5 × Word :=
  if internal then
    if b then (q, if q = 2 then List.replicate 4 false else [])
    else (if q = 0 then 1 else if q = 1 then 2 else 3, [])
  else if b then (q, if q = 2 then [] else List.replicate 6 true)
  else match q with
    | 0 => (1, [true, true, false, false])
    | 1 => (2, List.replicate 7 true ++ [false])
    | 2 => (3, [])
    | 3 => (4, List.replicate 7 true ++ [false])
    | 4 => (3, [true, true, false])

private def unary (internal : Bool) (x : Word) : Word :=
  (if internal then [true, true, false] else [false, true, false]) ++
    scan (unaryStep internal) (fun _ => []) 0 x

private theorem unary_poly (b : Bool) : IsPolyTime (unary b) :=
  polyAppend (polyConst _) (polyScan _ _ _)

private theorem unary_joins (s t n : ℕ) (es : Edges) :
    unary false (Path.encodeP s t n es) = encodeE 0 (joins s t es) := by
  rw [unary, Path.encodeP, encodeE_eq, encodeE_eq,
    scan_run (k := 6) (a := true) (q' := 1) (w := [true, true, false, false]) rfl rfl,
    scan_run (k := 6) (a := true) (q' := 2) (w := List.replicate 7 true ++ [false]) rfl rfl,
    scan_run (k := 0) (a := true) (q' := 3) (w := []) rfl rfl,
    scan_edgeBits (k := 6) (c₁ := 7) (c₂ := 2) (q₂ := 4) rfl rfl rfl rfl]
  simp only [joins, edgeBits, List.flatMap_cons, Nat.zero_mul, List.replicate_zero,
    List.nil_append, v0, v5, List.replicate_add, List.append_assoc, List.cons_append]
  rfl

private theorem unary_links (s t n : ℕ) (es : Edges) :
    unary true (Path.encodeP s t n es) = encodeE 2 (List.replicate (2 * n) (0, 0)) := by
  rw [unary, Path.encodeP, encodeE_eq, encodeE_eq,
    scan_run (k := 0) (a := true) (q' := 1) (w := []) rfl rfl,
    scan_run (k := 0) (a := true) (q' := 2) (w := []) rfl rfl,
    scan_run (k := 4) (a := false) (q' := 3) (w := []) rfl rfl,
    scan_skip (fun b => by cases b <;> rfl), edgeBits_replicate_zero]
  simp only [Nat.zero_mul, List.replicate_zero, List.nil_append, List.append_nil,
    show 2 * (2 * n) = 4 * n by omega]
  rfl

/-! ### Periodic finite-state extraction from gadget frames -/

private inductive Mode | drop | copy | fst | snd
  deriving DecidableEq

private def selStep {k : ℕ} [NeZero k] (mode : Fin k → Mode) :
    Fin k × Bool × Fin 3 → Bool → (Fin k × Bool × Fin 3) × Word
  | (i, false, inner), true =>
    ((i, true, inner), if mode i = .copy then [true] else [])
  | (i, false, _), false =>
    ((i + 1, false, 0), if mode i = .copy || mode i = .snd then [false] else [])
  | (i, true, 0), true =>
    ((i, false, 1), match mode i with
      | .copy => [true] | .fst => [true, true] | _ => [])
  | (i, true, 0), false =>
    ((i, false, 2), match mode i with
      | .copy => [false] | .fst => [true, false] | _ => [])
  | (i, true, 1), b =>
    ((i, false, 0), match mode i with
      | .copy => [b] | .fst => [true, b] | _ => [])
  | (i, true, 2), b =>
    ((i, false, 2), match mode i with
      | .copy => [b] | .snd => [true, b] | _ => [])

private def modeOut (m : Mode) (a c : Word) : Word :=
  match m with
  | .drop => []
  | .copy => delimit (delimit a ++ c)
  | .fst => (delimit a).flatMap fun b => [true, b]
  | .snd => delimit c

private theorem sel_frame {k : ℕ} [NeZero k] (mode : Fin k → Mode) (i : Fin k) (a c r : Word) :
    scan (selStep mode) (fun _ => []) (i, false, 0) (delimit (delimit a ++ c) ++ r) =
      modeOut (mode i) a c ++ scan (selStep mode) (fun _ => []) (i + 1, false, 0) r := by
  have phase2 (c : Word) :
      scan (selStep mode) (fun _ => []) (i, false, 2) (delimit c ++ r) =
        (match mode i with | .copy | .snd => delimit c | _ => []) ++
          scan (selStep mode) (fun _ => []) (i + 1, false, 0) r := by
    induction c with
    | nil => cases h : mode i <;> simp [delimit, scan, selStep, h]
    | cons x c ih =>
      simp only [delimit, List.cons_append, scan, selStep]
      rw [ih]
      cases mode i <;> simp
  have phase1 (a s : Word) :
      scan (selStep mode) (fun _ => []) (i, false, 0)
          ((delimit a).flatMap (fun b => [true, b]) ++ s) =
        (match mode i with
          | .copy | .fst => (delimit a).flatMap fun b => [true, b]
          | _ => []) ++
          scan (selStep mode) (fun _ => []) (i, false, 2) s := by
    induction a with
    | nil => cases h : mode i <;> simp [delimit, scan, selStep, h]
    | cons x a ih =>
      simp only [delimit, List.flatMap_cons, List.cons_append, List.nil_append, scan, selStep]
      rw [ih]
      cases mode i <;> simp
  rw [delimit_append, List.append_assoc, phase1, phase2, ← List.append_assoc]
  cases mode i <;> simp [modeOut, delimit_append]

private def modeJoins : Fin 6 → Mode
  | ⟨0, _⟩ => .fst
  | ⟨5, _⟩ => .snd
  | _ => .drop

private def modeLinks : Fin 12 → Mode
  | ⟨2, _⟩ | ⟨4, _⟩ | ⟨8, _⟩ | ⟨10, _⟩ => .copy
  | ⟨5, _⟩ => .fst
  | ⟨6, _⟩ => .snd
  | _ => .drop

private def selJoins : Word → Word := scan (selStep modeJoins) (fun _ => []) (0, false, 0)
private def selLinks : Word → Word := scan (selStep modeLinks) (fun _ => []) (0, false, 0)

private theorem selJoins_gad (c : ℕ) (es : Edges) :
    selJoins (bitEncode (gad c es)) = bitEncode es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [gad, gadget, List.cons_append, List.nil_append, bitEncode_cons]
    change scan (selStep modeJoins) (fun _ => []) (0, false, 0)
      (delimit (delimit (bitEncode u) ++ bitEncode c) ++
        (delimit (delimit (bitEncode u) ++ bitEncode (c + 1)) ++
        (delimit (delimit (bitEncode c) ++ bitEncode (c + 1)) ++
        (delimit (delimit (bitEncode (c + 2)) ++ bitEncode c) ++
        (delimit (delimit (bitEncode (c + 2)) ++ bitEncode (c + 1)) ++
        (delimit (delimit (bitEncode (c + 2)) ++ bitEncode v) ++
          bitEncode (gad (c + 3) es))))))) = _
    rw [sel_frame, sel_frame, sel_frame, sel_frame, sel_frame, sel_frame]
    change modeOut .fst _ _ ++ ([] ++ ([] ++ ([] ++ ([] ++ (modeOut .snd _ _ ++
      selJoins (bitEncode (gad (c + 3) es))))))) = _
    rw [ih, List.nil_append, List.nil_append, List.nil_append, List.nil_append,
      ← List.append_assoc]
    simp only [modeOut, ← delimit_append]
    rfl

private theorem selLinks_gad (n k : ℕ) :
    selLinks (bitEncode (gad (v0 k) (List.replicate (2 * n) (0, 0)))) =
      bitEncode ((List.range' k n).flatMap links) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hrep : List.replicate (2 * (n + 1)) (0, 0) =
        (0, 0) :: (0, 0) :: List.replicate (2 * n) (0, 0) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ, List.replicate_succ]
    rw [hrep, List.range'_succ, List.flatMap_cons]
    simp only [gad, gadget, List.cons_append, List.nil_append, bitEncode_cons,
      show v0 k + 3 + 3 = v0 (k + 1) by unfold v0; omega]
    change scan (selStep modeLinks) (fun _ => []) (0, false, 0)
      (delimit (delimit (bitEncode 0) ++ bitEncode (v0 k)) ++
        (delimit (delimit (bitEncode 0) ++ bitEncode (v0 k + 1)) ++
        (delimit (delimit (bitEncode (v0 k)) ++ bitEncode (v0 k + 1)) ++
        (delimit (delimit (bitEncode (v0 k + 2)) ++ bitEncode (v0 k)) ++
        (delimit (delimit (bitEncode (v0 k + 2)) ++ bitEncode (v0 k + 1)) ++
        (delimit (delimit (bitEncode (v0 k + 2)) ++ bitEncode 0) ++
        (delimit (delimit (bitEncode 0) ++ bitEncode (v0 k + 3)) ++
        (delimit (delimit (bitEncode 0) ++ bitEncode (v0 k + 3 + 1)) ++
        (delimit (delimit (bitEncode (v0 k + 3)) ++ bitEncode (v0 k + 3 + 1)) ++
        (delimit (delimit (bitEncode (v0 k + 3 + 2)) ++ bitEncode (v0 k + 3)) ++
        (delimit (delimit (bitEncode (v0 k + 3 + 2)) ++ bitEncode (v0 k + 3 + 1)) ++
        (delimit (delimit (bitEncode (v0 k + 3 + 2)) ++ bitEncode 0) ++
          bitEncode (gad (v0 (k + 1)) (List.replicate (2 * n) (0, 0))))))))))))))) = _
    rw [sel_frame, sel_frame, sel_frame, sel_frame, sel_frame, sel_frame,
      sel_frame, sel_frame, sel_frame, sel_frame, sel_frame, sel_frame]
    change [] ++ ([] ++ (modeOut .copy _ _ ++ ([] ++ (modeOut .copy _ _ ++
      (modeOut .fst _ _ ++ (modeOut .snd _ _ ++ ([] ++ (modeOut .copy _ _ ++
      ([] ++ (modeOut .copy _ _ ++ ([] ++
        selLinks (bitEncode (gad (v0 (k + 1)) (List.replicate (2 * n) (0, 0))))))))))))))) = _
    rw [ih (k + 1)]
    simp only [modeOut, List.nil_append, ← List.append_assoc, ← delimit_append,
      bitEncode_eq_flatMap, List.flatMap_append]
    simp only [links, v0, v1, v2, v3, v4, v5, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.add_assoc, List.append_assoc]
    rfl

private def convert (x : Word) : Word :=
  let a := convF (unary true x)
  let b := convF (unary false x)
  delimit (firstFrame a) ++ (selLinks (firstFrame (afterFrame a)) ++
    selJoins (firstFrame (afterFrame b)))

private theorem convert_poly : IsPolyTime convert := by
  have h (b : Bool) := (unary_poly b).comp isPolyTime_convF
  have ha := (((h true).comp polyAfterFrame).comp polyFirstFrame).comp
    (polyScan (selStep modeLinks) (fun _ => []) (0, false, 0))
  have hb := (((h false).comp polyAfterFrame).comp polyFirstFrame).comp
    (polyScan (selStep modeJoins) (fun _ => []) (0, false, 0))
  exact polyPack ((h true).comp polyFirstFrame) (polyAppend ha hb)

private theorem convert_encode (s t n : ℕ) (es : Edges) :
    convert (Path.encodeP s t n es) = bitEncode (splitGraph s t n es) := by
  have enc (m : ℕ) (l : Edges) : bitEncode (target m l) =
      delimit (bitEncode (m + 3 * l.length)) ++ (delimit (bitEncode (gad m l)) ++
        bitEncode (3 : ℕ)) := rfl
  have hl : selLinks (bitEncode (gad 2 (List.replicate (2 * n) (0, 0)))) =
      bitEncode ((List.range n).flatMap links) := by
    rw [List.range_eq_range']
    exact selLinks_gad n 0
  unfold convert
  simp only [unary_links, unary_joins, convF_encodeE, enc, firstFrame_delimit, afterFrame_delimit,
    hl, selJoins_gad, List.length_replicate, show 2 + 3 * (2 * n) = 6 * n + 2 by omega]
  change delimit (bitEncode (6 * n + 2)) ++
      (bitEncode ((List.range n).flatMap links) ++ bitEncode (joins s t es)) =
    delimit (bitEncode (6 * n + 2)) ++ bitEncode ((List.range n).flatMap links ++ joins s t es)
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

/-- **SAT reduces to HAMILTONIAN PATH for bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT39], comment; Krishnamoorthy
(1975); Itai, Papadimitriou and Szwarcfiter (1982). -/
public theorem satDec_polyManyOneRed_hamiltonianPathBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathBipartiteDec := by
  refine ⟨convert ∘ reduceHam, isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht, hd, hb⟩ := ham_range x
  have hw := split_wf hs ht hd hb
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, convert_encode, Bool.eq_iff_iff,
    hamPathDec_encodeP, hamiltonianPathBipartiteDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, hw, true_and]
  exact ⟨fun ⟨_, h⟩ => expand hw h, contract hs hb hw⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBipartite
