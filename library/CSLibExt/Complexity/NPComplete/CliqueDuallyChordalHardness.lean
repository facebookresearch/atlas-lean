/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to CLIQUE on dually chordal graphs

Karp's reduction turns a CNF formula into a graph on the vertices `0, …, n - 1` and a clique size
`k`. We add a vertex `n` adjacent to all the others and ask for a clique of size `k + 1`.

* The new graph is dually chordal: `n` is a maximum neighbour of every vertex, so `0, …, n` is a
  maximum neighbourhood ordering.
* Adding `n` to a clique of `k` vertices of Karp's graph gives one of `k + 1` vertices, and
  removing `n` from a clique of at least `k + 1` vertices leaves at least `k`. A clique of `k`
  vertices also gives `k ≤ n`, so yes-instances go to well-formed instances.
* The new instance lists `n` more edges but writes `n` in binary. Listing them takes polynomial
  time because Karp's instance writes `n` in unary.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE (the parent problem);
A. Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and
maximum neighbourhood orderings", Discrete Applied Mathematics 82(1-3) (1998), 43-77,
doi:10.1016/s0166-218x(97)00125-x (cited by Wikipedia, "Dually chordal graph", for this
result);
A. Leitert, "3-Colourability of dually chordal graphs in linear time", arXiv:1206.0233 (2012),
Section 3 (adding a universal vertex makes any graph dually chordal, which reduces several
NP-complete problems to dually chordal graphs; the idea is credited to Brandstädt et al.);
ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_185` (dually
chordal), problem Clique: NP-complete (note `ref_1504`: the universal-vertex reduction,
communicated by V. Santos).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal

open BitstringEncoding Cslib.Complexity.Karp
open CliqueClawFree (CliqueClawFreeInstance Graph CliqueClawFreeFeasible)
open IndependentSetDuallyChordal (DuallyChordal)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode polyEncode)

variable {k n : ℕ}

/-! ### Graphs whose last vertex is universal -/

section Universal

variable {G : SimpleGraph (Fin (n + 1))}

private theorem duallyChordal_of_isUniversal (h : G.IsUniversal (Fin.last n)) :
    DuallyChordal G := by
  have near (v : Fin (n + 1)) : v = Fin.last n ∨ G.Adj (Fin.last n) v :=
    or_iff_not_imp_left.mpr fun hv => h (Ne.symm hv)
  exact ⟨1, fun i => ⟨Fin.last n, Fin.le_last i, (near i).imp Eq.symm .symm,
    fun _ _ _ l _ _ => near l⟩⟩

-- `G.comap Fin.castSucc` is the graph on the other vertices.
private theorem exists_isClique_iff (h : G.IsUniversal (Fin.last n)) :
    (∃ s : Finset (Fin (n + 1)), k + 1 ≤ s.card ∧ G.IsClique s) ↔
      ∃ s, (G.comap Fin.castSucc).IsNClique k s := by
  constructor
  · rintro ⟨s, hk, hs⟩
    let t : Finset (Fin n) := {i | i.castSucc ∈ s}
    have hst : s ⊆ insert (Fin.last n) (t.map Fin.castSuccEmb) := fun v hv => by
      cases v using Fin.lastCases with
      | last => simp
      | cast i => simpa [t] using hv
    have ht : k ≤ t.card := by
      have := (Finset.card_le_card hst).trans (Finset.card_insert_le _ _)
      rw [Finset.card_map] at this
      omega
    obtain ⟨r, hr, hc⟩ := Finset.exists_subset_card_eq ht
    have mem {i : Fin n} (hi : i ∈ r) : i.castSucc ∈ s := by simpa [t] using hr hi
    exact ⟨r, fun i hi j hj hij => hs (mem hi) (mem hj) ((Fin.castSucc_injective n).ne hij), hc⟩
  · rintro ⟨s, hs⟩
    have := ((hs.map (f := Fin.castSuccEmb)).mono (SimpleGraph.map_comap_le _ _)).insert
      (a := Fin.last n) fun v hv => h (by rintro rfl; simp at hv)
    exact ⟨_, this.card_eq.ge, this.isClique⟩

end Universal

/-! ### The new instance -/

-- Join the new vertex `n` to `0, …, n - 1`.
private def coneEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es ++ (List.range n).map (·, n)

-- The instance for a clique size `k` and a graph on `n` vertices given by its pair bits.
private def target (k n : ℕ) (bits : List Bool) : CliqueClawFreeInstance :=
  (n + 1, coneEdges n (edgesOfBits n bits), k + 1)

private theorem mem_coneEdges {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ coneEdges n es ↔ (a, b) ∈ es ∨ a < n ∧ b = n := by
  simp [coneEdges, eq_comm]

private theorem isUniversal_last (bits : List Bool) :
    (Graph (target k n bits)).IsUniversal (Fin.last n) := fun _ hv =>
  ⟨hv, .inr (mem_coneEdges.mpr (.inr ⟨Fin.val_lt_last hv.symm, rfl⟩))⟩

variable {bits : List Bool}

private theorem wellFormed_target (hk : k ≤ n) : WellFormed (target k n bits) := by
  have increasing (e : ℕ × ℕ) (he : e ∈ coneEdges n (edgesOfBits n bits)) :
      e.1 < e.2 ∧ e.2 < n + 1 := by
    rcases mem_coneEdges.mp he with h | h
    · exact (edge_increasing h).imp_right Nat.lt_succ_of_lt
    · omega
  refine ⟨⟨?_, fun e he => ?_⟩, duallyChordal_of_isUniversal (isUniversal_last bits),
    k.succ_pos, Nat.succ_le_succ hk⟩
  · refine ((pairs_nodup n).sublist (edges_sublist n bits)).append
      (List.nodup_range.map fun _ _ h => (Prod.mk.inj h).1) fun e he he' => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp he'
    exact (edge_increasing he).2.false
  · have h := increasing e he
    exact ⟨h.1.trans h.2, h.2, h.1.ne, fun hr => h.1.not_gt (increasing _ hr).1⟩

private theorem comap_target (hb : bits.length = (pairs n).length) :
    (Graph (target k n bits)).comap Fin.castSucc = toGraph n bits := by
  ext i j
  wlog h : i < j generalizing i j
  · rcases (not_lt.mp h).eq_or_lt with rfl | h
    · simp
    · rw [SimpleGraph.adj_comm, this j i h, SimpleGraph.adj_comm]
  have hr : (j.val, i.val) ∉ edgesOfBits n bits := fun hr => h.not_gt (edge_increasing hr).1
  simp [Graph, target, edgeGraph, toGraph, mem_coneEdges, h.ne, i.isLt.ne, j.isLt.ne, hr,
    mem_edges hb h j.isLt]

private theorem accepts_target_iff (hb : bits.length = (pairs n).length) :
    cliqueDuallyChordalDec (bitEncode (target k n bits)) = true ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  have hf : CliqueClawFreeFeasible (target k n bits) ↔ ∃ s, (toGraph n bits).IsNClique k s := by
    rw [← comap_target (k := k) hb]
    exact exists_isClique_iff (isUniversal_last bits)
  simp only [cliqueDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq, hf]
  refine ⟨And.right, fun ⟨s, hs⟩ => ⟨wellFormed_target ?_, s, hs⟩⟩
  simpa [hs.card_eq] using s.card_le_univ

/-! ### The reduction -/

/-- **SAT reduces to CLIQUE on dually chordal graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brandstädt, Chepoi and Dragan (1998); Leitert (2012); ISGCI
(`gc_185`); Garey and Johnson (1979), [GT19] (parent problem). -/
public theorem satDec_polyManyOneRed_cliqueDuallyChordal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueDuallyChordalDec := by
  have karp (x : List Bool) : ∃ k n bits, bits.length = (pairs n).length ∧
      reduceClique x = encodeKG k n bits := by
    unfold reduceClique
    cases Cslib.CookLevin.decodeCNF x with
    | none => exact ⟨1, 0, [], rfl, rfl⟩
    | some φ => exact ⟨φ.length, (occs φ).length, cliqueBits φ, List.length_map _, rfl⟩
  choose k n bits hb hx using karp
  -- The converter writes the edge list of Karp's graph, and a last field that is not needed here.
  have hG : PolyRaw fun x => (n x, edgesOfBits (n x) (bits x), k x, (k x).choose 2) := by
    refine .of_bits (polyDecode ?_)
    convert isPolyTime_reduceClique.comp isPolyTime_cliqueToDensest using 2 with x
    simp [cliqueToDensest, hx, hb]
  have hn : PolyRaw n := hG.comp .fst
  -- Karp's instance writes `n x` in unary, so its length bounds `n x`.
  have hr : PolyRaw fun x => List.range (n x) := by
    obtain ⟨p, hp⟩ := isPolyTime_reduceClique.length_bound
    refine hn.range p fun x => ?_
    calc
      n x ≤ (reduceClique x).length := by simp [hx, encodeKG]; omega
      _ ≤ p.eval x.length := hp x
      _ ≤ p.eval (bitEncode x).length :=
        TM2Composition.eval_mono p (PolyRaw.length_le_encode_list x)
  have hE : PolyRaw fun x => coneEdges (n x) (edgesOfBits (n x) (bits x)) :=
    (hG.comp (.comp .snd .fst)).append
      (.listMap (f := fun x i => (i, n x)) hr (.pair .snd (.comp .fst hn)))
  have hk : PolyRaw k := hG.comp (.comp .snd (.comp .snd .fst))
  refine ⟨fun x => bitEncode (target (k x) (n x) (bits x)),
    ((hn.comp .succ).pair (hE.pair (hk.comp .succ))).isPolyTime.comp polyEncode, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, hx, Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true,
    and_iff_right (hb x), accepts_target_iff (hb x)]

end MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal
