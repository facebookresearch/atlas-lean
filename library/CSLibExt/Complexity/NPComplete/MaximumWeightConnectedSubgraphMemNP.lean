/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameHelpers
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# MAXIMUM WEIGHT CONNECTED SUBGRAPH belongs to NP

This module proves `maximumWeightConnectedSubgraph_mem_NP`. An instance `(n, E, W, (B₁, B₂))` has
the weights `w(v) = a_v - b_v` for `W = ((a₀, b₀), …)` and the bound `B₁ - B₂`. A certificate has
two parts.

* A certificate of GRAPH COLORING for the instance `(n, E, n)`, checked by the verifier
  `GraphColoring.Verification.gcCheck`. Both problems define well-formed edge lists alike, and
  every graph on `n` vertices is `n`-colorable, so `(n, E, n)` is a yes-instance of GRAPH COLORING
  exactly when the edge list is well formed (`gc_complete`, `gc_sound`). The weight list must
  also have `n` entries, which `entriesVerify` checks.
* A nonempty list of entries `(v, p, d, A, B)`, one for each vertex `v` of a vertex set `S`. The
  first entry is the root. Every other entry has a parent `p`: the vertex of an entry of smaller
  depth `d`, joined to `v` by an edge. Following parents reaches the root inside `S`, so the
  subgraph induced on `S` is connected. The running sums `A` and `B` are `B₂` plus the sum of `a_u`
  and `B₁` plus the sum of `b_u` over the vertices `u` of the entries up to this one. Over all
  entries, `B₁ + ∑_{v ∈ S} b_v ≤ B₂ + ∑_{v ∈ S} a_v`.

The check of the entries, `check`, is a list program on the decoded instance and the decoded list
of entries. `check_sound` and `check_complete` relate it to the problem: a passing list on a
well-formed instance gives a connected vertex set of weight at least the bound, and such a vertex
set gives a passing list, with the distance to the root in the induced subgraph as depth and, for
every other vertex, a neighbour one step closer to the root as parent. `polyRaw_check` shows that
`check`, together with the length test on the weight list, is raw polynomial-time
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`), so running it on the decoded pair is
polynomial-time on bit strings that need not be canonical encodings. For a bit string `x` that
decodes to a well-formed yes-instance, `verify_complete` builds an accepted certificate of at most
`300 (|x| + 1)²` bits.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameHelpers (fld₀ fld₁ fld₂)

/-! ### The check on decoded instances -/

/-- An entry `(v, p, d, A, B)` stores a vertex, its parent (ignored for the root), its depth,
and the two running sums. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The list of vertex entries in a MAXIMUM WEIGHT CONNECTED SUBGRAPH certificate. -/
abbrev Certificate := List Entry

-- The positive and the negative part of the weight of the vertex `v`.
private def pos (W : List (ℕ × ℕ)) (v : ℕ) : ℕ := (W.getD v (0, 0)).1

private def neg (W : List (ℕ × ℕ)) (v : ℕ) : ℕ := (W.getD v (0, 0)).2

-- An edge of `E` joins the vertex of the entry `e` and its parent.
private def joined (E : List (ℕ × ℕ)) (e : Entry) : Bool :=
  E.any fun f => (decide (f.1 = e.1) && decide (f.2 = e.2.1)) ||
    (decide (f.1 = e.2.1) && decide (f.2 = e.1))

-- Some entry of `C` has the parent of `e` as its vertex and a smaller depth than `e`.
private def hasParent (C : Certificate) (e : Entry) : Bool :=
  C.any fun f => decide (f.1 = e.2.1) && decide (f.2.2.1 < e.2.2.1)

-- The entry `e` has its vertex below `n`, and that vertex is the root, the vertex of the first
-- entry of `C`, or `e` has a parent joined to it by an edge.
private def entryOk (n : ℕ) (E : List (ℕ × ℕ)) (C : Certificate) (e : Entry) : Bool :=
  decide (e.1 < n) &&
    (decide (e.1 = (C.map Prod.fst).headD 0) || (hasParent C e && joined E e))

-- The running sums of the entry `p.1` at position `p.2`: `b₂` and `b₁` plus the weight parts of the
-- vertices in `L` up to that position.
private def sumsOk (W : List (ℕ × ℕ)) (b₁ b₂ : ℕ) (L : List ℕ) (p : Entry × ℕ) : Bool :=
  decide (p.1.2.2.2.1 = b₂ + ((L.take (p.2 + 1)).map fun v => pos W v).sum) &&
    decide (p.1.2.2.2.2 = b₁ + ((L.take (p.2 + 1)).map fun v => neg W v).sum)

-- The check of a list of entries against a decoded instance `(n, E, W, (B₁, B₂))`: there is an
-- entry, no vertex repeats, the vertices weigh at least the bound, and every entry passes
-- `entryOk` and `sumsOk`.
private def check (i : MaximumWeightConnectedSubgraphInstance) (C : Certificate) : Bool :=
  !C.isEmpty && decide (C.map Prod.fst).Nodup &&
    decide (i.2.2.2.1 + ((C.map Prod.fst).map fun v => neg i.2.2.1 v).sum ≤
      i.2.2.2.2 + ((C.map Prod.fst).map fun v => pos i.2.2.1 v).sum) &&
    (C.all fun e => entryOk i.1 i.2.1 C e) &&
    C.zipIdx.all fun p => sumsOk i.2.2.1 i.2.2.2.1 i.2.2.2.2 (C.map Prod.fst) p

-- For a list `L` without repetition whose elements are the vertices of `S`, the set `S` weighs at
-- least the bound `B₁ - B₂` exactly when `B₁` plus the negative parts along `L` is at most `B₂`
-- plus the positive parts.
private theorem bound_le_iff {i : MaximumWeightConnectedSubgraphInstance} {S : Finset (Fin i.1)}
    {L : List ℕ} (hS : S.map Fin.valEmbedding = L.toFinset) (hL : L.Nodup) :
    bound i ≤ ∑ v ∈ S, weight i v ↔ i.2.2.2.1 + (L.map fun v => neg i.2.2.1 v).sum ≤
      i.2.2.2.2 + (L.map fun v => pos i.2.2.1 v).sum := by
  have h : ∀ f : ℕ → ℕ, (L.map f).sum = ∑ v ∈ S, f v := fun f => by
    rw [← List.sum_toFinset f hL, ← hS, Finset.sum_map]
    rfl
  have hw : ∑ v ∈ S, weight i v =
      ((∑ v ∈ S, pos i.2.2.1 v : ℕ) : ℤ) - (∑ v ∈ S, neg i.2.2.1 v : ℕ) := by
    simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [h, h, hw, bound]
  omega

private theorem adj_iff {i : MaximumWeightConnectedSubgraphInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  Iff.rfl

/-- **Soundness.** On a well-formed instance, a passing list of entries gives a vertex set that
induces a connected subgraph of weight at least the bound: the vertices of the entries. -/
private theorem check_sound {i : MaximumWeightConnectedSubgraphInstance} (hw : WellFormed i)
    {C : Certificate} (h : check i C = true) :
    ∃ S : Finset (Fin i.1), ((Graph i).induce (S : Set (Fin i.1))).Connected ∧
      C.length = S.card ∧ S.map Fin.valEmbedding = (C.map Prod.fst).toFinset ∧
      bound i ≤ ∑ v ∈ S, weight i v := by
  classical
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  cases C with
  | nil => simp [check] at h
  | cons e₀ C' =>
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hnd⟩, hsum⟩, hent⟩, -⟩ := h
  have hhead : ((e₀ :: C').map Prod.fst).headD 0 = e₀.1 := rfl
  generalize hC : e₀ :: C' = C at hnd hsum hent hhead ⊢
  have he₀ : e₀ ∈ C := hC ▸ List.mem_cons_self
  have hlt : ∀ e ∈ C, e.1 < n := fun e he => by
    have := hent e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ C.map Prod.fst
  have hmemS : ∀ e ∈ C, ∀ he : e.1 < n, (⟨e.1, he⟩ : Fin n) ∈ S := fun e he _ => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
    exact ⟨e, he, rfl⟩
  refine ⟨S, ?_, ?_⟩
  · let G := (Graph (n, E, W, b₁, b₂)).induce (S : Set (Fin n))
    let r : S := ⟨⟨e₀.1, hlt e₀ he₀⟩, hmemS e₀ he₀ _⟩
    have hreach : ∀ e (he : e ∈ C) (hen : e.1 < n),
        G.Reachable r ⟨⟨e.1, hen⟩, hmemS e he hen⟩ := by
      intro e he
      induction hd : e.2.2.1 using Nat.strong_induction_on generalizing e with
      | _ d ih =>
        intro hen
        have hok := hent e he
        simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, hhead] at hok
        rcases hok.2 with hroot | ⟨hpar, hjoin⟩
        · have : (⟨⟨e.1, hen⟩, hmemS e he hen⟩ : S) = r := by
            apply Subtype.ext; apply Fin.ext; simp [r, hroot]
          rw [this]
        · simp only [hasParent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpar
          obtain ⟨f, hf, hfv, hfd⟩ := hpar
          simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hjoin
          obtain ⟨g, hg, hg'⟩ := hjoin
          have hfn : f.1 < n := hlt f hf
          have hrf := ih f.2.2.1 (hd ▸ hfd) f hf rfl hfn
          have hne : g.1 ≠ g.2 := (hw.1.2 g hg).2.2.1
          have hadj : G.Adj ⟨⟨e.1, hen⟩, hmemS e he hen⟩ ⟨⟨f.1, hfn⟩, hmemS f hf hfn⟩ := by
            change (Graph (n, E, W, b₁, b₂)).Adj ⟨e.1, hen⟩ ⟨f.1, hfn⟩
            rw [adj_iff]
            refine ⟨fun h => hne ?_, ?_⟩
            · have := congrArg Fin.val h
              dsimp only at this
              omega
            · dsimp only
              rcases hg' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
              · exact Or.inl ((show (e.1, f.1) = g from Prod.ext h₁.symm (hfv.trans h₂.symm)) ▸ hg)
              · exact Or.inr ((show (f.1, e.1) = g from Prod.ext (hfv.trans h₁.symm) h₂.symm) ▸ hg)
          exact hrf.trans hadj.symm.reachable
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨r⟩⟩
    have hu : ∀ w : S, G.Reachable r w := by
      rintro ⟨⟨a, ha⟩, haS⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at haS
      obtain ⟨e, he, rfl⟩ := haS
      exact hreach e he ha
    exact (hu u).symm.trans (hu v)
  · -- The weight of `S`.
    have hS : S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S,
        Fin.valEmbedding_apply, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨v, ⟨e, he, hev⟩, rfl⟩
        exact ⟨e, he, hev⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨⟨e.1, hlt e he⟩, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨?_, hS, (bound_le_iff hS hnd).mpr hsum⟩
    simpa [List.toFinset_card_of_nodup hnd] using (congrArg Finset.card hS).symm

/-! ### Completeness -/

/-- **Completeness.** A vertex set that induces a connected subgraph of weight at least the bound
`B₁ - B₂` gives a passing list of entries, one for each vertex of the set, whose vertices, parents
and depths are below `n` and whose running sums are at most `B₂` and `B₁` plus the sums of the
weight parts over the set. -/
private theorem check_complete {i : MaximumWeightConnectedSubgraphInstance}
    {S : Finset (Fin i.1)} (hconn : ((Graph i).induce (S : Set (Fin i.1))).Connected)
    (hsum : bound i ≤ ∑ v ∈ S, weight i v) :
    ∃ C : Certificate, check i C = true ∧ C.length = S.card ∧
      S.map Fin.valEmbedding = (C.map Prod.fst).toFinset ∧
      (∀ e ∈ C, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2.1 < i.1) ∧
      ∀ e ∈ C, e.2.2.2.1 ≤ i.2.2.2.2 + ((C.map Prod.fst).map (pos i.2.2.1)).sum ∧
        e.2.2.2.2 ≤ i.2.2.2.1 + ((C.map Prod.fst).map (neg i.2.2.1)).sum := by
  classical
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  change Finset (Fin n) at S
  let G := (Graph (n, E, W, b₁, b₂)).induce (S : Set (Fin n))
  let ws : List S := (Finset.univ : Finset S).toList
  have hmem : ∀ w, w ∈ ws := fun w => Finset.mem_toList.mpr (Finset.mem_univ w)
  obtain ⟨w₀⟩ := hconn.nonempty
  have hne : ws ≠ [] := List.ne_nil_of_mem (hmem w₀)
  let r : S := ws.head hne
  have hcloser : ∀ w : S, w ≠ r → ∃ u, G.Adj w u ∧ G.dist u r < G.dist w r := by
    intro w hw
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent (G := G) hconn hw
    exact ⟨p, hp, by
      rw [SimpleGraph.dist_comm (u := p), SimpleGraph.dist_comm (u := w)]; omega⟩
  let par : S → S := fun w =>
    if hw : w ≠ r then Classical.choose (hcloser w hw) else w
  let dep : S → ℕ := fun w => G.dist w r
  have hpar : ∀ w, w ≠ r → G.Adj w (par w) ∧ dep (par w) < dep w := by
    intro w hw
    simp only [par, dep, dite_eq_left hw]
    exact Classical.choose_spec (hcloser w hw)
  have hdep : ∀ w, dep w < n := by
    intro w
    obtain ⟨p, hp, hl⟩ := (hconn.preconnected w r).exists_path_of_dist
    have h₁ : p.length < Fintype.card (S : Set (Fin n)) := hp.length_lt
    have h₂ : Fintype.card (S : Set (Fin n)) ≤ n :=
      (Fintype.card_le_of_injective (fun v : (S : Set (Fin n)) => v.val)
        Subtype.val_injective).trans (by simp)
    change G.dist w r < n
    exact lt_of_eq_of_lt hl.symm (lt_of_lt_of_le h₁ h₂)
  let L : List ℕ := ws.map fun w => w.val.val
  have hL : L.Nodup := (Finset.nodup_toList _).map
    (Fin.val_injective.comp Subtype.val_injective)
  have hS : S.map Fin.valEmbedding = L.toFinset := by
    ext a
    simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, List.mem_map, L]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, hmem _, rfl⟩
    · rintro ⟨w, -, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
  let g : ℕ → S → Entry := fun k w => (w.val.val, (par w).val.val, dep w,
    b₂ + ((L.take (k + 1)).map fun v => pos W v).sum,
    b₁ + ((L.take (k + 1)).map fun v => neg W v).sum)
  let C : Certificate := ws.mapIdx g
  have hCL : C.map Prod.fst = L := List.ext_getElem? fun k => by simp [C, L, g]
  have hCe : ∀ e ∈ C, ∃ k w, e = g k w := fun e he => by
    obtain ⟨k, _, rfl⟩ := List.mem_mapIdx.mp he
    exact ⟨k, _, rfl⟩
  have hhead : L.headD 0 = r.val.val := by
    simp only [L, r, List.headD_eq_head?_getD, List.head?_map, List.head?_eq_some_head hne,
      Option.map_some, Option.getD_some]
  refine ⟨C, ?_, ?_, by rw [hCL, hS], ?_, ?_⟩
  · -- the check passes
    simp only [check, hCL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by simp [C, hne], hL⟩, (bound_le_iff hS hL).mp hsum⟩, fun e he => ?_⟩, ?_⟩
    · obtain ⟨k, u, rfl⟩ := hCe e he
      simp only [entryOk, hCL, hhead, g, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨u.val.isLt, ?_⟩
      by_cases hu : u = r
      · exact .inl (by rw [hu])
      · obtain ⟨hadj, hd⟩ := hpar u hu
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hmem (par u))
        refine .inr ⟨?_, ?_⟩
        · simp only [hasParent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨_, List.mem_mapIdx.mpr ⟨j, hj, rfl⟩, by simp only [hje, g],
            by simpa only [hje, g]⟩
        · simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          have hadj' := (adj_iff (i := (n, E, W, b₁, b₂))).mp (SimpleGraph.induce_adj.mp hadj)
          rcases hadj'.2 with h | h
          · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨e, k⟩ he
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_mapIdx, Option.map_eq_some_iff] at he
      dsimp only at he
      obtain ⟨w, -, rfl⟩ := he
      simp [sumsOk, g]
  · simp [C, ws]
  · intro e he
    obtain ⟨k, u, rfl⟩ := hCe e he
    exact ⟨u.val.isLt, (par u).val.isLt, hdep u⟩
  · intro e he
    obtain ⟨k, u, rfl⟩ := hCe e he
    rw [hCL]
    have h : ∀ f : ℕ → ℕ, ((L.take (k + 1)).map f).sum ≤ (L.map f).sum := fun f =>
      ((List.take_sublist _ _).map f).sum_le_sum fun _ _ => Nat.zero_le _
    exact ⟨Nat.add_le_add_left (h _) _, Nat.add_le_add_left (h _) _⟩

/-! ### The check is polynomial-time -/

-- On decoded values, the test that there is one weight per vertex and `check` are raw
-- polynomial-time.
attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check :
    PolyRaw fun z : MaximumWeightConnectedSubgraphInstance × Certificate =>
      decide (z.1.2.2.1.length = z.1.1) && check z.1 z.2 := by
  simp only [check, entryOk, sumsOk, hasParent, joined, pos, neg, ← List.dedup_eq_self]
  fun_prop

/-! ### Reading raw bit strings -/

-- The last fields of a raw tuple `delimit t₀ ++ delimit t₁ ++ delimit t₂ ++ delimit t₃ ++ t₄`
-- (an instance `(n, E, W, B₁, B₂)`), after `fld₀`, `fld₁`, `fld₂`.
private def fld₃ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame q)))

private def fld₄ (q : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame q)))

/-- A bit string decoding to a list is a concatenation of delimited frames whose payloads
decode to the corresponding list elements, in order. -/
theorem frames_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {C : List α}
    (h : bitDecode (α := List α) w = some C) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem fields_of_decode {α β γ δ ε : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] [BitstringEncoding ε] {q : List Bool} {a : α}
    {b : β} {c : γ} {d : δ} {e : ε} (h : bitDecode q = some (a, b, c, d, e)) :
    bitDecode (fld₀ q) = some a ∧ bitDecode (fld₁ q) = some b ∧ bitDecode (fld₂ q) = some c ∧
      bitDecode (fld₃ q) = some d ∧ bitDecode (fld₄ q) = some e := by
  obtain ⟨h₀, k₁⟩ := decode_pair_fields h
  obtain ⟨h₁, k₂⟩ := decode_pair_fields k₁
  obtain ⟨h₂, k₃⟩ := decode_pair_fields k₂
  obtain ⟨h₃, h₄⟩ := decode_pair_fields k₃
  exact ⟨h₀, h₁, h₂, h₃, h₄⟩

/-! ### Binary addition is polynomial-time to check -/

-- `a + b = c` on raw payloads, decided by the SUBSET-SUM verifier on the numbers `a` and `b`, the
-- target `c` and the mask that selects both numbers.
/-- Equality of a sum of two binary naturals to a third is testable in polynomial time on
polynomial-time payloads, including non-canonical encodings. -/
theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hin
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

/-! ### Well-formedness through GRAPH COLORING -/

-- The well-formedness of the edge list is left to the sparse GRAPH COLORING verifier: a raw
-- instance `(n, E, W, B₁, B₂)` goes to the raw instance `(n, E, n)` of GRAPH COLORING, which is a
-- yes-instance exactly when the edge list is well formed, since every graph on `n` vertices is
-- `n`-colorable.

-- The raw GRAPH COLORING instance `(n, E, n)` of a raw instance `(n, E, W, B₁, B₂)`.
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem reduce_decode {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (i.1, i.2.1, i.1) := by
  obtain ⟨n, E, rest⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, t, rfl, hq, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [reduce, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hp, hq, Option.map_some]

private theorem length_reduce_le (x : List Bool) : (reduce x).length ≤ 2 * x.length + 2 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  simp only [reduce, List.length_append, length_delimit]
  omega

-- A well-formed edge list gives a yes-instance of GRAPH COLORING.
private theorem gc_complete {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  unfold GraphColoring.graphColoringDec
  rw [reduce_decode hx]
  simp only [decide_eq_true_eq]
  refine ⟨hw.1, ?_⟩
  unfold GraphColoring.GraphColoringFeasible
  simpa using (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype

-- A passing certificate of GRAPH COLORING gives a well-formed edge list.
private theorem gc_sound {x w : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i)
    (h : GraphColoring.Verification.gcCheck (reduce x) w = true) :
    GraphColoring.WellFormed (i.1, i.2.1, i.1) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [reduce_decode hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none =>
    rw [hw] at h
    exact absurd h (by simp)
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier -/

-- The check of the entries: the instance and the list of entries decode, there is one weight per
-- vertex, and `check` passes.
private def entriesVerify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumWeightConnectedSubgraphInstance × Certificate)
    (delimit q.1 ++ q.2)).elim false fun z => decide (z.1.2.2.1.length = z.1.1) && check z.1 z.2

private theorem entriesVerify_iff {x w : List Bool} : entriesVerify (x, w) = true ↔
    ∃ i C, bitDecode x = some i ∧ bitDecode w = some C ∧ i.2.2.1.length = i.1 ∧
      check i C = true := by
  rw [entriesVerify, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit]
  cases hx : bitDecode (α := MaximumWeightConnectedSubgraphInstance) x <;>
    cases hw : bitDecode (α := Certificate) w <;> simp [hx, hw]

private theorem polyEntriesVerify : IsPolyTime entriesVerify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hp : IsPolyTime fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => by
        simp only [PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit,
          afterFrame_delimit, Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  exact hp.comp (PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list cp) (polyCanonical_prod (polyCanonical_list cp) cp)))
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        polyCanonical_nat (polyCanonical_prod polyCanonical_nat cp)))))
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list dp) (polyDecodable_prod (polyDecodable_list dp) dp)))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod polyDecodable_nat dp)))))
    polyRaw_check false)

/-- The verifier for MAXIMUM WEIGHT CONNECTED SUBGRAPH. The first frame of the witness
certifies the edge list via GRAPH COLORING; the remaining frames are the vertex entries. -/
def verify (q : List Bool × List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    entriesVerify (q.1, afterFrame q.2)

-- Mapping the second component of an encoded pair is polynomial-time.
private theorem polySnd {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun q : List Bool × List Bool => (q.1, g q.2) :=
  (isPolyTime_swap.comp hg.map_fst).comp isPolyTime_swap

/-- The verifier for MAXIMUM WEIGHT CONNECTED SUBGRAPH runs in polynomial time. -/
theorem polyVerify : IsPolyTime verify :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair
    ((polyReduce.map_fst.comp (polySnd polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck)
    ((polySnd polyAfterFrame).comp polyEntriesVerify)

/-! ### The length of the certificate that completeness builds -/

/-- A decoded natural takes at most one bit more than the input payload. -/
theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Each weight part of a decoded list of weights has at most as many bits as the raw list.
private theorem size_weight_le {r : List Bool} {W : List (ℕ × ℕ)} (hW : bitDecode r = some W)
    (v : ℕ) : (pos W v).size ≤ r.length ∧ (neg W v).size ≤ r.length := by
  have hpart : ∀ q (a : ℕ × ℕ), bitDecode q = some a → a.1.size ≤ q.length ∧
      a.2.size ≤ q.length := by
    intro q a hq
    obtain ⟨p, t, rfl, hp, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hq
    have h₁ := size_decodeNat_le p
    have h₂ := size_decodeNat_le t
    rw [Option.some.inj hp] at h₁
    rw [Option.some.inj ht] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have h₁ := sum_le_of_decode (fun a : ℕ × ℕ => a.1.size) (fun q a hq => (hpart q a hq).1) hW
  have h₂ := sum_le_of_decode (fun a : ℕ × ℕ => a.2.size) (fun q a hq => (hpart q a hq).2) hW
  by_cases hv : v < W.length
  · have hm : W[v] ∈ W := List.getElem_mem hv
    simp only [pos, neg, List.getD_eq_getElem _ _ hv]
    exact ⟨(List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1.size) hm)).trans h₁,
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.2.size) hm)).trans h₂⟩
  · simp [pos, neg, List.getElem?_eq_none (not_lt.mp hv)]

theorem length_encode_list_le {α : Type} [BitstringEncoding α] (m : ℕ) :
    ∀ C : List α, (∀ e ∈ C, (bitEncode e).length ≤ m) →
      (bitEncode C).length ≤ C.length * (2 * m + 1)
  | [], _ => by simp only [List.length_nil, Nat.zero_mul]; rfl
  | e :: C, h => by
    have he := h e List.mem_cons_self
    have hC := length_encode_list_le m C fun f hf => h f (List.mem_cons_of_mem _ hf)
    change (delimit (bitEncode e) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_certificate_le {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {C : Certificate} (hlen : C.length ≤ i.1)
    (hb : ∀ e ∈ C, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2.1 < i.1)
    (hs : ∀ e ∈ C, e.2.2.2.1 ≤ i.2.2.2.2 + ((C.map Prod.fst).map (pos i.2.2.1)).sum ∧
      e.2.2.2.2 ≤ i.2.2.2.1 + ((C.map Prod.fst).map (neg i.2.2.1)).sum) :
    (bitEncode C).length ≤ x.length * (24 * x.length + 27) := by
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  obtain ⟨hn, -, hW, hb₁, hb₂⟩ := fields_of_decode hx
  dsimp only at hlen hb hs
  have f₁ := length_frames x
  have f₂ := length_frames (afterFrame x)
  have f₃ := length_frames (afterFrame (afterFrame x))
  have f₄ := length_frames (afterFrame (afterFrame (afterFrame x)))
  have hl₂ : (fld₂ x).length ≤ x.length := by simp only [fld₂]; omega
  have hnL : n ≤ x.length := by
    have h := (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hW).trans hl₂
    have hWn : W.length = n := hw.2
    omega
  have hns : n.size ≤ x.length + 1 := by
    have := size_decodeNat_le (fld₀ x)
    rw [Option.some.inj hn] at this
    simp only [fld₀] at this
    omega
  have hb₁s : b₁ < 2 ^ (x.length + 1) := by
    have := size_decodeNat_le (fld₃ x)
    rw [Option.some.inj hb₁] at this
    exact Nat.size_le.mp (by simp only [fld₃] at this; omega)
  have hb₂s : b₂ < 2 ^ (x.length + 1) := by
    have := size_decodeNat_le (fld₄ x)
    rw [Option.some.inj hb₂] at this
    exact Nat.size_le.mp (by simp only [fld₄] at this; omega)
  have hsum : ∀ f : ℕ → ℕ, (∀ v, (f v).size ≤ (fld₂ x).length) →
      ((C.map Prod.fst).map f).sum ≤ x.length * 2 ^ x.length := by
    intro f hf
    have h := List.sum_le_length_nsmul ((C.map Prod.fst).map f) (2 ^ x.length) fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact (Nat.size_le.mp ((hf v).trans hl₂)).le
    simp only [List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (hlen.trans hnL))
  have hpow : x.length * 2 ^ x.length + 2 ^ (x.length + 1) ≤ 2 ^ (2 * x.length + 1) := by
    have h := Nat.mul_le_mul_right (2 ^ x.length) (Nat.lt_two_pow_self (n := x.length + 1))
    rw [← pow_add, show x.length + 1 + x.length = 2 * x.length + 1 by ring] at h
    rw [pow_succ]
    nlinarith
  have hentry : ∀ e ∈ C, (bitEncode e).length ≤ 12 * x.length + 13 := by
    intro e he
    obtain ⟨hv, hp, hd⟩ := hb e he
    obtain ⟨hA, hB⟩ := hs e he
    have hA' : e.2.2.2.1.size ≤ 2 * x.length + 1 := Nat.size_le.mpr (by
      have := hsum (pos W) fun v => (size_weight_le hW v).1
      omega)
    have hB' : e.2.2.2.2.size ≤ 2 * x.length + 1 := Nat.size_le.mpr (by
      have := hsum (neg W) fun v => (size_weight_le hW v).2
      omega)
    have hv' := Nat.size_le_size hv.le
    have hp' := Nat.size_le_size hp.le
    have hd' := Nat.size_le_size hd.le
    obtain ⟨v, p, d, A, B⟩ := e
    change (delimit (bitEncode v) ++ (delimit (bitEncode p) ++ (delimit (bitEncode d) ++
      (delimit (bitEncode A) ++ bitEncode B)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at hA' hB' hv' hp' hd'
    omega
  have h := length_encode_list_le _ C hentry
  exact h.trans (Nat.mul_le_mul (hlen.trans hnL) (by omega))

/-- For each connected vertex set meeting the weight bound on a well-formed decoded instance,
there is a passing witness of length at most `300 (|x| + 1)²` whose entries list exactly that
set, once per vertex. -/
theorem verify_complete {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {S : Finset (Fin i.1)}
    (hconn : ((Graph i).induce (S : Set (Fin i.1))).Connected)
    (hsum : bound i ≤ ∑ v ∈ S, weight i v) :
    ∃ (w : List Bool) (C : Certificate), w.length ≤ 300 * (x.length + 1) ^ 2 ∧
      verify (x, w) = true ∧ bitDecode (afterFrame w) = some C ∧ C.length = S.card ∧
      S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
  obtain ⟨w₁, hw₁, hg⟩ :=
    (GraphColoring.Verification.graphColoringDec_iff (reduce x)).1 (gc_complete hx hw)
  obtain ⟨C, hC, hlen, hS, hb, hs⟩ := check_complete hconn hsum
  refine ⟨delimit w₁ ++ bitEncode C, C, ?_, ?_, by simp, hlen, hS⟩
  · have hle : C.length ≤ i.1 := by rw [hlen]; simpa using Finset.card_le_univ S
    have hc := length_certificate_le hx hw hle hb hs
    have hr := length_reduce_le x
    rw [GraphColoring.Verification.eval_witnessBound] at hw₁
    have hw₁' : w₁.length ≤ 15 * (2 * x.length + 3) ^ 2 :=
      hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    simp only [List.length_append, length_delimit]
    nlinarith
  · have he := entriesVerify_iff.mpr ⟨i, C, hx, bitDecode_bitEncode C, hw.2, hC⟩
    simp [verify, hg, he]

/-- A passing witness decodes after its first frame to entries listing a connected vertex set
once per vertex. The instance decodes, is well formed and the set meets the weight bound. -/
theorem verify_sound {x w : List Bool} (hv : verify (x, w) = true) :
    ∃ (i : MaximumWeightConnectedSubgraphInstance) (S : Finset (Fin i.1)) (C : Certificate),
      bitDecode x = some i ∧ WellFormed i ∧ ((Graph i).induce (S : Set (Fin i.1))).Connected ∧
      bound i ≤ ∑ v ∈ S, weight i v ∧ bitDecode (afterFrame w) = some C ∧ C.length = S.card ∧
      S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
  rw [verify, Bool.and_eq_true] at hv
  obtain ⟨i, C, hx, hC, hW, hc⟩ := entriesVerify_iff.mp hv.2
  have hwf : WellFormed i := ⟨gc_sound hx hv.1, hW⟩
  obtain ⟨S, hconn, hlen, hS, hsum⟩ := check_sound hwf hc
  exact ⟨_, S, C, hx, hwf, hconn, hsum, hC, hlen, hS⟩

/-- **MAXIMUM WEIGHT CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumWeightConnectedSubgraph_mem_NP :
    maximumWeightConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := MaximumWeightConnectedSubgraphInstance) x with
    | none => simp [maximumWeightConnectedSubgraphDec, hx]
    | some i =>
      simp only [maximumWeightConnectedSubgraphDec, hx, decide_eq_true_eq]
      rintro ⟨hw, S, hconn, hsum⟩
      obtain ⟨w, _, hlen, hv, -⟩ := verify_complete hx hw hconn hsum
      exact ⟨w, by simpa using hlen, hv⟩
  · rintro ⟨w, -, hv⟩
    obtain ⟨i, S, _, hx, hw, hconn, hsum, -⟩ := verify_sound hv
    simp only [maximumWeightConnectedSubgraphDec, hx, decide_eq_true_eq]
    exact ⟨hw, S, hconn, hsum⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
