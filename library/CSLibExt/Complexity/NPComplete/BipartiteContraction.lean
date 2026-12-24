/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BipartiteContractionDefs
public import CSLibExt.Complexity.NPComplete.BipartiteContractionMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to BIPARTITE CONTRACTION

`satDec_polyManyOneRed_bipartiteContraction` adds a universal vertex to a vertex cover
instance. A cover contracts into the universal vertex. Conversely, in a bipartite quotient
all other classes have the opposite color, so choosing one vertex from each of them gives
an independent set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

section Helpers

private abbrev Bits := List Bool

private def cone (n k : ℕ) (bs : Bits) : BipartiteContractionInstance :=
  (n + 1, edgesOfBits (n + 1) (List.replicate n true ++ bs), k)

variable {n k : ℕ} {bs : List Bool}

private theorem cone_edges (n : ℕ) (bs : Bits) :
    edgesOfBits (n + 1) (List.replicate n true ++ bs) =
      (List.range n).reverse.map (fun j => (0, j + 1)) ++
      (edgesOfBits n bs).map (fun p => (p.1 + 1, p.2 + 1)) := by
  rw [edgesOfBits, markedEdges, KGVerify.pairs_succ, List.zip_append (by simp),
    List.filterMap_append]
  congr 1
  · have hr : List.replicate n true = (List.range n).reverse.map (fun _ => true) := by simp
    rw [hr, List.zip_map']
    simp [List.filterMap_map]
  · rw [List.zip_map_left, List.filterMap_map, edgesOfBits, markedEdges, List.map_filterMap]
    congr 1
    funext p
    rcases p with ⟨p, _ | _⟩ <;> rfl

private theorem spoke (i : Fin n) : (Graph (cone n k bs)).Adj (0 : Fin (n + 1)) i.succ := by
  refine ⟨(Fin.succ_ne_zero i).symm, Or.inl ?_⟩
  change (0, i.val + 1) ∈ edgesOfBits (n + 1) _
  rw [cone_edges]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i.val, by simp, rfl⟩)

private theorem rim (hb : bs.length = (pairs n).length) (i j : Fin n) :
    (Graph (cone n k bs)).Adj i.succ j.succ ↔ (toGraph n bs).Adj i j := by
  suffices h : ∀ a b : Fin n, a < b →
      ((Graph (cone n k bs)).Adj a.succ b.succ ↔ (toGraph n bs).Adj a b) by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h i j hij
    · exact ⟨fun h => (h.ne rfl).elim, fun h => (h.ne rfl).elim⟩
    · exact ⟨fun ha => ((h j i hij).mp ha.symm).symm, fun ha => ((h j i hij).mpr ha.symm).symm⟩
  intro a b hab
  have rev : (b.val, a.val) ∉ edgesOfBits n bs :=
    fun hm => (show a.val < b.val from hab).not_gt (edge_increasing hm).1
  change (a.succ ≠ b.succ ∧ ((a.val + 1, b.val + 1) ∈ edgesOfBits (n + 1) _ ∨
    (b.val + 1, a.val + 1) ∈ edgesOfBits (n + 1) _)) ↔
      (a ≠ b ∧ adjBits n bs a.val b.val = true)
  simp [cone_edges, rev, mem_edges hb (show a.val < b.val from hab) b.isLt, Prod.exists]

private theorem contract (hb : bs.length = (pairs n).length) (s : Finset (Fin n))
    (hs : s.card = k) (hc : (toGraph n bs).IsVertexCover (s : Set (Fin n))) :
    BipartiteContractionFeasible (cone n k bs) := by
  classical
  let T := Option ↥(sᶜ : Finset (Fin n))
  let e := Fintype.equivFin T
  let g : Fin (n + 1) → T := Fin.cases none fun i =>
    if h : i ∈ sᶜ then some ⟨i, h⟩ else none
  let f := e ∘ g
  have zero : f 0 = e none := by simp [f, g]
  have hit (i : Fin n) (hi : i ∈ s) : f i.succ = f 0 := by simp [f, g, hi]
  have single (i : Fin n) (hi : i ∉ s) (v : Fin (n + 1)) (hv : f v = f i.succ) :
      v = i.succ := by
    cases v using Fin.cases with
    | zero => simp [f, g, hi] at hv
    | succ j =>
      by_cases hj : j ∈ s
      · simp [f, g, hi, hj] at hv
      · have eq : (some ⟨j, Finset.mem_compl.mpr hj⟩ : T) = some ⟨i, Finset.mem_compl.mpr hi⟩ := by
          simpa only [f, Function.comp_apply, Equiv.apply_eq_iff_eq, g, Fin.cases_succ,
            dite_eq_left (Finset.mem_compl.mpr hi), dite_eq_left (Finset.mem_compl.mpr hj)] using hv
        exact congrArg Fin.succ (congrArg Subtype.val (Option.some.inj eq))
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    cases y with
    | none => exact ⟨0, zero⟩
    | some i => exact ⟨i.val.succ, by simp [f, g, i.property, -Finset.mem_compl]⟩
  refine ⟨Fintype.card T, f, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, rfl⟩ := onto x
    refine { preconnected := ?_, nonempty := ⟨⟨v, rfl⟩⟩ }
    intro a b
    by_cases hx : f v = f 0
    · let z : {u | f u = f v} := ⟨0, hx.symm⟩
      have path (u : {u | f u = f v}) :
          ((Graph (cone n k bs)).induce {w | f w = f v}).Reachable z u := by
        rcases u with ⟨u, hu⟩
        cases u using Fin.cases with
        | zero => exact SimpleGraph.Reachable.rfl
        | succ i => exact SimpleGraph.Adj.reachable (spoke i)
      exact (path a).symm.trans (path b)
    · cases v using Fin.cases with
      | zero => exact (hx rfl).elim
      | succ i =>
        have hi : i ∉ s := fun h => hx (hit i h)
        have eq : a = b := Subtype.ext ((single i hi a.val a.property).trans
          (single i hi b.val b.property).symm)
        rw [eq]
  · change n + 1 ≤ Fintype.card T + k
    simp [T, hs]
    omega
  · refine ⟨SimpleGraph.Coloring.mk (fun x => if x = f 0 then (0 : Fin 2) else 1) ?_⟩
    intro x y h
    obtain ⟨hne, u, v, ha, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp h
    have hor : f u = f 0 ∨ f v = f 0 := by
      cases u using Fin.cases with
      | zero => exact .inl rfl
      | succ i =>
        cases v using Fin.cases with
        | zero => exact .inr rfl
        | succ j => exact (hc ((rim hb i j).mp ha)).imp (hit i) (hit j)
    rcases hor with h | h <;> split_ifs <;> first | decide | grind

private theorem recover (hb : bs.length = (pairs n).length) (hk : k ≤ n)
    (hf : BipartiteContractionFeasible (cone n k bs)) :
    ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n)) := by
  classical
  obtain ⟨m, f, hc, hm, ⟨c⟩⟩ := hf
  change Fin (n + 1) → Fin m at f
  change n + 1 ≤ m + k at hm
  have sur : Function.Surjective f := fun x => by
    obtain ⟨v, hv⟩ := (hc x).nonempty
    exact ⟨v, hv⟩
  choose r hr using sur
  let s := Finset.univ.filter fun i : Fin n => f i.succ = f 0 ∨ r (f i.succ) ≠ i.succ
  have miss (i : Fin n) : i ∉ s ↔ f i.succ ≠ f 0 ∧ r (f i.succ) = i.succ := by simp [s]
  have size : s.card ≤ k := by
    let q : Option ↥(sᶜ : Finset (Fin n)) → Fin m :=
      fun x => f (x.elim 0 fun i => i.val.succ)
    have hq : Function.Surjective q := by
      intro x
      by_cases hx : x = f 0
      · exact ⟨none, hx.symm⟩
      have hv := hr x
      generalize he : r x = v at hv
      cases v using Fin.cases with
      | zero => exact (hx hv.symm).elim
      | succ i =>
        have hi : i ∉ s := (miss i).mpr (by rw [hv]; exact ⟨hx, he⟩)
        exact ⟨some ⟨i, Finset.mem_compl.mpr hi⟩, hv⟩
    have h := Fintype.card_le_of_surjective q hq
    simp only [Fintype.card_fin, Fintype.card_option, Fintype.card_coe, Finset.card_compl] at h
    have hsn : s.card ≤ n := by simpa using Finset.card_le_univ s
    omega
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
    size (by simpa using hk)
  refine ⟨t, ht, ?_⟩
  intro i j hij
  by_contra! h
  obtain ⟨hi, ri⟩ := (miss i).mp (fun a => h.1 (hst a))
  obtain ⟨hj, rj⟩ := (miss j).mp (fun a => h.2 (hst a))
  have ne : f i.succ ≠ f j.succ := by
    intro he
    rw [he, rj] at ri
    exact hij.ne (Fin.succ_injective _ ri.symm)
  have a := c.valid (SimpleGraph.map_adj_apply' (spoke (k := k) (bs := bs) i) hi.symm)
  have b := c.valid (SimpleGraph.map_adj_apply' (spoke (k := k) (bs := bs) j) hj.symm)
  have d := c.valid (SimpleGraph.map_adj_apply' ((rim hb i j).mpr hij) ne)
  omega

-- Two scans preserve the unary budget, increment the vertex count and prepend the
-- incidences of vertex zero to the matrix.
private def emit (headPart : Bool) (state : Option Bool) (b : Bool) : Option Bool × Bits :=
  match state with
  | none => (none, if headPart then [] else [b])
  | some false => (if b then some false else some true, if headPart then [b] else [])
  | some true => (if b then some true else none,
      if b then [true] else if headPart then [true, false] else [])

private def part (p : Bool) := scan (emit p) (fun _ => [])

private def extend (x : Bits) := part true (some false) x ++ part false (some false) x

private theorem extend_eq (k n : ℕ) (bs : Bits) :
    extend (encodeKG k n bs) = encodeKG k (n + 1) (List.replicate n true ++ bs) := by
  have last (p : Bool) : part p none bs = if p then [] else bs := by
    unfold part
    induction bs with
    | nil => simp [scan]
    | cons b l ih => cases p <;> simp_all [scan, emit]
  have mid (p : Bool) : part p (some true) (List.replicate n true ++ false :: bs) =
      List.replicate n true ++ (if p then [true, false] else bs) := by
    induction n with
    | zero =>
      have h := last p
      unfold part at *
      cases p <;> simp_all [scan, emit]
    | succ n ih =>
      unfold part at ih ⊢
      simp [List.replicate_succ, scan, emit, ih]
  have first (p : Bool) : part p (some false) (encodeKG k n bs) =
      (if p then List.replicate k true ++ [false] else []) ++
        (List.replicate n true ++ if p then [true, false] else bs) := by
    induction k with
    | zero =>
      unfold part encodeKG at *
      cases p <;> simp [scan, emit, mid]
    | succ k ih =>
      unfold part encodeKG at ih ⊢
      cases p <;> simp_all [List.replicate_succ, scan, emit]
  rw [extend, first, first]
  simp [encodeKG, List.replicate_succ', List.append_assoc]

private def packCone (x : Bits) : Bits :=
  let tail := afterFrame x
  let bound := firstFrame (afterFrame tail)
  if decide (decodeNat bound < decodeNat (firstFrame x)) then
    delimit (firstFrame x) ++ (delimit (firstFrame tail) ++ bound)
  else []

private def convert := packCone ∘ cliqueToDensest ∘ extend

private theorem poly_convert : IsPolyTime convert := by
  have he : IsPolyTime extend := polyAppend (polyScan _ _ _) (polyScan _ _ _)
  have hb := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have hp : IsPolyTime packCone := polyIte (polyNatLt hb polyFirstFrame)
    (polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) hb)) (polyConst [])
  exact he.comp (CliqueReduction.isPolyTime_cliqueToDensest.comp hp)

private theorem correct (k n : ℕ) (bs : Bits) :
    vertexCoverDec (encodeKG k n bs) = bipartiteContractionDec (convert (encodeKG k n bs)) := by
  classical
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
  simp only [convert, Function.comp_apply, extend_eq, cliqueToDensest, decodeKG_encodeKG,
    List.length_append, List.length_replicate, length_pairs_succ]
  by_cases hb : bs.length = (pairs n).length
  · rw [ite_eq_left (by omega), and_iff_right hb]
    change _ ↔ bipartiteContractionDec (packCone (delimit (encodeNat (n + 1)) ++
      (delimit (bitEncode (cone n k bs).2.1) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))))) = true
    simp only [packCone, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      decide_eq_true_eq, Nat.lt_succ_iff]
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk]
      change _ ↔ bipartiteContractionDec (bitEncode (cone n k bs)) = true
      have hw : WellFormed (cone n k bs) :=
        wellFormed_edges (n + 1) k (List.replicate n true ++ bs)
      simp only [bipartiteContractionDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right hw]
      exact ⟨fun ⟨s, hs, hc⟩ => contract hb s hs hc, recover hb hk⟩
    · rw [ite_eq_right hk, show bipartiteContractionDec [] = false from rfl]
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨s, rfl, _⟩
      exact hk (by simpa using Finset.card_le_univ s)
  · rw [ite_eq_right (by omega), show packCone [] = [] from rfl,
      show bipartiteContractionDec [] = false from rfl]
    simp [hb]

end Helpers

/-- **SAT reduces to BIPARTITE CONTRACTION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Heggernes, van 't Hof, Lokshtanov and Paul (2013), Section
5. -/
public theorem satDec_polyManyOneRed_bipartiteContraction :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bipartiteContractionDec
    := by
  let vc := isToVc ∘ flipKG ∘ reduceClique
  have hvc : IsPolyTime vc :=
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp isPolyTime_isToVc)
  refine ⟨convert ∘ vc, hvc.comp poly_convert, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  change vertexCoverDec (vc x) = bipartiteContractionDec (convert (vc x))
  have shape : ∃ k n bs, vc x = encodeKG k n bs := by
    simp only [vc, Function.comp_apply, isToVc]
    split
    · split
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨1, 0, [], rfl⟩
    · exact ⟨1, 0, [], rfl⟩
  obtain ⟨k, n, bs, h⟩ := shape
  rw [h, correct]

end MetaMathlibExt.Complexity.NPComplete.BipartiteContraction
