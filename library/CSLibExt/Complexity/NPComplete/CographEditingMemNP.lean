/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CographEditingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# COGRAPH EDITING belongs to NP

The certificate lists the pairs to toggle, one per unordered edge. There is no need to list
more pairs than there are input edges: deleting all edges always suffices. The verifier treats
duplicates as a single toggle, but charges for every entry.

The vertex count is binary. Instead of enumerating all quadruples of vertices, search for the
two end edges of an induced path, in both orientations, in the input and edit lists. Test all
six adjacencies by membership in exactly one of the lists. For well-formedness, use the GRAPH
COLORING verifier with each vertex as its own color: the input edges themselves supply its
certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CographEditing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)

/-- Either orientation of an unordered pair occurs. -/
private def Listed (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

/-- A non-loop pair present after toggling the pairs in `D`. -/
private def Edited (E D : Edges) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((Listed E a b ∧ ¬ Listed D a b) ∨ (Listed D a b ∧ ¬ Listed E a b))

private theorem edited_iff {n : ℕ} {E D : Edges} (a b : Fin n) :
    Edited E D a b ↔ (symmDiff (edgeGraph n E) (edgeGraph n D)).Adj a b := by
  simp only [Edited, Listed, symmDiff_def, sup_adj, sdiff_adj, edgeGraph, fromRel_adj,
    ne_eq, Fin.ext_iff]
  tauto

private theorem edgeSet_toggle {n : ℕ} (G H : SimpleGraph (Fin n)) :
    (symmDiff G H).edgeSet = symmDiff G.edgeSet H.edgeSet := by
  rw [symmDiff_def, edgeSet_sup, edgeSet_sdiff, edgeSet_sdiff, symmDiff_def]

/-- Even with repetitions, loops or out-of-range endpoints, a list can toggle at most one
edge per entry. -/
private theorem edit_cost_le (n : ℕ) (D : Edges) : (edgeGraph n D).edgeSet.ncard ≤ D.length := by
  let pairs := (D.map fun p => s(p.1, p.2)).toFinset
  have hs : Sym2.map Fin.val '' (edgeGraph n D).edgeSet ⊆ (pairs : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | mk a b =>
      rw [mem_edgeSet, edgeGraph, fromRel_adj] at he
      simp only [pairs, Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
      rcases he.2 with h | h
      · exact ⟨(a.val, b.val), h, rfl⟩
      · exact ⟨(b.val, a.val), h, Sym2.eq_swap⟩
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
  refine (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans (List.length_map _).le

/-- Choose one orientation for each edge of the difference graph. -/
private theorem list_edits {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ D : Edges, edgeGraph n D = G ∧ D.length = G.edgeSet.ncard ∧
      ∀ e ∈ D, e.1 < n ∧ e.2 < n := by
  classical
  let S := (Set.toFinite G.edgeSet).toFinset
  let ends : Sym2 (Fin n) → ℕ × ℕ := fun z => (z.out.1.val, z.out.2.val)
  refine ⟨S.toList.map ends, ?_, ?_, ?_⟩
  · ext a b
    rw [edgeGraph, fromRel_adj]
    have recover {e : Sym2 (Fin n)} {u v : Fin n} (he : ends e = (u.val, v.val)) :
        s(u, v) = e := by
      have h₁ : e.out.1 = u := Fin.ext (congrArg Prod.fst he)
      have h₂ : e.out.2 = v := Fin.ext (congrArg Prod.snd he)
      rw [← h₁, ← h₂, Sym2.mk_fst_out_snd_out]
    simp only [List.mem_map, Finset.mem_toList, S, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨-, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
      · rw [← recover h, mem_edgeSet] at he
        exact he
      · rw [← recover h, mem_edgeSet] at he
        exact he.symm
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨s(a, b), h, by simp only [ends, h₁, h₂]⟩
      · exact Or.inr ⟨s(a, b), h, by simp only [ends, h₁, h₂]⟩
  · rw [List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card]
  · intro e he
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp he
    exact ⟨z.out.1.isLt, z.out.2.isLt⟩

/-- A feasible graph can be reached with at most `min K |E|` edits. -/
private theorem short_edits {n K : ℕ} {E : Edges} (hf : CographEditingFeasible (n, E, K)) :
    ∃ D : Edges, D.length ≤ K ∧ D.length ≤ E.length ∧ (∀ e ∈ D, e.1 < n ∧ e.2 < n) ∧
      ¬ (pathGraph 4).IsIndContained (symmDiff (edgeGraph n E) (edgeGraph n D)) := by
  by_cases h : E.length ≤ K
  · obtain ⟨D, hd, hl, hb⟩ := list_edits (edgeGraph n E)
    have hD := hl.le.trans (edit_cost_le n E)
    refine ⟨D, hD.trans h, hD, hb, ?_⟩
    rw [hd, symmDiff_self]
    rintro ⟨f⟩
    exact (show ¬ (⊥ : SimpleGraph (Fin n)).Adj (f 0) (f 1) by simp)
      (f.map_adj_iff.mpr (by decide))
  · obtain ⟨H, hK, hfree⟩ := hf
    obtain ⟨D, hd, hl, hb⟩ := list_edits (symmDiff (edgeGraph n E) H)
    rw [edgeSet_toggle] at hl
    have hD : D.length ≤ K := hl.le.trans hK
    refine ⟨D, hD, hD.trans (le_of_not_ge h), hb, ?_⟩
    rwa [hd, symmDiff_symmDiff_cancel_left]

/-- The six tests in order along the proposed path. -/
private def Pattern (E D : Edges) (a b c d : ℕ) : Prop :=
  Edited E D a b ∧ Edited E D b c ∧ Edited E D c d ∧
    ¬ Edited E D a c ∧ ¬ Edited E D b d ∧ ¬ Edited E D a d

/-- Only the two end edges need to be searched for. -/
private def Found (E D : Edges) : Prop :=
  ∃ a b, (Listed E a b ∨ Listed D a b) ∧ ∃ c d, (Listed E c d ∨ Listed D c d) ∧
    Pattern E D a b c d

private theorem found_of_embedding {n : ℕ} {E D : Edges}
    (h : (pathGraph 4).IsIndContained (symmDiff (edgeGraph n E) (edgeGraph n D))) : Found E D := by
  obtain ⟨f⟩ := h
  have test (i j : Fin 4) : Edited E D (f i) (f j) ↔ (pathGraph 4).Adj i j :=
    (edited_iff _ _).trans f.map_adj_iff
  have ends (i j : Fin 4) (hij : (pathGraph 4).Adj i j) :
      Listed E (f i) (f j) ∨ Listed D (f i) (f j) :=
    ((test i j).mpr hij).2.imp And.left And.left
  refine ⟨_, _, ends 0 1 (by decide), _, _, ends 2 3 (by decide), ?_⟩
  simp only [Pattern, test]
  decide

/-- For lists with endpoints below `n`, a successful search gives an induced embedding.
The distinct rows of the adjacency matrix of the path guarantee injectivity. -/
private theorem embedding_of_found {n : ℕ} {E D : Edges}
    (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hd : ∀ e ∈ D, e.1 < n ∧ e.2 < n) (h : Found E D) :
    (pathGraph 4).IsIndContained (symmDiff (edgeGraph n E) (edgeGraph n D)) := by
  have bound {u v} : Listed E u v ∨ Listed D u v → u < n ∧ v < n := by
    rintro ((h | h) | (h | h))
    · exact he _ h
    · exact (he _ h).symm
    · exact hd _ h
    · exact (hd _ h).symm
  obtain ⟨a, b, hab, c, d, hcd, hpat⟩ := h
  let G := symmDiff (edgeGraph n E) (edgeGraph n D)
  let f : Fin 4 → Fin n := ![⟨a, (bound hab).1⟩, ⟨b, (bound hab).2⟩,
    ⟨c, (bound hcd).1⟩, ⟨d, (bound hcd).2⟩]
  have hp : Pattern E D (f 0) (f 1) (f 2) (f 3) := hpat
  simp only [Pattern, edited_iff] at hp
  have reflects (i j : Fin 4) : G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, G] <;> grind [SimpleGraph.adj_comm]
  refine ⟨⟨⟨f, ?_⟩, fun {i j} => reflects i j⟩⟩
  have rows : ∀ i j : Fin 4, (∀ k, (pathGraph 4).Adj i k ↔ (pathGraph 4).Adj j k) → i = j := by
    decide
  intro i j hij
  exact rows i j fun k => by rw [← reflects, ← reflects, hij]

/-! ### Searching framed lists on the input tapes -/

private abbrev Tape := List Bool

/-- Search both orientations of every listed pair, carrying a fixed context `r`. -/
private def scanPairs (P : Tape → Tape → Tape → Bool) (r L : Tape) : Bool :=
  anyF (fun t e => P t (firstFrame e) (afterFrame e) || P t (afterFrame e) (firstFrame e)) r L

private theorem scanPairs_iff {P : Tape → Tape → Tape → Bool} {r L : Tape} {E : Edges}
    (hL : bitDecode L = some E) {Q : ℕ → ℕ → Prop}
    (hp : ∀ a b, P r a b = true ↔ Q (decodeNat a) (decodeNat b)) :
    scanPairs P r L = true ↔ ∃ u v, Listed E u v ∧ Q u v := by
  classical
  unfold scanPairs
  rw [anyF_decode hL (Q := fun e => decide (Q e.1 e.2 ∨ Q e.2 e.1))]
  · simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, h, q | q⟩
      · exact ⟨a, b, Or.inl h, q⟩
      · exact ⟨b, a, Or.inr h, q⟩
    · rintro ⟨a, b, h | h, q⟩
      · exact ⟨(a, b), h, Or.inl q⟩
      · exact ⟨(b, a), h, Or.inr q⟩
  · intro e p he
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    rw [Bool.eq_iff_iff, Bool.or_eq_true, hp, hp, decide_eq_true_eq,
      (Option.some.inj ha : decodeNat (firstFrame e) = p.1),
      (Option.some.inj hb : decodeNat (afterFrame e) = p.2)]

/-- Search in either list. The context `g` packs the input and edit lists. -/
private def scanEnds (P : Tape → Tape → Tape → Bool) (r g : Tape) : Bool :=
  scanPairs P r (firstFrame g) || scanPairs P r (afterFrame g)

private theorem scanEnds_iff {P : Tape → Tape → Tape → Bool} {r X Y : Tape} {E D : Edges}
    (hx : bitDecode X = some E) (hy : bitDecode Y = some D) {Q : ℕ → ℕ → Prop}
    (hp : ∀ a b, P r a b = true ↔ Q (decodeNat a) (decodeNat b)) :
    scanEnds P r (delimit X ++ Y) = true ↔ ∃ u v, (Listed E u v ∨ Listed D u v) ∧ Q u v := by
  rw [scanEnds, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    scanPairs_iff hx hp, scanPairs_iff hy hp]
  simp only [or_and_right, exists_or]

private def listedB (L a b : Tape) : Bool :=
  scanPairs (fun t u v => decide (decodeNat (firstFrame t) = decodeNat u) &&
    decide (decodeNat (afterFrame t) = decodeNat v)) (delimit a ++ b) L

private theorem listedB_iff {L : Tape} {E : Edges} (h : bitDecode L = some E) (a b : Tape) :
    listedB L a b = true ↔ Listed E (decodeNat a) (decodeNat b) := by
  unfold listedB
  rw [scanPairs_iff h (Q := fun u v => decodeNat a = u ∧ decodeNat b = v)]
  · simp
  · intro u v
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq]

private def adjB (g a b : Tape) : Bool :=
  let e := listedB (firstFrame g) a b
  let d := listedB (afterFrame g) a b
  !decide (decodeNat a = decodeNat b) && ((e && !d) || (d && !e))

private theorem adjB_iff {X Y : Tape} {E D : Edges} (hx : bitDecode X = some E)
    (hy : bitDecode Y = some D) (a b : Tape) :
    adjB (delimit X ++ Y) a b = true ↔ Edited E D (decodeNat a) (decodeNat b) := by
  simp only [adjB, Edited, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, listedB_iff hx, listedB_iff hy,
    decide_eq_true_eq, ne_eq]

private def patternB (g a b c d : Tape) : Bool :=
  adjB g a b && (adjB g b c && (adjB g c d &&
    (!adjB g a c && (!adjB g b d && !adjB g a d))))

/-- Search for the second end edge, remembering the first pair in the context. -/
private def secondEnd (g a b : Tape) : Bool :=
  scanEnds (fun r => patternB (firstFrame r) (firstFrame (afterFrame r))
    (afterFrame (afterFrame r))) (delimit g ++ (delimit a ++ b)) g

private theorem search_iff {X Y : Tape} {E D : Edges} (hx : bitDecode X = some E)
    (hy : bitDecode Y = some D) :
    scanEnds secondEnd (delimit X ++ Y) (delimit X ++ Y) = true ↔ Found E D := by
  apply scanEnds_iff hx hy (Q := fun a b => ∃ c d, (Listed E c d ∨ Listed D c d) ∧
    Pattern E D a b c d)
  intro a b
  apply scanEnds_iff hx hy (Q := Pattern E D (decodeNat a) (decodeNat b))
  intro c d
  simp only [firstFrame_delimit, afterFrame_delimit, patternB, Pattern, Bool.and_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, adjB_iff hx hy]

/-- Reuse GRAPH COLORING's simple-graph check with the identity coloring. -/
private theorem identity_colors {n K : ℕ} {E : Edges} :
    GraphColoring.Verification.ok n n E E = true ↔ WellFormed (n, E, K) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr := GraphColoring.Verification.recs_map E id
  rw [List.map_id] at hr
  simp only [GraphColoring.Verification.ok, hr, beq_self_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, true_and, List.all_eq_true, List.forall_mem_map,
    GraphColoring.Verification.allPairs_iff, List.pairwise_map, id]
  refine ⟨⟨eq_or_ne n 0, fun e he => ?_⟩, hnd.imp_of_mem fun {e f} he _ hne => ?_⟩
  · obtain ⟨ha, hb, hne, -⟩ := hw e he
    exact (GraphColoring.Verification.single_iff _ _ _).mpr ⟨ha, hb, ha, hb, hne, hne⟩
  · rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    apply (hw e he).2.2.2
    rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]

/-- Check decodability, simple-graph conditions, edit count and absence of an induced path. -/
private def verify (q : Tape × Tape) : Bool :=
  let N := firstFrame q.1
  let X := firstFrame (afterFrame q.1)
  let Y := q.2
  let g := delimit X ++ Y
  (bitDecode (α := CographEditingInstance) q.1).isSome &&
    (bitDecode (α := Edges) Y).isSome &&
    GraphColoring.Verification.gcCheck (delimit N ++ (delimit X ++ N)) X &&
    !frameLt (afterFrame (afterFrame q.1)) Y && !scanEnds secondEnd g g

private theorem verify_iff {x y : Tape} {n K : ℕ} {E D : Edges}
    (hx : bitDecode x = some (n, E, K)) (hy : bitDecode y = some D) :
    verify (x, y) = true ↔ WellFormed (n, E, K) ∧ D.length ≤ K ∧ ¬ Found E D := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [verify, GraphColoring.Verification.gcCheck, hx, hy, hg, he, Option.isSome_some,
    Bool.and_eq_true, true_and, identity_colors (K := K), Bool.not_eq_true', ← Bool.not_eq_true,
    frameLt_decode hy, (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = K),
    decide_eq_true_eq, not_lt, search_iff he hy, and_assoc]

/-! ### Polynomial running time -/

/-- A test accepting three polynomial-time payloads. -/
private def PolyTriple (P : Tape → Tape → Tape → Bool) : Prop :=
  ∀ {r a b : Tape → Tape}, IsPolyTime r → IsPolyTime a → IsPolyTime b →
    IsPolyTime fun s => P (r s) (a s) (b s)

private theorem polyScanPairs {P : Tape → Tape → Tape → Bool} (hp : PolyTriple P)
    {r L : Tape → Tape} (hr : IsPolyTime r) (hl : IsPolyTime L) :
    IsPolyTime fun s => scanPairs P (r s) (L s) := by
  have h₁ := polyAfterFrame.comp polyFirstFrame
  have h₂ := polyAfterFrame.comp polyAfterFrame
  exact polyAnyF (P := fun t e => P t (firstFrame e) (afterFrame e) ||
    P t (afterFrame e) (firstFrame e))
    (combine Bool.or (hp polyFirstFrame h₁ h₂) (hp polyFirstFrame h₂ h₁)) hr hl

private theorem polyScanEnds {P : Tape → Tape → Tape → Bool} (hp : PolyTriple P)
    {r g : Tape → Tape} (hr : IsPolyTime r) (hg : IsPolyTime g) :
    IsPolyTime fun s => scanEnds P (r s) (g s) :=
  combine Bool.or (polyScanPairs hp hr (hg.comp polyFirstFrame))
    (polyScanPairs hp hr (hg.comp polyAfterFrame))

private theorem polyListed : PolyTriple listedB := by
  intro L a b hl ha hb
  refine polyScanPairs (P := fun t u v => decide (decodeNat (firstFrame t) = decodeNat u) &&
    decide (decodeNat (afterFrame t) = decodeNat v)) ?_ (polyPack ha hb) hl
  intro t u v ht hu hv
  exact combine Bool.and (polyNatEq (ht.comp polyFirstFrame) hu)
    (polyNatEq (ht.comp polyAfterFrame) hv)

private theorem polyAdj : PolyTriple adjB := by
  intro g a b hg ha hb
  have he := polyListed (hg.comp polyFirstFrame) ha hb
  have hd := polyListed (hg.comp polyAfterFrame) ha hb
  exact combine Bool.and (polyNotB (polyNatEq ha hb))
    (combine (fun e d => (e && !d) || (d && !e)) he hd)

private theorem polySecondEnd : PolyTriple secondEnd := by
  intro g a b hg ha hb
  refine polyScanEnds (P := fun r => patternB (firstFrame r) (firstFrame (afterFrame r))
    (afterFrame (afterFrame r))) ?_ (polyPack hg (polyPack ha hb)) hg
  intro r c d hr hc hd
  have hG := hr.comp polyFirstFrame
  have hA := (hr.comp polyAfterFrame).comp polyFirstFrame
  have hB := (hr.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (polyAdj hG hA hB) (combine Bool.and (polyAdj hG hB hc)
    (combine Bool.and (polyAdj hG hc hd) (combine Bool.and (polyNotB (polyAdj hG hA hc))
      (combine Bool.and (polyNotB (polyAdj hG hB hd)) (polyNotB (polyAdj hG hA hd))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hg := polyPack he hy
  have hL : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable CographEditingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hL polyDecodable_nat)
  have hwf := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (hL _ hy)) hwf) (polyNotB (polyFrameLt hk hy)))
    (polyNotB (polyScanEnds polySecondEnd hg hg))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, y⟩
  simp only [show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Certificate size and correctness -/

private theorem edit_length {x : Tape} {n K : ℕ} {E D : Edges}
    (hx : bitDecode x = some (n, E, K)) (hl : D.length ≤ E.length)
    (hb : ∀ e ∈ D, e.1 < n ∧ e.2 < n) : (bitEncode D).length ≤ 6 * (x.length + 1) ^ 2 := by
  have hd := hl.trans (decoded_middle_list_length_le hx)
  have hs : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, (Option.some.inj hp : decodeNat p = n)] at h
    rw [List.length_append, length_delimit]
    omega
  rw [GraphColoring.Verification.encoded_pairs_length]
  refine (List.sum_le_length_nsmul _ (6 * x.length + 3) ?_).trans ?_
  · intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have ha := (Nat.size_le_size (hb e he).1.le).trans hs
    have hb' := (Nat.size_le_size (hb e he).2.le).trans hs
    omega
  · rw [List.length_map, smul_eq_mul]
    nlinarith

/-- **COGRAPH EDITING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cographEditing_mem_NP :
    cographEditingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CographEditingInstance) x with
  | none => simp [cographEditingDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [cographEditingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, hk, hl, hb, hfree⟩ := short_edits hf
      refine ⟨bitEncode D, by simpa using edit_length hx hl hb, ?_⟩
      exact (verify_iff hx (bitDecode_bitEncode D)).mpr ⟨hw, hk, fun h =>
        hfree (embedding_of_found (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩) hb h)⟩
    · rintro ⟨y, -, hv⟩
      cases hy : bitDecode (α := Edges) y with
      | none => simp [verify, hy] at hv
      | some D =>
        obtain ⟨hw, hk, hfree⟩ := (verify_iff hx hy).mp hv
        refine ⟨hw, symmDiff (edgeGraph n E) (edgeGraph n D), ?_,
          fun h => hfree (found_of_embedding h)⟩
        change (symmDiff (edgeGraph n E).edgeSet _).ncard ≤ K
        rw [edgeSet_toggle, symmDiff_symmDiff_cancel_left]
        exact (edit_cost_le n D).trans hk

end MetaMathlibExt.Complexity.NPComplete.CographEditing
