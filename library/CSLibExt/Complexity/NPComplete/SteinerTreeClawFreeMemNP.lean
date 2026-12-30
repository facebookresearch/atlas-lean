/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeClawFreeSatDecPolyManyOneRedSteinerTreeClawFree
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Unit-weight Steiner tree on claw-free graphs belongs to NP

INSTANCE: a claw-free graph `G = (V, E)` (no induced `K₁,₃`) on `n` vertices, a set `R ⊆ V` of
terminals and a positive integer `K`. QUESTION: does the edge list of `G` have a sublist of at
most `K` edges that connects every pair of terminals?

For `n ≥ 1`, this is equivalent to asking whether `G` has a subtree with at most `K` edges
containing every vertex of `R`. For `n = 0`, the encoded problem accepts the empty graph with
no terminals and any positive budget, although the graph has no subtree.

The definitions and the reduction from SAT are in
`CSLibExt.Complexity.NPComplete.SteinerTreeClawFreeSatDecPolyManyOneRedSteinerTreeClawFree`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open SteinerTree (SteinerTreeInstance Graph)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)

/-! ### Quantifying over adjacent vertices using the weighted edge list -/

-- Supply the edge list, the caller's context and the two endpoint payloads to `P`.
private def anyEdge (P : Bits → Bits → Bits → Bits → Bool) (E t : Bits) : Bool :=
  anyF (fun s e =>
    let u := firstFrame e
    let v := firstFrame (afterFrame e)
    P (firstFrame s) (afterFrame s) u v || P (firstFrame s) (afterFrame s) v u)
    (delimit E ++ t) E

private theorem anyEdge_iff {i : SteinerTreeInstance} {E t : Bits}
    (hw : SteinerTree.WellFormed i) (he : bitDecode E = some i.2.1)
    {P : Bits → Bits → Bits → Bits → Bool} {Q : Fin i.1 → Fin i.1 → Prop}
    (h : ∀ a b x y, decodeNat x = a.val → decodeNat y = b.val → (P E t x y = true ↔ Q a b)) :
    anyEdge P E t = true ↔ ∃ a b, (Graph i i.2.1).Adj a b ∧ Q a b := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  let ends (e : Bits) := (decodeNat (firstFrame e), decodeNat (firstFrame (afterFrame e)))
  have hmap : bs.map ends = i.2.1.map (fun e => (e.1, e.2.1)) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine (List.mapM_eq_some_iff_forall₂.mp hm).imp ?_
    rintro e ⟨a, b, w⟩ hd
    obtain ⟨ha, hr⟩ := decode_pair_fields hd
    exact Prod.ext (Option.some.inj ha) (Option.some.inj (decode_pair_fields hr).1)
  simp only [anyEdge, anyF, hb, List.any_eq_true, firstFrame_delimit, afterFrame_delimit,
    Bool.or_eq_true]
  constructor
  · rintro ⟨e, hem, hp⟩
    have hm' : ends e ∈ i.2.1.map (fun f => (f.1, f.2.1)) := hmap ▸ List.mem_map_of_mem hem
    obtain ⟨f, hf, heq⟩ := List.mem_map.mp hm'
    obtain ⟨ha, hb, hn, -⟩ := hw.2.1 f hf
    let a : Fin i.1 := ⟨f.1, ha⟩
    let b : Fin i.1 := ⟨f.2.1, hb⟩
    have hab : (Graph i i.2.1).Adj a b :=
      ⟨fun he => hn (congrArg Fin.val he), .inl (List.mem_map_of_mem hf)⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj heq.symm
    rcases hp with hp | hp
    · exact ⟨a, b, hab, (h a b _ _ hx hy).mp hp⟩
    · exact ⟨b, a, hab.symm, (h b a _ _ hy hx).mp hp⟩
  · rintro ⟨a, b, hab, hp⟩
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ← hmap,
      List.mem_map, ends, Prod.mk.injEq] at hab
    rcases hab.2 with ⟨e, hem, hx, hy⟩ | ⟨e, hem, hy, hx⟩
    · exact ⟨e, hem, .inl ((h a b _ _ hx hy).mpr hp)⟩
    · exact ⟨e, hem, .inr ((h a b _ _ hx hy).mpr hp)⟩

private def anyNeighbour (P : Bits → Bits → Bits → Bits → Bool) (E c t : Bits) : Bool :=
  anyEdge (fun es s u v => decide (decodeNat (firstFrame s) = decodeNat u) &&
    P es (firstFrame s) (afterFrame s) v) E (delimit c ++ t)

private theorem anyNeighbour_iff {i : SteinerTreeInstance} {E C t : Bits} {c : Fin i.1}
    (hw : SteinerTree.WellFormed i) (he : bitDecode E = some i.2.1) (hc : decodeNat C = c.val)
    {P : Bits → Bits → Bits → Bits → Bool} {Q : Fin i.1 → Prop}
    (h : ∀ b y, decodeNat y = b.val → (P E C t y = true ↔ Q b)) :
    anyNeighbour P E C t = true ↔ ∃ b, (Graph i i.2.1).Adj c b ∧ Q b := by
  unfold anyNeighbour
  rw [anyEdge_iff hw he (Q := fun a b => c = a ∧ Q b)]
  · simp
  · intro a b x y hx hy
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
      hx, hc, Fin.val_inj, h b y hy]

-- The leaves of an induced claw are pairwise distinct and nonadjacent.
private def apart (E x y : Bits) : Bool :=
  !decide (decodeNat x = decodeNat y) &&
    !anyEdge (fun _ t u v => decide (decodeNat (firstFrame t) = decodeNat u) &&
      decide (decodeNat (afterFrame t) = decodeNat v)) E (delimit x ++ y)

private theorem apart_iff {i : SteinerTreeInstance} {E x y : Bits} {a b : Fin i.1}
    (hw : SteinerTree.WellFormed i) (he : bitDecode E = some i.2.1)
    (hx : decodeNat x = a.val) (hy : decodeNat y = b.val) :
    apart E x y = true ↔ a ≠ b ∧ ¬ (Graph i i.2.1).Adj a b := by
  simp only [apart, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    hx, hy, Fin.val_inj]
  rw [anyEdge_iff hw he (Q := fun u v => a = u ∧ b = v)]
  · simp
  · intro u v s t hs ht
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
      hx, hy, hs, ht, Fin.val_inj]

private def thirdSpoke (E _ t d : Bits) : Bool :=
  apart E (firstFrame t) d && apart E (afterFrame t) d

private def secondSpoke (E c a b : Bits) : Bool :=
  apart E a b && anyNeighbour thirdSpoke E c (delimit a ++ b)

private def hasClaw (E : Bits) : Bool :=
  anyEdge (fun es _ c a => anyNeighbour secondSpoke es c a) E []

private theorem noClaw_iff {i : SteinerTreeInstance} {E : Bits}
    (hw : SteinerTree.WellFormed i) (he : bitDecode E = some i.2.1) :
    (!hasClaw E) = true ↔ (Graph i i.2.1).IsClawFree := by
  let G := Graph i i.2.1
  let sep (a b : Fin i.1) := a ≠ b ∧ ¬ G.Adj a b
  have hs : hasClaw E = true ↔ ∃ c a, G.Adj c a ∧ ∃ b, G.Adj c b ∧ sep a b ∧
      ∃ d, G.Adj c d ∧ sep a d ∧ sep b d := by
    refine anyEdge_iff hw he fun c a C A hc ha => ?_
    refine anyNeighbour_iff hw he hc fun b B hb => ?_
    rw [secondSpoke, Bool.and_eq_true, apart_iff hw he ha hb]
    refine and_congr_right' (anyNeighbour_iff hw he hc fun d D hd => ?_)
    rw [thirdSpoke, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      apart_iff hw he ha hd, apart_iff hw he hb hd]
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hs, SimpleGraph.IsClawFree]
  apply not_congr
  constructor
  · rintro ⟨c, a, ca, b, cb, ⟨hab, ab⟩, d, cd, ⟨had, ad⟩, hbd, bd⟩
    exact ⟨c, a, b, d, ca.ne, cb.ne, cd.ne, hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
  · rintro ⟨c, a, b, d, -, -, -, hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
    exact ⟨c, a, ca, b, cb, ⟨hab, ab⟩, d, cd, ⟨had, ad⟩, hbd, bd⟩

/-! ### Restricting the Steiner tree verifier -/

private def sideCheck (x : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  allF (fun _ e => decide (decodeNat (afterFrame (afterFrame e)) = 1)) [] E &&
    (!hasClaw E && decide (0 < decodeNat (afterFrame (afterFrame (afterFrame x)))))

private theorem sideCheck_iff {x : Bits} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : SteinerTree.WellFormed i) : sideCheck x = true ↔ WellFormed i := by
  obtain ⟨n, es, rs, k⟩ := i
  obtain ⟨he, hr⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hk := Option.some.inj (decode_pair_fields hr).2
  have hu := allF_decode (P := fun _ e => decide (decodeNat (afterFrame (afterFrame e)) = 1))
    (c := []) (Q := fun e => decide (e.2.2 = 1)) he (by
      rintro b ⟨u, v, w⟩ hb
      rw [Option.some.inj (decode_pair_fields (decode_pair_fields hb).2).2])
  simp only [sideCheck, hu, hk, Bool.and_eq_true, noClaw_iff hw he, List.all_eq_true,
    decide_eq_true_eq, WellFormed, hw, true_and]

private theorem restrict_iff (x : Bits) : steinerTreeClawFreeDec x = true ↔
    SteinerTree.steinerTreeDec x = true ∧ sideCheck x = true := by
  classical
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [steinerTreeClawFreeDec, SteinerTree.steinerTreeDec, hx]
  | some i =>
    simp only [steinerTreeClawFreeDec, SteinerTree.steinerTreeDec, hx, decide_eq_true_eq]
    exact ⟨fun ⟨h, hf⟩ => ⟨⟨h.1, hf⟩, (sideCheck_iff hx h.1).mpr h⟩,
      fun ⟨⟨hw, hf⟩, hs⟩ => ⟨(sideCheck_iff hx hw).mp hs, hf⟩⟩

/-! ### Polynomial time on bitstrings -/

private def PolyTest (P : Bits → Bits → Bits → Bits → Bool) : Prop :=
  ∀ {E t u v : Bits → Bits}, IsPolyTime E → IsPolyTime t → IsPolyTime u → IsPolyTime v →
    IsPolyTime fun s => P (E s) (t s) (u s) (v s)

private theorem polyAnyEdge {P : Bits → Bits → Bits → Bits → Bool} (hp : PolyTest P)
    {E t : Bits → Bits} (he : IsPolyTime E) (ht : IsPolyTime t) :
    IsPolyTime fun s => anyEdge P (E s) (t s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :=
    hp (f.comp f) (f.comp a) hu hv
  have hu := a.comp f
  have hv := (a.comp a).comp f
  unfold anyEdge
  refine polyAnyF ?_ (polyPack he ht) he
  exact combine Bool.or (h hu hv) (h hv hu)

private theorem polyAnyNeighbour {P : Bits → Bits → Bits → Bits → Bool} (hp : PolyTest P)
    {E c t : Bits → Bits} (he : IsPolyTime E) (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun s => anyNeighbour P (E s) (c s) (t s) := by
  unfold anyNeighbour
  refine polyAnyEdge ?_ he (polyPack hc ht)
  intro es s u v hes hs hu hv
  exact combine Bool.and (polyNatEq (hs.comp polyFirstFrame) hu)
    (hp hes (hs.comp polyFirstFrame) (hs.comp polyAfterFrame) hv)

private theorem polyApart {E x y : Bits → Bits} (he : IsPolyTime E) (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => apart (E s) (x s) (y s) := by
  unfold apart
  refine combine Bool.and (polyNotB (polyNatEq hx hy))
    (polyNotB (polyAnyEdge ?_ he (polyPack hx hy)))
  intro es t u v _ ht hu hv
  exact combine Bool.and (polyNatEq (ht.comp polyFirstFrame) hu)
    (polyNatEq (ht.comp polyAfterFrame) hv)

private theorem polySideCheck : IsPolyTime sideCheck := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have e := a.comp f
  have h₃ : PolyTest thirdSpoke := by
    intro E c t d he _ ht hd
    exact combine Bool.and (polyApart he (ht.comp f) hd) (polyApart he (ht.comp a) hd)
  have h₂ : PolyTest secondSpoke := by
    intro E c x y he hc hx hy
    exact combine Bool.and (polyApart he hx hy) (polyAnyNeighbour h₃ he hc (polyPack hx hy))
  have h₁ : PolyTest (fun es _ c x => anyNeighbour secondSpoke es c x) := by
    intro E t c x he _ hc hx
    exact polyAnyNeighbour h₂ he hc hx
  have hu := polyAllF (P := fun _ b => decide (decodeNat (afterFrame (afterFrame b)) = 1))
    (polyNatEq ((a.comp a).comp a) (polyConst (bitEncode (1 : ℕ)))) (polyConst []) e
  exact combine Bool.and hu (combine Bool.and (polyNotB (polyAnyEdge h₁ e (polyConst [])))
    (polyNatLt (polyConst []) ((a.comp a).comp a)))

/-- **STEINER TREE IN GRAPHS (unit weights) for claw-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeClawFree_mem_NP :
    steinerTreeClawFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hV, hv⟩ := SteinerTree.steinerTree_mem_NP
  refine ⟨p, fun q => V q && sideCheck q.1,
    polyCombinePair hV (Cslib.Complexity.isPolyTime_fst.comp polySideCheck), fun x => ?_⟩
  simp only [restrict_iff, hv x, Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree
