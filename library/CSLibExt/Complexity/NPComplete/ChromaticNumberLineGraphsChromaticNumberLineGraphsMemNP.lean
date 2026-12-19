/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.LineGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# CHROMATIC NUMBER belongs to NP for line graphs

`chromaticNumberLineGraphs_mem_NP` combines a coloring certificate with a list of
root edges for the nonisolated vertices. Isolated vertices get disjoint fresh edges,
so a binary vertex count never needs to be expanded by the verifier.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs

open MetaMathlibExt.Complexity.NPComplete.GraphColoring
  (GraphColoringInstance Graph GraphColoringFeasible)

/-- Well-formedness of an instance: a well-formed GRAPH COLORING instance (simple edge list) whose
graph is a line graph, with `0 < K ≤ |V|`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- CHROMATIC NUMBER for line graphs as a decision problem over bitstrings. -/
noncomputable def chromaticNumberLineGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoringFeasible i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private def meet {α : Type} (a b c d : α) : Prop :=
  a = c ∨ a = d ∨ b = c ∨ b = d

private def different {α : Type} (a b c d : α) : Prop :=
  ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

private def represents {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (a b : Fin n → α) : Prop :=
  (∀ u, a u ≠ b u) ∧ ∀ u v, u ≠ v →
    different (a u) (b u) (a v) (b v) ∧ (G.Adj u v ↔ meet (a u) (b u) (a v) (b v))

private theorem shared {α : Type} (a b c d : α) :
    (∃ z, z ∈ s(a, b) ∧ z ∈ s(c, d)) ↔ meet a b c d := by
  simp only [Sym2.mem_iff, meet, or_and_right, exists_or, exists_eq_left]
  tauto

-- Only the labels actually used by the n edges need names.
private theorem compress {n : ℕ} {α : Type} {G : SimpleGraph (Fin n)}
    {a b : Fin n → α} (h : represents G a b) :
    ∃ A B : Fin n → Fin (2 * n), represents G A B := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have hc : Fintype.card ↥S ≤ 2 * n := by
    rw [Fintype.card_coe, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
  let f : ↥S ↪ Fin (2 * n) :=
    (Fintype.equivFin ↥S).toEmbedding.trans (Fin.castLEEmb hc)
  let A (u : Fin n) : ↥S := ⟨a u, Finset.mem_union_left _ (Finset.mem_image_of_mem a
    (Finset.mem_univ u))⟩
  let B (u : Fin n) : ↥S := ⟨b u, Finset.mem_union_right _ (Finset.mem_image_of_mem b
    (Finset.mem_univ u))⟩
  refine ⟨f ∘ A, f ∘ B, ?_⟩
  simpa only [represents, Function.comp_apply, different, meet, ne_eq, f.injective.eq_iff,
    A, B, Subtype.mk.injEq] using h

private theorem ofLine {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : MetaMathlibExt.SimpleGraph.IsLineGraph G) :
    ∃ a b : Fin n → Fin (2 * n), represents G a b := by
  obtain ⟨k, H, ⟨e⟩⟩ := h
  have parts (u : Fin n) : ∃ a b, (e u).val = s(a, b) :=
    Sym2.inductionOn (e u).val fun a b => ⟨a, b, rfl⟩
  choose a b he using parts
  apply compress (a := a) (b := b)
  constructor
  · intro u
    have hu := (e u).property
    rw [he u, SimpleGraph.mem_edgeSet] at hu
    exact hu.ne
  · intro u v huv
    have hn := e.injective.ne huv
    constructor
    · intro heq
      apply hn
      exact Subtype.ext (by rw [he, he, Sym2.eq_iff]; exact heq)
    · rw [← e.map_rel_iff, SimpleGraph.lineGraph_adj_iff_exists, and_iff_right hn,
        he, he, shared]

private theorem toLine {n : ℕ} {G : SimpleGraph (Fin n)} {α : Type}
    {a b : Fin n → α} (h : represents G a b) :
    MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  obtain ⟨A, B, hab, hp⟩ := compress h
  let f (u : Fin n) := s(A u, B u)
  let H := SimpleGraph.fromEdgeSet (Set.range f)
  let g (u : Fin n) : H.edgeSet :=
    ⟨f u, ⟨⟨u, rfl⟩, hab u⟩⟩
  have hi : Function.Injective g := by
    intro u v he
    by_contra hne
    exact (hp u v hne).1 (Sym2.eq_iff.mp (congrArg Subtype.val he))
  have hs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    rw [show H = SimpleGraph.fromEdgeSet (Set.range f) from rfl,
      SimpleGraph.edgeSet_fromEdgeSet] at hz
    obtain ⟨u, hu⟩ := hz.1
    exact ⟨u, Subtype.ext hu⟩
  refine ⟨2 * n, H, ⟨⟨Equiv.ofBijective g ⟨hi, hs⟩, ?_⟩⟩⟩
  intro u v
  change H.lineGraph.Adj (g u) (g v) ↔ G.Adj u v
  by_cases huv : u = v
  · subst v
    simp
  rw [SimpleGraph.lineGraph_adj_iff_exists, and_iff_right (hi.ne huv)]
  exact (shared _ _ _ _).trans (hp u v huv).2.symm

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)

private def hit (u v : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (u = e.1) && decide (v = e.2)) || (decide (u = e.2) && decide (v = e.1))

private theorem hit_iff (es : Edges) (u v : ℕ) :
    es.any (hit u v) = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [List.any_eq_true, hit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, h, he⟩
    dsimp at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private def flags (ac ad bc bd adj : Bool) : Bool :=
  !((ac && bd) || (ad && bc)) && (adj == (ac || ad || bc || bd))

private def compatible (r s : Row) (adj : Bool) : Bool :=
  decide (r.1 = s.1) || flags (decide (r.2.1 = s.2.1)) (decide (r.2.1 = s.2.2))
    (decide (r.2.2 = s.2.1)) (decide (r.2.2 = s.2.2)) adj

private theorem compatible_iff (r s : Row) (es : Edges) :
    compatible r s (es.any (hit r.1 s.1)) = true ↔
    (r.1 ≠ s.1 → different r.2.1 r.2.2 s.2.1 s.2.2 ∧
      (((r.1, s.1) ∈ es ∨ (s.1, r.1) ∈ es) ↔ meet r.2.1 r.2.2 s.2.1 s.2.2)) := by
  simp only [compatible, flags, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, different, meet]
  rw [Bool.eq_iff_iff, hit_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  tauto

private def check (es : Edges) (T : List Row) : Bool :=
  es.all (fun e => T.any (fun r => decide (e.1 = r.1)) &&
    T.any (fun r => decide (e.2 = r.1))) &&
  T.all (fun r => !decide (r.2.1 = r.2.2) &&
    T.all (fun s => compatible r s (es.any (hit r.1 s.1))))

private def active (es : Edges) := es.flatMap fun e => [e.1, e.2]

private theorem check_sound {i : GraphColoringInstance} {T : List Row}
    (h : check i.2.1 T = true) : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i) := by
  classical
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, compatible_iff] at h
  have cover (u : Fin i.1) (hu : u.val ∈ active i.2.1) : ∃ r ∈ T, u.val = r.1 := by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | hv
    · rw [hv]
      exact (h.1 e he).1
    · rw [hv]
      exact (h.1 e he).2
  choose! R hR he using cover
  let a (u : Fin i.1) : ℕ ⊕ (Fin i.1 × Bool) :=
    if u.val ∈ active i.2.1 then .inl (R u).2.1 else .inr (u, false)
  let b (u : Fin i.1) : ℕ ⊕ (Fin i.1 × Bool) :=
    if u.val ∈ active i.2.1 then .inl (R u).2.2 else .inr (u, true)
  apply toLine (a := a) (b := b)
  constructor
  · intro u
    by_cases hu : u.val ∈ active i.2.1
    · simpa [a, b, hu] using (h.2 _ (hR u hu)).1
    · simp [a, b, hu]
  intro u v huv
  have ha : (Graph i).Adj u v → u.val ∈ active i.2.1 ∧ v.val ∈ active i.2.1 := by
    rintro ⟨_, h' | h'⟩
    · exact ⟨List.mem_flatMap.mpr ⟨_, h', by simp⟩, List.mem_flatMap.mpr ⟨_, h', by simp⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨_, h', by simp⟩, List.mem_flatMap.mpr ⟨_, h', by simp⟩⟩
  by_cases hu : u.val ∈ active i.2.1
  · by_cases hv : v.val ∈ active i.2.1
    · have hp := (h.2 _ (hR u hu)).2 _ (hR v hv)
      rw [← he u hu, ← he v hv] at hp
      change different _ _ _ _ ∧ ((u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨
        (v.val, u.val) ∈ i.2.1)) ↔ _)
      simpa [a, b, hu, hv, different, meet, huv] using hp (fun e => huv (Fin.ext e))
    · simp [a, b, hu, hv, different, meet, show ¬(Graph i).Adj u v from fun e => hv (ha e).2]
  · have hn : ¬(Graph i).Adj u v := fun e => hu (ha e).1
    by_cases hv : v.val ∈ active i.2.1 <;> simp [a, b, hu, hv, different, meet, hn, huv]

private theorem check_complete {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i)
    (hl : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i)) :
    ∃ T : List Row, check i.2.1 T = true ∧ T.length = 2 * i.2.1.length ∧
      ∀ r ∈ T, r.1 < i.1 ∧ r.2.1 < 2 * i.1 ∧ r.2.2 < 2 * i.1 := by
  obtain ⟨a, b, hab, hp⟩ := ofLine hl
  let row (u : ℕ) : Row := if h : u < i.1 then (u, a ⟨u, h⟩, b ⟨u, h⟩) else (u, 0, 0)
  let T := (active i.2.1).map row
  have parts (r : Row) (hr : r ∈ T) : ∃ u : Fin i.1, r = (u.val, (a u).val, (b u).val) := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
    have hn : u < i.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact (hw.2 e he).1
      · exact (hw.2 e he).2.1
    exact ⟨⟨u, hn⟩, by simp [row, hn]⟩
  refine ⟨T, ?_, by simp [T, active, List.length_flatMap, Nat.mul_comm], ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, compatible_iff]
    constructor
    · intro e he
      exact ⟨⟨row e.1, List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩,
        by simp [row, (hw.2 e he).1]⟩,
        ⟨row e.2, List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩,
        by simp [row, (hw.2 e he).2.1]⟩⟩
    · intro r hr
      obtain ⟨u, rfl⟩ := parts r hr
      refine ⟨fun e => hab u (Fin.ext e), fun s hs => ?_⟩
      obtain ⟨v, rfl⟩ := parts s hs
      intro hne
      have huv : u ≠ v := fun e => hne (congrArg Fin.val e)
      have hh := hp u v huv
      change different _ _ _ _ ∧ ((u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨
        (v.val, u.val) ∈ i.2.1)) ↔ _) at hh
      simpa only [different, meet, Fin.val_inj, and_iff_right huv] using hh
  · intro r hr
    obtain ⟨u, rfl⟩ := parts r hr
    exact ⟨u.isLt, (a u).isLt, (b u).isLt⟩

/-! ## Verification on raw bitstrings -/

private abbrev Bits := List Bool

private def readPair (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readRow (r : Bits) : Row := (decodeNat (firstFrame r), readPair (afterFrame r))

private theorem readPair_eq {p : Bits} {e : ℕ × ℕ} (h : bitDecode p = some e) :
    readPair p = e := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem readRow_eq {p : Bits} {r : Row} (h : bitDecode p = some r) :
    readRow p = r := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (readPair_eq h₂)

private def named (u r : Bits) := decide (decodeNat u = (readRow r).1)

private def covered (t e : Bits) :=
  anyF named (firstFrame e) t && anyF named (afterFrame e) t

private def edgeTest (p e : Bits) :=
  hit (readPair p).1 (readPair p).2 (readPair e)

private def compareRows (c s : Bits) :=
  compatible (readRow (firstFrame c)) (readRow s)
    (anyF edgeTest (delimit (firstFrame (firstFrame c)) ++ firstFrame s) (afterFrame c))

private def testRow (c r : Bits) :=
  !decide ((readRow r).2.1 = (readRow r).2.2) &&
    allF compareRows (delimit r ++ firstFrame c) (afterFrame c)

private def raw (es t : Bits) :=
  allF covered t es && allF testRow (delimit es ++ t) t

private theorem covered_eq {t e : Bits} {T : List Row} {p : ℕ × ℕ}
    (ht : bitDecode t = some T) (he : bitDecode e = some p) :
    covered t e = (T.any (fun r => decide (p.1 = r.1)) &&
      T.any (fun r => decide (p.2 = r.1))) := by
  have aux (u : Bits) : anyF named u t = T.any (fun r => decide (decodeNat u = r.1)) :=
    anyF_decode ht fun _ _ h => by rw [named, readRow_eq h]
  rw [covered, aux, aux, ← readPair_eq he]
  rfl

private theorem compare_eq {es r s : Bits} {E : Edges} {p q : Row}
    (he : bitDecode es = some E) (hr : bitDecode r = some p) (hs : bitDecode s = some q) :
    compareRows (delimit r ++ es) s = compatible p q (E.any (hit p.1 q.1)) := by
  simp only [compareRows, firstFrame_delimit, afterFrame_delimit, readRow_eq hr, readRow_eq hs]
  congr 1
  apply anyF_decode he
  intro e x hx
  rw [edgeTest, readPair_eq hx, ← readRow_eq hr, ← readRow_eq hs]
  simp only [readPair, firstFrame_delimit, afterFrame_delimit, readRow]

private theorem raw_eq {es t : Bits} {E : Edges} {T : List Row}
    (he : bitDecode es = some E) (ht : bitDecode t = some T) :
    raw es t = check E T := by
  unfold raw check
  congr 1
  · exact allF_decode he fun _ _ h => covered_eq ht h
  · apply allF_decode ht
    intro r p hr
    simp only [testRow, firstFrame_delimit, afterFrame_delimit, readRow_eq hr]
    congr 1
    exact allF_decode ht fun _ _ hs => compare_eq he hr hs

private theorem polyRaw {E T : Bits → Bits} (hE : IsPolyTime E) (hT : IsPolyTime T) :
    IsPolyTime fun s => raw (E s) (T s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hn : IsPolyTime fun s => named (firstFrame s) (afterFrame s) :=
    polyNatEq f (g.comp f)
  have hc : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hn (g.comp f) f) (polyAnyF hn (g.comp g) f)
  have he : IsPolyTime fun s => edgeTest (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g)))
      (combine Bool.and (polyNatEq (f.comp f) (g.comp g)) (polyNatEq (f.comp g) (g.comp f)))
  have r := f.comp f
  have u := r.comp f
  have v := g.comp f
  have a := (r.comp g).comp f
  have b := (r.comp g).comp g
  have c := (g.comp g).comp f
  have d := (g.comp g).comp g
  have ac := polyNatEq a c
  have ad := polyNatEq a d
  have bc := polyNatEq b c
  have bd := polyNatEq b d
  have hadj := polyAnyF he (polyPack u v) (f.comp g)
  have hd := polyNotB (combine Bool.or (combine Bool.and ac bd) (combine Bool.and ad bc))
  have hm := combine Bool.or (combine Bool.or (combine Bool.or ac ad) bc) bd
  have hp : IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq u v) (combine Bool.and hd (combine (· == ·) hadj hm))
  have hr : IsPolyTime fun s => testRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatEq c d)) (polyAllF hp (polyPack g r) (f.comp g))
  exact combine Bool.and (polyAllF hc hT hE) (polyAllF hr (polyPack hE hT) hT)

-- The first frame of the witness is the coloring certificate. The remaining
-- frames describe the root edges. The coloring check already validates the input.
private def extra (x t : Bits) : Bool :=
  (bitDecode (α := List Row) t).isSome &&
    !(afterFrame (afterFrame x)).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    raw (firstFrame (afterFrame x)) t

private def verify (q : Bits × Bits) : Bool :=
  gcCheck q.1 (firstFrame q.2) && extra q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have t := w.comp polyAfterFrame
  have k := (x.comp polyAfterFrame).comp polyAfterFrame
  have hd : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and
    ((polyPair x (w.comp polyFirstFrame)).comp isPolyTime_gcCheck)
    (combine Bool.and (combine Bool.and
      (combine Bool.and (hd _ t) (polyNotB (k.comp polyIsEmpty)))
      (polyNotB (polyNatLt (x.comp polyFirstFrame) k)))
      (polyRaw ((x.comp polyAfterFrame).comp polyFirstFrame) t))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨y, z⟩
  have eq : bitEncode (y, z) = delimit (bitEncode y) ++ bitEncode z := rfl
  simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, extra]

private theorem extra_iff {x t : Bits} {i : GraphColoringInstance}
    (hx : bitDecode x = some i) :
    extra x t = true ↔ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
      ∃ T : List Row, bitDecode t = some T ∧ check i.2.1 T = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have pos : (afterFrame (afterFrame x)).isEmpty = false ↔ 0 < i.2.2 := by
    rw [← ek, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  cases ht : bitDecode (α := List Row) t with
  | none => simp [extra, ht]
  | some T =>
    simp only [extra, ht, Option.isSome_some, Bool.and_eq_true, true_and,
      Bool.not_eq_true', pos, en, ek, decide_eq_false_iff_not, not_lt, raw_eq he ht]
    simp [and_assoc]

/-! ## Certificate size and correctness -/

private theorem rowLength (T : List Row) (n : ℕ)
    (h : ∀ r ∈ T, r.1 < n ∧ r.2.1 < 2 * n ∧ r.2.2 < 2 * n) :
    (bitEncode T).length ≤ T.length * (10 * n.size + 11) := by
  have hs : (2 * n).size ≤ n.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self n
    omega
  induction T with
  | nil => exact Nat.zero_le _
  | cons r T ih =>
    obtain ⟨hu, ha, hb⟩ := h r List.mem_cons_self
    have h₁ := Nat.size_le_size hu.le
    have h₂ := Nat.size_le_size ha.le
    have h₃ := Nat.size_le_size hb.le
    have ht := ih fun s hmem => h s (List.mem_cons_of_mem _ hmem)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode T).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem sizeInput {x : Bits} {i : GraphColoringInstance} (hx : bitDecode x = some i) :
    i.1.size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
  have hn : decodeNat p = i.1 := Option.some.inj hp
  rw [← hn, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append, length_delimit]
  have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  omega

private theorem completeWitness {x : Bits} {i : GraphColoringInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : GraphColoringFeasible i) :
    ∃ w : Bits, w.length ≤ 100 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  have hg : GraphColoring.graphColoringDec x = true := by
    simp [GraphColoring.graphColoringDec, hx, hw.1, hf]
  obtain ⟨c, hc, hg⟩ := (graphColoringDec_iff x).mp hg
  obtain ⟨T, ht, hl, hb⟩ := check_complete hw.1 hw.2.1
  refine ⟨delimit c ++ bitEncode T, ?_, ?_⟩
  · rw [List.length_append, length_delimit]
    rw [eval_witnessBound] at hc
    have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have ht' := rowLength T i.1 hb
    rw [hl] at ht'
    have hb' : (bitEncode T).length ≤ 2 * x.length * (10 * (x.length + 1) + 11) :=
      ht'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sizeInput hx)) _))
    nlinarith
  · rw [verify, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, extra_iff hx]
    exact ⟨hg, hw.2.2.1, hw.2.2.2, T, bitDecode_bitEncode _, ht⟩

private theorem soundWitness {x w : Bits} (h : verify (x, w) = true) :
    chromaticNumberLineGraphsDec x = true := by
  rw [verify, Bool.and_eq_true] at h
  obtain ⟨hc, he⟩ := h
  unfold gcCheck at hc
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [hx] at hc
  | some i =>
    obtain ⟨n, es, k⟩ := i
    cases hd : bitDecode (α := Edges) (firstFrame w) with
    | none => simp [hx, hd, Edges] at hc
    | some cs =>
      rw [hx, hd] at hc
      obtain ⟨hw, hf⟩ := sound hc
      obtain ⟨hk, hn, T, -, ht⟩ := (extra_iff hx).mp he
      simp only [chromaticNumberLineGraphsDec, hx, decide_eq_true_eq]
      exact ⟨⟨hw, check_sound (i := (n, es, k)) ht, hk, hn⟩, hf⟩

end Helpers

/-- **CHROMATIC NUMBER belongs to NP for line graphs.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem chromaticNumberLineGraphs_mem_NP :
    chromaticNumberLineGraphsDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    unfold chromaticNumberLineGraphsDec at h
    cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
    | none => simp [hx] at h
    | some i =>
      simp only [hx, decide_eq_true_eq] at h
      obtain ⟨hw, hf⟩ := h
      simpa using completeWitness hx hw hf
  · rintro ⟨w, -, hw⟩
    exact soundWitness hw

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs
