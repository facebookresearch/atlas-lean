/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexComparabilityDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Forall2

/-!
# CHROMATIC INDEX for comparability graphs belongs to NP

The problem is the conjunction of EDGE COLORING, which belongs to NP
(`EdgeColoring.edgeColoring_mem_NP`), with a second language: a positive bound `K` and a
transitive orientation of the listed edges. NP is closed under conjunction: the certificate holds
one certificate in its first frame and the other after it, and the verifier bounds each part by
its own polynomial.

The orientation certificate lists every edge of the instance once, in one of its two directions,
so that the directed pairs are closed under composition. On a simple edge list, such a list exists
exactly when the graph is a comparability graph: the listed pairs form a strict partial order whose
comparable pairs are the edges, and conversely a strict partial order orients each edge from the
smaller endpoint to the larger one. The verifier checks the directions against the edge list in one
lockstep scan and closure under composition in three nested scans. It never enumerates the binary
vertex count. The listed endpoints are below the vertex count, so a valid orientation has an
encoding of length at most `L (6 L + 9)` for an input of length `L`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability

open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)

/-! ### Conjunction of two languages in NP -/

-- The certificate is the first certificate in a frame followed by the second one; the verifier
-- bounds each part by its own polynomial.
private theorem and_mem_NP {L₁ L₂ : DecisionProblem} (h₁ : L₁ ∈ NP) (h₂ : L₂ ∈ NP) :
    (fun x => L₁ x && L₂ x) ∈ NP := by
  obtain ⟨p₁, R₁, hR₁, e₁⟩ := h₁
  obtain ⟨p₂, R₂, hR₂, e₂⟩ := h₂
  let R : List Bool × List Bool → Bool := fun q =>
    R₁ (q.1, firstFrame q.2) && R₂ (q.1, afterFrame q.2) &&
      decide ((firstFrame q.2).length ≤ p₁.eval q.1.length) &&
      decide ((afterFrame q.2).length ≤ p₂.eval q.1.length)
  refine ⟨2 * p₁ + 1 + p₂, R, ?_, fun x => ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hw₁ := hw.comp polyFirstFrame
    have hw₂ := hw.comp polyAfterFrame
    have h := combine Bool.and (combine Bool.and (combine Bool.and
      ((StreamScan.polyPair hx hw₁).comp hR₁) ((StreamScan.polyPair hx hw₂).comp hR₂))
      ((StreamScan.polyPair (hx.comp (polySize p₁)) hw₁).comp polyLengthLe))
      ((StreamScan.polyPair (hx.comp (polySize p₂)) hw₂).comp polyLengthLe)
    refine polyFromRaw h fun ⟨x, w⟩ => ?_
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, List.length_replicate, R]
  · simp only [Bool.and_eq_true, R, decide_eq_true_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨w₁, hl₁, hw₁⟩ := (e₁ x).mp h₁
      obtain ⟨w₂, hl₂, hw₂⟩ := (e₂ x).mp h₂
      refine ⟨delimit w₁ ++ w₂, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      · simp only [firstFrame_delimit, afterFrame_delimit]
        exact ⟨⟨⟨hw₁, hw₂⟩, hl₁⟩, hl₂⟩
    · rintro ⟨w, -, ⟨⟨hw₁, hw₂⟩, hl₁⟩, hl₂⟩
      exact ⟨(e₁ x).mpr ⟨_, hl₁, hw₁⟩, (e₂ x).mpr ⟨_, hl₂, hw₂⟩⟩

/-! ### Transitive orientations of an edge list -/

-- `os` lists every pair of `es` once, as it is or reversed.
private def Orients (es os : List (ℕ × ℕ)) : Prop :=
  List.Forall₂ (fun e o => o = e ∨ o = (e.2, e.1)) es os

-- The directed pairs of `os` are closed under composition.
private def Closed (os : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ os, ∀ q ∈ os, p.2 = q.1 → (p.1, q.2) ∈ os

private theorem orients_mem_left {es os : List (ℕ × ℕ)} (h : Orients es os) {o : ℕ × ℕ}
    (ho : o ∈ os) : ∃ e ∈ es, o = e ∨ o = (e.2, e.1) := by
  induction h with
  | nil => simp at ho
  | cons hr _ ih =>
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨e, he, h⟩ := ih ho
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

private theorem orients_mem_right {es os : List (ℕ × ℕ)} (h : Orients es os) {e : ℕ × ℕ}
    (he : e ∈ es) : ∃ o ∈ os, o = e ∨ o = (e.2, e.1) := by
  induction h with
  | nil => simp at he
  | cons hr _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨o, ho, h⟩ := ih he
      exact ⟨o, List.mem_cons_of_mem _ ho, h⟩

-- On a simple edge list, comparability graphs are the graphs with a closed orientation.
private theorem isComparabilityGraph_iff {n k : ℕ} {es : List (ℕ × ℕ)}
    (hwf : EdgeColoring.WellFormed (n, es, k)) :
    ComparabilityGraphSandwich.IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph n es) ↔
      ∃ os, Orients es os ∧ Closed os := by
  constructor
  · rintro ⟨r, hr, hadj⟩
    classical
    let R : ℕ → ℕ → Prop := fun a b => ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩
    let f : ℕ × ℕ → ℕ × ℕ := fun e => if R e.1 e.2 then e else (e.2, e.1)
    have hedge (e : ℕ × ℕ) (he : e ∈ es) : R e.1 e.2 ∨ R e.2 e.1 := by
      obtain ⟨h₁, h₂, hne, -⟩ := hwf.2 e he
      have hA : (Cslib.Complexity.Karp.edgeGraph n es).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      rcases (hadj _ _).mp hA with h | h
      · exact Or.inl ⟨h₁, h₂, h⟩
      · exact Or.inr ⟨h₂, h₁, h⟩
    have hasymm (a b : ℕ) (hab : R a b) : ¬R b a := by
      obtain ⟨ha, hb, h⟩ := hab
      rintro ⟨_, _, h'⟩
      exact hr.irrefl _ (hr.trans _ _ _ h h')
    have hf₁ (e : ℕ × ℕ) (h : R e.1 e.2) : f e = e := ite_eq_left h
    have hf₂ (e : ℕ × ℕ) (h : ¬R e.1 e.2) : f e = (e.2, e.1) := ite_eq_right h
    have key (o : ℕ × ℕ) (ho : o ∈ es.map f) : R o.1 o.2 := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      by_cases h : R e.1 e.2
      · rw [hf₁ e h]
        exact h
      · rw [hf₂ e h]
        exact (hedge e he).resolve_left h
    have key₂ (a b : ℕ) (hab : R a b) : (a, b) ∈ es.map f := by
      obtain ⟨ha, hb, h⟩ := hab
      obtain ⟨-, hm | hm⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).mp ((hadj ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inl h))
      · exact List.mem_map.mpr ⟨(a, b), hm, hf₁ (a, b) ⟨ha, hb, h⟩⟩
      · exact List.mem_map.mpr ⟨(b, a), hm, hf₂ (b, a) (hasymm a b ⟨ha, hb, h⟩)⟩
    refine ⟨es.map f, ?_, ?_⟩
    · rw [Orients, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun e _ => ?_
      by_cases h : R e.1 e.2
      · exact Or.inl (hf₁ e h)
      · exact Or.inr (hf₂ e h)
    · intro p hp q hq hpq
      obtain ⟨ha, hb, h₁⟩ := key p hp
      obtain ⟨hb', hc, h₂⟩ := key q hq
      have hm : (⟨p.2, hb⟩ : Fin n) = ⟨q.1, hb'⟩ := Fin.ext hpq
      rw [← hm] at h₂
      exact key₂ _ _ ⟨ha, hc, hr.trans _ _ _ h₁ h₂⟩
  · rintro ⟨os, ho, hc⟩
    have hirr (a : ℕ) : (a, a) ∉ os := by
      intro ha
      obtain ⟨e, he, h⟩ := orients_mem_left ho ha
      obtain ⟨-, -, hne, -⟩ := hwf.2 e he
      rcases h with h | h <;> simp only [Prod.ext_iff] at h <;> exact hne (by omega)
    refine ⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ os,
      { irrefl := fun u => hirr u, trans := fun a b c h₁ h₂ => hc _ h₁ _ h₂ rfl }, fun u v => ?_⟩
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · obtain ⟨o, hm, h⟩ := orients_mem_right ho h
        rcases h with rfl | rfl
        · exact Or.inl hm
        · exact Or.inr hm
      · obtain ⟨o, hm, h⟩ := orients_mem_right ho h
        rcases h with rfl | rfl
        · exact Or.inr hm
        · exact Or.inl hm
    · intro h
      refine ⟨fun huv => ?_, ?_⟩
      · subst huv
        rcases h with h | h <;> exact hirr _ h
      · rcases h with h | h
        · obtain ⟨e, he, h⟩ := orients_mem_left ho h
          rcases h with rfl | h
          · exact Or.inl he
          · simp only [Prod.ext_iff] at h
            exact Or.inr (by rw [h.1, h.2]; exact he)
        · obtain ⟨e, he, h⟩ := orients_mem_left ho h
          rcases h with rfl | h
          · exact Or.inr he
          · simp only [Prod.ext_iff] at h
            exact Or.inl (by rw [h.1, h.2]; exact he)

/-! ### Checking an orientation on raw frames -/

-- A listed pair `e` and a directed pair `o`: `o` is `e`, as it is or reversed.
private def pairOrients (_ e o : List Bool) : Bool :=
  (decide (decodeNat (firstFrame o) = decodeNat (firstFrame e)) &&
      decide (decodeNat (afterFrame o) = decodeNat (afterFrame e))) ||
    (decide (decodeNat (firstFrame o) = decodeNat (afterFrame e)) &&
      decide (decodeNat (afterFrame o) = decodeNat (firstFrame e)))

-- In context `delimit p ++ q`: the pair `o` is `(p.1, q.2)`.
private def hitsComposite (c o : List Bool) : Bool :=
  decide (decodeNat (firstFrame o) = decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame o) = decodeNat (afterFrame (afterFrame c)))

-- In context `delimit p ++ os`: if `p.2 = q.1`, then `(p.1, q.2)` is listed in `os`.
private def composesIn (c q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame q)) ||
    anyF hitsComposite (delimit (firstFrame c) ++ q) (afterFrame c)

-- In context `os`: every pair of `os` composes with `p`.
private def closedRow (os p : List Bool) : Bool :=
  allF composesIn (delimit p ++ os) os

private def verifyOrientation (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EdgeColoringInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome &&
    !(afterFrame (afterFrame q.1)).isEmpty &&
    all2 pairOrients [] (firstFrame (afterFrame q.1)) q.2 &&
    allF closedRow q.2 q.2

private def orientsB (es os : List (ℕ × ℕ)) : Bool :=
  decide (es.length = os.length) && (es.zip os).all fun p =>
    (decide (p.2.1 = p.1.1) && decide (p.2.2 = p.1.2)) ||
      (decide (p.2.1 = p.1.2) && decide (p.2.2 = p.1.1))

private def closedB (os : List (ℕ × ℕ)) : Bool :=
  os.all fun p => os.all fun q =>
    !decide (p.2 = q.1) || os.any fun o => decide (o.1 = p.1) && decide (o.2 = q.2)

private theorem orientsB_iff {es os : List (ℕ × ℕ)} : orientsB es os = true ↔ Orients es os := by
  rw [orientsB, Orients, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Prod.ext_iff]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun hab => h _ hab⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp => h hp⟩

private theorem closedB_iff {os : List (ℕ × ℕ)} : closedB os = true ↔ Closed os := by
  simp only [closedB, Closed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h p hp q hq hpq
    rcases h p hp q hq with h | ⟨o, ho, h₁, h₂⟩
    · exact absurd hpq h
    · have hpq : o = (p.1, q.2) := Prod.ext h₁ h₂
      rw [← hpq]
      exact ho
  · intro h p hp q hq
    by_cases hpq : p.2 = q.1
    · exact Or.inr ⟨_, h p hp q hq hpq, rfl, rfl⟩
    · exact Or.inl hpq

private theorem closedRow_eq {w : List Bool} {os : List (ℕ × ℕ)} (hw : bitDecode w = some os) :
    allF closedRow w w = closedB os := by
  apply allF_decode hw (Q := fun p => os.all fun q =>
    !decide (p.2 = q.1) || os.any fun o => decide (o.1 = p.1) && decide (o.2 = q.2))
  intro b p hb
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  have hv₁ : decodeNat (firstFrame b) = p₁ := Option.some.inj hb₁
  have hv₂ : decodeNat (afterFrame b) = p₂ := Option.some.inj hb₂
  apply allF_decode hw
  intro c q hc
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨hc₁, hc₂⟩ := decode_pair_fields hc
  have hu₁ : decodeNat (firstFrame c) = q₁ := Option.some.inj hc₁
  have hu₂ : decodeNat (afterFrame c) = q₂ := Option.some.inj hc₂
  rw [composesIn, firstFrame_delimit, afterFrame_delimit, hv₂, hu₁]
  congr 1
  apply anyF_decode hw
  intro d o hd
  obtain ⟨o₁, o₂⟩ := o
  obtain ⟨hd₁, hd₂⟩ := decode_pair_fields hd
  rw [hitsComposite, firstFrame_delimit, afterFrame_delimit, hv₁, hu₂,
    (Option.some.inj hd₁ : decodeNat (firstFrame d) = o₁),
    (Option.some.inj hd₂ : decodeNat (afterFrame d) = o₂)]

private theorem verifyOrientation_iff {x w : List Bool} {n k : ℕ} {es os : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, k)) (hw : bitDecode w = some os) :
    verifyOrientation (x, w) = true ↔ 0 < k ∧ Orients es os ∧ Closed os := by
  obtain ⟨-, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hkv : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have hk₀ : (!(afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < k := by
    rw [← hkv, Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    cases afterFrame (afterFrame x) <;> simp
  have ho : all2 pairOrients [] (firstFrame (afterFrame x)) w = orientsB es os := by
    rw [orientsB]
    apply all2_decode he hw (Q := fun e o =>
      (decide (o.1 = e.1) && decide (o.2 = e.2)) || (decide (o.1 = e.2) && decide (o.2 = e.1)))
    intro e o a b hea hob
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields hea
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hob
    rw [pairOrients, (Option.some.inj ha₁ : decodeNat (firstFrame e) = a₁),
      (Option.some.inj ha₂ : decodeNat (afterFrame e) = a₂),
      (Option.some.inj hb₁ : decodeNat (firstFrame o) = b₁),
      (Option.some.inj hb₂ : decodeNat (afterFrame o) = b₂)]
  simp only [verifyOrientation, hx, hw, Option.isSome_some, Bool.true_and, ho, closedRow_eq hw,
    Bool.and_eq_true]
  rw [hk₀, orientsB_iff, closedB_iff, and_assoc]

private theorem polyVerifyOrientation : IsPolyTime verifyOrientation := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPO : IsPolyTime fun s =>
      pairOrients (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have he := hA.comp hF
    have ho := hA.comp hA
    exact combine Bool.or
      (combine Bool.and (polyNatEq (ho.comp hF) (he.comp hF))
        (polyNatEq (ho.comp hA) (he.comp hA)))
      (combine Bool.and (polyNatEq (ho.comp hF) (he.comp hA))
        (polyNatEq (ho.comp hA) (he.comp hF)))
  have hHit : IsPolyTime fun s => hitsComposite (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hF).comp hF))
      (polyNatEq (hA.comp hA) ((hF.comp hA).comp hA))
  have hComp : IsPolyTime fun s => composesIn (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hF).comp hA) (hA.comp hF)))
      (polyAnyF hHit (polyPack (hF.comp hF) hA) (hF.comp hA))
  have hRow : IsPolyTime fun s => closedRow (firstFrame s) (afterFrame s) :=
    polyAllF hComp (polyPack hA hF) hF
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have he := (hx.comp hA).comp hF
  have hk := (hx.comp hA).comp hA
  have hp : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable EdgeColoringInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hi _ hx) (polyDecodable_list hp _ hw)) (polyNotB (hk.comp polyIsEmpty)))
    (polyAll2 hPO (polyConst []) he hw)) (polyAllF hRow hw hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyOrientation]

-- The listed endpoints are below the binary vertex count.
private theorem orientation_length_le {x : List Bool} {n k : ℕ} {es os : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, k)) (hwf : EdgeColoring.WellFormed (n, es, k))
    (ho : Orients es os) :
    (bitEncode os).length ≤
      (Polynomial.X * (6 * Polynomial.X + 9) : Polynomial ℕ).eval x.length := by
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  have hs : n.size ≤ x.length + 1 := by
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := length_frames x
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by omega)
  have hb (o : ℕ × ℕ) (hm : o ∈ os) : (bitEncode o).length ≤ 3 * x.length + 4 := by
    obtain ⟨e, he, heo⟩ := orients_mem_left ho hm
    obtain ⟨h₁, h₂, -⟩ := hwf.2 e he
    obtain ⟨a, b⟩ := o
    have hab : a < n ∧ b < n := by
      rcases heo with heo | heo <;> simp only [Prod.ext_iff] at heo <;> omega
    have sa := Nat.size_le_size hab.1.le
    have sb := Nat.size_le_size hab.2.le
    change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hl : os.length ≤ x.length := ho.length_eq ▸ decoded_middle_list_length_le hx
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
  refine (MaximumLeafSpanningTree.length_encode_list_le os hb).trans ?_
  rw [show 2 * (3 * x.length + 4) + 1 = 6 * x.length + 9 by omega]
  exact Nat.mul_le_mul_right _ hl

open Classical in
-- A positive bound and a short orientation certificate.
private noncomputable def orientationDec : DecisionProblem := fun x =>
  decide (∃ w : List Bool,
    w.length ≤ (Polynomial.X * (6 * Polynomial.X + 9) : Polynomial ℕ).eval x.length ∧
      verifyOrientation (x, w) = true)

private theorem orientationDec_mem_NP : orientationDec ∈ NP :=
  ⟨Polynomial.X * (6 * Polynomial.X + 9), verifyOrientation, polyVerifyOrientation, fun x => by
    simp only [orientationDec, decide_eq_true_eq]⟩

private theorem dec_eq_and : chromaticIndexComparabilityDec =
    fun x => EdgeColoring.edgeColoringDec x && orientationDec x := by
  funext x
  cases hx : bitDecode (α := EdgeColoringInstance) x with
  | none => simp [chromaticIndexComparabilityDec, EdgeColoring.edgeColoringDec, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    rw [Bool.eq_iff_iff]
    simp only [chromaticIndexComparabilityDec, EdgeColoring.edgeColoringDec, orientationDec, hx,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hwf, hcg, hk⟩, hf⟩
      obtain ⟨os, ho, hc⟩ := (isComparabilityGraph_iff hwf).mp hcg
      exact ⟨⟨hwf, hf⟩, bitEncode os, orientation_length_le hx hwf ho,
        (verifyOrientation_iff hx (bitDecode_bitEncode os)).mpr ⟨hk, ho, hc⟩⟩
    · rintro ⟨⟨hwf, hf⟩, w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verifyOrientation, hw] at hv
      | some os =>
        obtain ⟨hk, ho, hc⟩ := (verifyOrientation_iff hx hw).mp hv
        exact ⟨⟨hwf, (isComparabilityGraph_iff hwf).mpr ⟨os, ho, hc⟩, hk⟩, hf⟩

/-- **CHROMATIC INDEX for comparability graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem chromaticIndexComparability_mem_NP :
    chromaticIndexComparabilityDec ∈ Cslib.Complexity.NP := by
  rw [dec_eq_and]
  exact and_mem_NP EdgeColoring.edgeColoring_mem_NP orientationDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability
