/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatDefs
import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair

/-!
# Independent domination on hereditary sat graphs belongs to NP

The certificate pairs a witness for independent domination on a `2P₃`-free graph with a list
of clique vertices. The partition check uses the edge endpoints outside the list as the other
part. It tests the clique, the degree bound in the other part and the absence of a triangle
meeting the clique in exactly one vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyDecode polyEncode polyFromRaw polyLengthLe polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open IndependentDominatingSet (IndependentDominatingSetInstance Graph)
open IndependentDominatingSetTwoP3Free
  (independentDominatingSetTwoP3FreeDec independentDominatingSetTwoP3Free_mem_NP)

private abbrev Edges := List (ℕ × ℕ)

-- Every three-vertex path meets the clique. Two induced, mutually nonadjacent copies cannot.
private theorem excludes_two_paths {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsHereditarySat G) :
    ¬ (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3).IsIndContained G := by
  obtain ⟨A, clique, deg, -⟩ := h
  rintro ⟨f⟩
  have meets (g : Fin 3 → Fin n) (hi : Function.Injective g)
      (hl : G.Adj (g 1) (g 0)) (hr : G.Adj (g 1) (g 2)) : ∃ i, g i ∈ A := by
    by_contra! hn
    exact (by decide : (0 : Fin 3) ≠ 2) (hi (deg _ _ _ (hn 1) (hn 0) (hn 2) hl hr))
  have hl : (SimpleGraph.pathGraph 3).Adj 1 0 := by simp [SimpleGraph.pathGraph_adj]
  have hr : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  obtain ⟨i, hi⟩ := meets (fun i => f (.inl i)) (f.injective.comp Sum.inl_injective)
    (f.map_adj_iff.mpr (SimpleGraph.sum_adj_inl.mpr hl))
    (f.map_adj_iff.mpr (SimpleGraph.sum_adj_inl.mpr hr))
  obtain ⟨j, hj⟩ := meets (fun j => f (.inr j)) (f.injective.comp Sum.inr_injective)
    (f.map_adj_iff.mpr (SimpleGraph.sum_adj_inr.mpr hl))
    (f.map_adj_iff.mpr (SimpleGraph.sum_adj_inr.mpr hr))
  have hne : f (.inl i) ≠ f (.inr j) := f.injective.ne (by simp)
  exact SimpleGraph.not_adj_sum_inl_inr i j (f.map_adj_iff.mp (clique hi hj hne))

/-! ### The partition check -/

private def linked (E : Edges) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide ((u, v) ∈ E ∨ (v, u) ∈ E)

private def outside (E : Edges) (A : List ℕ) : List ℕ :=
  (E.map Prod.fst ++ E.map Prod.snd).filter fun v => decide (v ∉ A)

private def check (E : Edges) (A : List ℕ) : Bool :=
  let B := outside E A
  (A.all fun a => A.all fun b => decide (a = b) || linked E a b) &&
    B.all fun b => B.all fun c => !linked E b c ||
      ((B.all fun d => !linked E b d || decide (c = d)) &&
        (A.all fun a => !(linked E a b && linked E a c)))

private theorem check_iff (E : Edges) (A : List ℕ) : check E A ↔
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → linked E a b) ∧
    ∀ b ∈ outside E A, ∀ c ∈ outside E A, linked E b c →
      (∀ d ∈ outside E A, linked E b d → c = d) ∧
      ∀ a ∈ A, ¬ (linked E a b ∧ linked E a c) := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff, or_iff_not_imp_left, not_not, ne_eq]

private theorem linked_iff {n k : ℕ} {E : Edges} {u v : Fin n} :
    linked E u.val v.val ↔ (Graph (n, E, k)).Adj u v := by
  simp [linked, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

private theorem endpoint {E : Edges} {u v : ℕ} (h : linked E u v) :
    u ∈ E.map Prod.fst ++ E.map Prod.snd := by
  simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h.2 with he | he
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)

private theorem sound {n k : ℕ} {E : Edges} {L : List ℕ} (h : check E L) :
    IsHereditarySat (Graph (n, E, k)) := by
  obtain ⟨clique, rest⟩ := (check_iff ..).mp h
  let A := Finset.univ.filter fun v : Fin n => v.val ∈ L
  have mem (v : Fin n) : v ∈ A ↔ v.val ∈ L := by simp [A]
  have out {u v : Fin n} (hu : u ∉ A) (huv : (Graph (n, E, k)).Adj u v) :
      u.val ∈ outside E L :=
    List.mem_filter.mpr ⟨endpoint (linked_iff.mpr huv), decide_eq_true (mt (mem u).mpr hu)⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha b hb hne
    exact linked_iff.mp (clique _ ((mem a).mp ha) _ ((mem b).mp hb) (mt Fin.ext hne))
  · intro b c d hb hc hd hbc hbd
    exact Fin.ext ((rest _ (out hb hbc) _ (out hc hbc.symm) (linked_iff.mpr hbc)).1
      _ (out hd hbd.symm) (linked_iff.mpr hbd))
  · intro a b c ha hb hc hab hac hbc
    exact (rest _ (out hb hbc) _ (out hc hbc.symm) (linked_iff.mpr hbc)).2
      _ ((mem a).mp ha) ⟨linked_iff.mpr hab, linked_iff.mpr hac⟩

private theorem complete {x : Bits} {n k : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, k)) (hw : IndependentDominatingSet.WellFormed (n, E, k))
    (hg : IsHereditarySat (Graph (n, E, k))) :
    ∃ L, check E L ∧ (bitEncode L).length ≤ 4 * x.length := by
  obtain ⟨A, clique, deg, tri⟩ := hg
  let U := E.map Prod.fst ++ E.map Prod.snd
  let S := A.map Fin.valEmbedding
  let L := U.filter fun u => decide (u ∈ S)
  have bound : ∀ u ∈ U, u < n := by
    intro u hu
    simp only [U, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have inside {u : ℕ} (hu : u ∈ L) : ∃ a : Fin n, a ∈ A ∧ a.val = u := by
    simpa [S, Finset.mem_map] using of_decide_eq_true (List.mem_filter.mp hu).2
  have out {u : ℕ} (hu : u ∈ outside E L) : ∃ b : Fin n, b ∉ A ∧ b.val = u := by
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hu
    refine ⟨⟨u, bound _ hm⟩, fun ha => of_decide_eq_true hn ?_, rfl⟩
    exact List.mem_filter.mpr ⟨hm, decide_eq_true (Finset.mem_map.mpr ⟨_, ha, rfl⟩)⟩
  refine ⟨L, (check_iff ..).mpr ⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := inside hu
    obtain ⟨b, hb, rfl⟩ := inside hv
    exact fun h => linked_iff.mpr (clique ha hb (mt (congrArg Fin.val) h))
  · intro u hu v hv
    obtain ⟨b, hb, rfl⟩ := out hu
    obtain ⟨c, hc, rfl⟩ := out hv
    intro he
    have hbc := (linked_iff (k := k)).mp he
    constructor
    · intro w hw
      obtain ⟨d, hd, rfl⟩ := out hw
      exact fun h => congrArg Fin.val (deg b c d hb hc hd hbc (linked_iff.mp h))
    · intro w hw
      obtain ⟨a, ha, rfl⟩ := inside hw
      exact fun h => tri a b c ha hb hc (linked_iff.mp h.1) (linked_iff.mp h.2) hbc
  · have sub : L.Sublist U := List.filter_sublist
    have h : (bitEncode L).length ≤ (bitEncode U).length :=
      ((sub.map bitEncode).map delimit).flatten.length_le
    have he := ListNatPair.projection_length_le (decode_pair_fields (decode_pair_fields hx).2).1
    have eq : bitEncode U = bitEncode (E.map Prod.fst) ++ bitEncode (E.map Prod.snd) := by
      change ((U.map bitEncode).map delimit).flatten = _
      rw [show U = E.map Prod.fst ++ E.map Prod.snd from rfl, List.map_append, List.map_append,
        List.flatten_append]
      rfl
    rw [eq, List.length_append] at h
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    omega

/-! ### Polynomial time on raw strings -/

-- Give list scans a total meaning even on invalid payloads. Decoding failures are checked
-- separately, not confused with a successful decode of an empty list.
private def entries (α : Type) [BitstringEncoding α] (s : Bits) : List α :=
  (bitDecode s).getD []

section

variable {α : Type} [BitstringEncoding α] {l : Bits → Bits} {P : Bits → α → Bool}

private theorem polyExistsEntry (d : Bits → α) (hd : ∀ s a, bitDecode s = some a → d s = a)
    (ha : PolyDecodable α) (hl : IsPolyTime l)
    (hp : IsPolyTime fun s => P (firstFrame s) (d (afterFrame s))) :
    IsPolyTime fun s => (entries α (l s)).any (P s) := by
  have scan := polyAnyF (P := fun c t => P c (d t)) hp (c := id) (polyDecode polyEncode) hl
  convert combine Bool.and (polyDecodable_list ha _ hl) scan using 2 with s
  unfold entries
  cases h : bitDecode (α := List α) (l s) with
  | none => rfl
  | some xs =>
    rw [anyF_decode (Q := P s) h (fun t a ht => by rw [hd t a ht]; rfl)]
    rfl

private theorem polyEveryEntry (d : Bits → α) (hd : ∀ s a, bitDecode s = some a → d s = a)
    (ha : PolyDecodable α) (hl : IsPolyTime l)
    (hp : IsPolyTime fun s => P (firstFrame s) (d (afterFrame s))) :
    IsPolyTime fun s => (entries α (l s)).all (P s) := by
  convert polyNotB (polyExistsEntry (P := fun s a => !P s a) d hd ha hl (polyNotB hp))
    using 2 with s
  rw [Bool.eq_iff_iff]; simp

end

private def pairValue (s : Bits) := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private theorem pairValue_eq (s : Bits) (e : ℕ × ℕ) (h : bitDecode s = some e) :
    pairValue s = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem polyLinked {e u v : Bits → Bits} (he : IsPolyTime e)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => linked (entries (ℕ × ℕ) (e s)) (decodeNat (u s)) (decodeNat (v s)) := by
  have occurs {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s =>
      decide ((decodeNat (a s), decodeNat (b s)) ∈ entries (ℕ × ℕ) (e s)) := by
    have scan := polyExistsEntry (P := fun s p => decide (p.1 = decodeNat (a s)) &&
      decide (p.2 = decodeNat (b s))) pairValue pairValue_eq
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat) he
        (combine Bool.and (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp ha))
          (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hb)))
    convert scan using 2 with s
    rw [Bool.eq_iff_iff]; simp
  convert combine Bool.and (polyNotB (polyNatEq hu hv))
    (combine Bool.or (occurs hu hv) (occurs hv hu)) using 2 with s
  simp [linked]

private theorem polyMember {a u : Bits → Bits} (ha : IsPolyTime a) (hu : IsPolyTime u) :
    IsPolyTime fun s => decide (decodeNat (u s) ∈ entries ℕ (a s)) := by
  convert polyExistsEntry (P := fun s v => decide (v = decodeNat (u s))) decodeNat
    (fun _ _ h => Option.some.inj h) polyDecodable_nat ha
    (polyNatEq polyAfterFrame (polyFirstFrame.comp hu)) using 2 with s
  rw [Bool.eq_iff_iff]; simp

private theorem polyOutside {a e : Bits → Bits} (ha : IsPolyTime a) (he : IsPolyTime e)
    {P : Bits → ℕ → Bool} (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (afterFrame s))) :
    IsPolyTime fun s => (outside (entries (ℕ × ℕ) (e s)) (entries ℕ (a s))).all (P s) := by
  let Q (s : Bits) (v : ℕ) := decide (v ∈ entries ℕ (a s)) || P s v
  have step {z : Bits → Bits} (hz : IsPolyTime z) :
      IsPolyTime fun s => Q (firstFrame s) (decodeNat (z s)) := by
    have h := (polyPack polyFirstFrame hz).comp hp
    exact combine Bool.or (polyMember (polyFirstFrame.comp ha) hz)
      (by simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h)
  have scan := polyEveryEntry (P := fun s p => Q s p.1 && Q s p.2) pairValue pairValue_eq
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat) he
    (combine Bool.and (step (polyAfterFrame.comp polyFirstFrame))
      (step (polyAfterFrame.comp polyAfterFrame)))
  convert scan using 2 with s
  rw [Bool.eq_iff_iff]
  simp [outside, Q, or_iff_not_imp_left, forall_and]

private theorem polyCliqueList {a : Bits → Bits} (ha : IsPolyTime a) {P : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (afterFrame s))) :
    IsPolyTime fun s => (entries ℕ (a s)).all (P s) :=
  polyEveryEntry decodeNat (fun _ _ h => Option.some.inj h) polyDecodable_nat ha hp

private theorem polyCheck {a e : Bits → Bits} (ha : IsPolyTime a) (he : IsPolyTime e) :
    IsPolyTime fun s => check (entries (ℕ × ℕ) (e s)) (entries ℕ (a s)) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have a₁ := f.comp ha
  have e₁ := f.comp he
  have a₂ := f.comp a₁
  have e₂ := f.comp e₁
  have e₃ := f.comp e₂
  have b := f.comp r
  have c := f.comp b
  unfold check
  refine combine Bool.and (polyCliqueList ha (polyCliqueList a₁ ?_))
    (polyOutside ha he (polyOutside a₁ e₁ ?_))
  · exact combine Bool.or (polyNatEq b r) (polyLinked e₂ b r)
  · refine combine Bool.or (polyNotB (polyLinked e₂ b r))
      (combine Bool.and (polyOutside a₂ e₂ ?_) (polyCliqueList a₂ ?_))
    · exact combine Bool.or (polyNotB (polyLinked e₃ c r)) (polyNatEq b r)
    · exact polyNotB (combine Bool.and (polyLinked e₃ r c) (polyLinked e₃ r b))

/-! ### Pairing the two certificates -/

private def partitionTest (x l : Bits) : Bool :=
  (bitDecode (α := IndependentDominatingSetInstance) x).isSome &&
    (bitDecode (α := List ℕ) l).isSome &&
    check (entries (ℕ × ℕ) (firstFrame (afterFrame x))) (entries ℕ l)

private theorem partitionTest_eq {x : Bits} {n k : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, k)) (l : Bits) :
    partitionTest x l = ((bitDecode (α := List ℕ) l).isSome && check E (entries ℕ l)) := by
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  simp [partitionTest, hx, entries, he]

-- Keep the original witness bound: the imported NP theorem gives no guarantee about what
-- its verifier does with a longer witness.
private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  (undelimit q.2).isSome && decide ((firstFrame q.2).length ≤ p.eval q.1.length) &&
    V (q.1, firstFrame q.2) && partitionTest q.1 (afterFrame q.2)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hV : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have y := w.comp polyFirstFrame
  have l := w.comp polyAfterFrame
  have size := (polyPair (x.comp (polySize p)) y).comp polyLengthLe
  have nat := polyDecodable_nat
  have inst := polyDecodable_prod nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod nat nat)) nat)
  have test := combine Bool.and (combine Bool.and (inst _ x) (polyDecodable_list nat _ l))
    (polyCheck l ((x.comp polyAfterFrame).comp polyFirstFrame))
  refine polyFromRaw (combine Bool.and (combine Bool.and
    (combine Bool.and (w.comp polyUndelimitIsSome) size) ((polyPair x y).comp hV)) test) ?_
  rintro ⟨s, t⟩
  rw [show bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify, partitionTest]

/-- **INDEPENDENT DOMINATING SET for hereditary sat graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetHereditarySat_mem_NP :
    independentDominatingSetHereditarySatDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, hv⟩ := independentDominatingSetTwoP3Free_mem_NP
  refine ⟨2 * p + 1 + 4 * Polynomial.X, verify p V, polyVerify p hV, fun x => ?_⟩
  cases hx : bitDecode (α := IndependentDominatingSetInstance) x with
  | none => simp [independentDominatingSetHereditarySatDec, hx, verify, partitionTest]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    have eq : independentDominatingSetTwoP3FreeDec x ↔
        IndependentDominatingSetTwoP3Free.WellFormed (n, E, k) ∧
          IndependentDominatingSet.IndependentDominatingSetFeasible (n, E, k) := by
      simp [independentDominatingSetTwoP3FreeDec, hx]
    have base := eq.symm.trans (hv x)
    simp only [independentDominatingSetHereditarySatDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hg, hk⟩, hf⟩
      obtain ⟨w, hwlen, hcheck⟩ := base.mp ⟨⟨hw, excludes_two_paths hg, hk⟩, hf⟩
      obtain ⟨L, hl, hlen⟩ := complete hx hw hg
      refine ⟨delimit w ++ bitEncode L, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
        omega
      · simp [verify, hwlen, hcheck, undelimit_delimit, partitionTest_eq hx, entries,
          bitDecode_bitEncode, hl]
    · rintro ⟨w, -, h⟩
      simp only [verify, partitionTest_eq hx, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, hlen⟩, hcheck⟩, -, hl⟩ := h
      obtain ⟨⟨hw, -, hk⟩, hf⟩ := base.mpr ⟨_, hlen, hcheck⟩
      exact ⟨⟨hw, sound hl, hk⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
