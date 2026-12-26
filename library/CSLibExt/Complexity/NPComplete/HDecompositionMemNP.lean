/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HDecompositionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# H-DECOMPOSITION belongs to NP

A certificate lists vertex maps from the fixed pattern to the input graph, including images
of isolated pattern vertices. The verifier checks injectivity, range and preservation of edges,
then checks that each listed input edge has exactly one owner. It compares maps pointwise, so
repeating a row does not create a second copy. The verifier for GRAPH COLORING with each vertex
as its own colour checks the input edge list.

One fixed pattern edge distinguishes the copies of a decomposition, so at most as many rows
as listed edges suffice. The vertex count is binary: the verifier compares labels but never
loops up to that count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HDecomposition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open GraphColoring.Verification

variable {m : ℕ} {H : SimpleGraph (Fin m)} {i : HDecompositionInstance}

/-! ### A partition by vertex maps -/

private def ends (p : ℕ × ℕ) : Sym2 ℕ := s(p.1, p.2)

private def Good (H : SimpleGraph (Fin m)) (i : HDecompositionInstance) (f : Fin m → ℕ) : Prop :=
  (∀ a, f a < i.1) ∧ Function.Injective f ∧
    ∀ d : H.Dart, ∃ p ∈ i.2, s(f d.fst, f d.snd) = ends p

private def Hits (H : SimpleGraph (Fin m)) (f : Fin m → ℕ) (e : Sym2 ℕ) : Prop :=
  ∃ d : H.Dart, s(f d.fst, f d.snd) = e

private def Partitions (H : SimpleGraph (Fin m)) (i : HDecompositionInstance)
    (S : Finset (Fin m → ℕ)) : Prop :=
  (∀ f ∈ S, Good H i f) ∧
    ∀ p ∈ i.2, ∃ f ∈ S, Hits H f (ends p) ∧ ∀ g ∈ S, Hits H g (ends p) → g = f

private theorem listed {e : Sym2 (Fin i.1)} (he : e ∈ (Graph i).edgeSet) :
    ∃ p ∈ i.2, Sym2.map Fin.val e = ends p := by
  induction e using Sym2.ind with
  | mk u v =>
    obtain ⟨-, h | h⟩ := (SimpleGraph.mem_edgeSet _).mp he
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, Sym2.eq_swap⟩

private theorem edge_of_listed (hw : WellFormed i) {p : ℕ × ℕ} (hp : p ∈ i.2) :
    ∃ e ∈ (Graph i).edgeSet, Sym2.map Fin.val e = ends p := by
  obtain ⟨hu, hv, hne, -⟩ := hw.2 p hp
  exact ⟨s(⟨p.1, hu⟩, ⟨p.2, hv⟩), (SimpleGraph.mem_edgeSet _).mpr
    ⟨fun h => hne (congrArg Fin.val h), Or.inl hp⟩, rfl⟩

private def Good.copy {f : Fin m → ℕ} (hf : Good H i f) : H.Copy (Graph i) where
  toHom := {
    toFun := fun a => ⟨f a, hf.1 a⟩
    map_rel' := by
      intro a b hab
      obtain ⟨p, hp, he⟩ := hf.2.2 ⟨(a, b), hab⟩
      change s(f a, f b) = s(p.1, p.2) at he
      refine ⟨fun h => hab.ne (hf.2.1 (congrArg Fin.val h)), ?_⟩
      change (f a, f b) ∈ i.2 ∨ (f b, f a) ∈ i.2
      rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl (by rwa [h₁, h₂, Prod.mk.eta])
      · exact Or.inr (by rwa [h₁, h₂, Prod.mk.eta]) }
  injective' := fun _ _ h => hf.2.1 (congrArg Fin.val h)

private theorem hits_iff (c : H.Copy (Graph i)) (e : Sym2 (Fin i.1)) :
    Hits H (fun a => (c a).val) (Sym2.map Fin.val e) ↔ e ∈ Sym2.map c '' H.edgeSet := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.edge, d.edge_mem, Sym2.map.injective Fin.val_injective hd⟩
  · rintro ⟨z, hz, rfl⟩
    induction z using Sym2.ind with
    | mk a b => exact ⟨⟨(a, b), hz⟩, rfl⟩

private theorem sound {hs : List (ℕ × ℕ)} {S : Finset (Fin m → ℕ)}
    (h : Partitions (Pattern m hs) i S) : HDecompositionFeasible m hs i := by
  let t := (Fintype.equivFin ↥S).symm
  let c := fun j => (h.1 (t j) (t j).property).copy
  refine ⟨_, c, fun e he => ?_⟩
  obtain ⟨p, hp, heq⟩ := listed he
  obtain ⟨f, hf, hit, uniq⟩ := h.2 p hp
  have owner (j) : e ∈ Sym2.map (c j) '' (Pattern m hs).edgeSet ↔
      Hits (Pattern m hs) (t j) (ends p) := by
    rw [← hits_iff, heq]
    rfl
  obtain ⟨j, hj⟩ := t.surjective ⟨f, hf⟩
  refine ⟨j, (owner j).mpr (by rw [hj]; exact hit), fun k hk => t.injective ?_⟩
  rw [hj]
  exact Subtype.ext (uniq (t k) (t k).property ((owner k).mp hk))

private theorem good_of_copy (c : H.Copy (Graph i)) : Good H i (fun a => (c a).val) := by
  refine ⟨fun a => (c a).isLt, fun _ _ h => c.injective (Fin.ext h), fun d => ?_⟩
  exact listed (e := s(c d.fst, c d.snd)) (c.toHom.map_adj d.adj)

private theorem maps_of_decomposition {k : ℕ} (c : Fin k → H.Copy (Graph i))
    (hw : WellFormed i)
    (hc : ∀ e ∈ (Graph i).edgeSet, ∃! j, e ∈ Sym2.map (c j) '' H.edgeSet) :
    Partitions H i (List.ofFn fun j a => (c j a).val).toFinset := by
  unfold Partitions
  simp only [List.mem_toFinset, List.mem_ofFn]
  refine ⟨?_, fun p hp => ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact good_of_copy (c j)
  obtain ⟨e, he, heq⟩ := edge_of_listed hw hp
  rw [← heq]
  obtain ⟨j, hj, hu⟩ := hc e he
  refine ⟨_, ⟨j, rfl⟩, (hits_iff (c j) e).mpr hj, ?_⟩
  rintro _ ⟨l, rfl⟩ hl
  rw [hu l ((hits_iff (c l) e).mp hl)]

private theorem copies_le_edges {k : ℕ} (d : H.Dart) (c : Fin k → H.Copy (Graph i))
    (hc : ∀ e ∈ (Graph i).edgeSet, ∃! j, e ∈ Sym2.map (c j) '' H.edgeSet) : k ≤ i.2.length := by
  let e := fun j => s(c j d.fst, c j d.snd)
  have he (j) : e j ∈ (Graph i).edgeSet := (c j).toHom.map_adj d.adj
  choose p hp heq using fun j => listed (he j)
  let f : Fin k → ↥i.2.toFinset := fun j => ⟨p j, List.mem_toFinset.mpr (hp j)⟩
  have hinj : Function.Injective f := by
    intro j l h
    have eq : e j = e l := Sym2.map.injective Fin.val_injective <|
      (heq j).trans ((congrArg ends (show p j = p l from congrArg Subtype.val h)).trans
        (heq l).symm)
    exact (hc (e j) (he j)).unique ⟨d.edge, d.edge_mem, rfl⟩ ⟨d.edge, d.edge_mem, eq.symm⟩
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h.trans (List.toFinset_card_le _)

/-! ### The verifier on raw frames -/

private abbrev Bits := List Bool

private noncomputable def every {α : Type} [Fintype α] (p : α → Bool) : Bool :=
  (Finset.univ : Finset α).toList.all p

private theorem every_iff {α : Type} [Fintype α] {p : α → Bool} :
    every p = true ↔ ∀ a, p a = true := by simp [every]

/-- A row denotes a total vertex map, even if some fields are missing. Only the resulting
map matters; checks for range and injectivity apply to every pattern vertex. -/
private def vertex (r : Bits) (a : Fin m) : ℕ :=
  decodeNat (frameAt (bitEncode a.val) r)

private def rawEnds (e : Bits) : Sym2 ℕ :=
  s(decodeNat (firstFrame e), decodeNat (afterFrame e))

private def matchesEdge (d : H.Dart) (r e : Bits) : Bool :=
  decide (s(vertex r d.fst, vertex r d.snd) = rawEnds e)

open Classical in
private noncomputable def rowOK (H : SimpleGraph (Fin m)) (x r : Bits) : Bool :=
  every (fun a : Fin m => decide (vertex r a < decodeNat (firstFrame x))) &&
    every (fun a : Fin m => every fun b : Fin m =>
      !(decide (vertex r a = vertex r b)) || decide (a = b)) &&
    every fun d : H.Dart => anyF (matchesEdge d) r (afterFrame x)

open Classical in
private noncomputable def hit (H : SimpleGraph (Fin m)) (e r : Bits) : Bool :=
  !every fun d : H.Dart => !(matchesEdge d r e)

/-- The context contains an edge and a candidate owner. Another row must either miss the edge
or describe the same map as the owner. -/
private noncomputable def compatible (H : SimpleGraph (Fin m)) (c r : Bits) : Bool :=
  !(hit H (firstFrame c) r) || every fun a : Fin m =>
    decide (vertex r a = vertex (afterFrame c) a)

private noncomputable def owner (H : SimpleGraph (Fin m)) (c r : Bits) : Bool :=
  hit H (firstFrame c) r &&
    allF (compatible H) (delimit (firstFrame c) ++ r) (afterFrame c)

private noncomputable def covered (H : SimpleGraph (Fin m)) (w e : Bits) : Bool :=
  anyF (owner H) (delimit e ++ w) w

private noncomputable def verify (H : SimpleGraph (Fin m)) (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let es := afterFrame q.1
  (bitDecode (α := HDecompositionInstance) q.1).isSome &&
    gcCheck (delimit n ++ (delimit es ++ n)) es &&
    allF (rowOK H) q.1 q.2 && allF (covered H) q.2 es

private theorem rawEnds_eq {e : Bits} {p : ℕ × ℕ} (he : bitDecode e = some p) :
    rawEnds e = ends p := by
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  unfold rawEnds ends
  rw [show decodeNat (firstFrame e) = p.1 from Option.some.inj ha,
    show decodeNat (afterFrame e) = p.2 from Option.some.inj hb]

private theorem rowOK_iff {x r : Bits} (hx : bitDecode x = some i) :
    rowOK H x r = true ↔ Good H i (vertex r) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have h (d : H.Dart) : anyF (matchesEdge d) r (afterFrame x) =
      i.2.any (fun p => decide (s(vertex r d.fst, vertex r d.snd) = ends p)) := by
    apply anyF_decode he
    intro e p hep
    simp only [matchesEdge, rawEnds_eq hep]
  simp only [rowOK, Bool.and_eq_true, every_iff, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, h, List.any_eq_true,
    show decodeNat (firstFrame x) = i.1 from Option.some.inj hn, Good, Function.Injective,
    and_assoc]

private theorem hit_iff {e r : Bits} : hit H e r = true ↔ Hits H (vertex r) (rawEnds e) := by
  simp only [hit, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, every_iff, matchesEdge,
    decide_eq_true_eq, not_forall, not_not, Hits]

private theorem covered_iff {w e : Bits} {rs : List Bits} (hw : undelimitBlocks w = some rs) :
    covered H w e = true ↔ ∃ f ∈ (rs.map (vertex (m := m))).toFinset, Hits H f (rawEnds e) ∧
      ∀ g ∈ (rs.map (vertex (m := m))).toFinset, Hits H g (rawEnds e) → g = f := by
  simp only [covered, anyF, hw, List.any_eq_true, owner, firstFrame_delimit, afterFrame_delimit,
    Bool.and_eq_true, hit_iff, allF, List.all_eq_true, compatible, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, every_iff, decide_eq_true_eq, ← imp_iff_not_or,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, hh, hu⟩
    refine ⟨_, ⟨r, hr, rfl⟩, hh, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ h
    exact funext (hu s hs h)
  · rintro ⟨_, ⟨r, hr, rfl⟩, hh, hu⟩
    exact ⟨r, hr, hh, fun s hs h => congrFun (hu _ ⟨s, hs, rfl⟩ h)⟩

/-- The identity colouring checks well-formedness without a separate colour certificate. -/
private theorem identity_coloring (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ WellFormed (n, es) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  change ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es at hw
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨eq_or_ne n 0, ?_⟩, ?_⟩
  · intro r hr'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hu, hv, hne, -⟩ := hw p hp
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {p q} hp hq hne => (pairOk_iff _ _).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    apply (hw q hq).2.2.2
    rwa [show (q.2, q.1) = p from Prod.ext h.1.symm h.2.symm]

private theorem verify_iff {x w : Bits} (hx : bitDecode x = some i) :
    verify H (x, w) = true ↔ WellFormed i ∧ ∃ rs, undelimitBlocks w = some rs ∧
      Partitions H i (rs.map (vertex (m := m))).toFinset := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hg : gcCheck (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x))
      (afterFrame x) = true ↔ WellFormed i := by
    simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some, identity_coloring]
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, hg]
  cases hw : undelimitBlocks w with
  | none => simp [allF, hw]
  | some rs =>
    classical
    have hc : allF (covered H) w (afterFrame x) = i.2.all (fun p =>
        decide (∃ f ∈ (rs.map (vertex (m := m))).toFinset, Hits H f (ends p) ∧
          ∀ g ∈ (rs.map (vertex (m := m))).toFinset, Hits H g (ends p) → g = f)) := by
      apply allF_decode he
      intro e p hep
      rw [Bool.eq_iff_iff, covered_iff hw, rawEnds_eq hep, decide_eq_true_eq]
    rw [hc]
    simp only [allF, hw, List.all_eq_true, rowOK_iff hx, Option.some.injEq, exists_eq_left',
      Partitions, List.mem_toFinset, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, decide_eq_true_eq, and_assoc]

/-! ### Polynomial time -/

/-- Conjunction over a fixed finite type only combines finitely many machines. -/
private theorem polyEvery {α : Type} [Fintype α] {p : Bits → α → Bool}
    (hp : ∀ a, IsPolyTime fun x => p x a) : IsPolyTime fun x => every (p x) := by
  unfold every
  generalize (Finset.univ : Finset α).toList = l
  induction l with
  | nil => exact polyHead (polyConst [true])
  | cons a l ih => exact combine Bool.and (hp a) ih

private theorem polyField {R : Bits → Bits} (hr : IsPolyTime R) (a : Fin m) :
    IsPolyTime fun x => frameAt (bitEncode a.val) (R x) :=
  polyFrameAt (polyConst _) hr

private theorem polyMatches (d : H.Dart) {R E : Bits → Bits} (hr : IsPolyTime R)
    (he : IsPolyTime E) : IsPolyTime fun x => matchesEdge d (R x) (E x) := by
  have hu := polyField hr d.fst
  have hv := polyField hr d.snd
  have ha := he.comp polyFirstFrame
  have hb := he.comp polyAfterFrame
  have h := combine Bool.or (combine Bool.and (polyNatEq hu ha) (polyNatEq hv hb))
    (combine Bool.and (polyNatEq hu hb) (polyNatEq hv ha))
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp only [matchesEdge, vertex, rawEnds, decide_eq_true_eq,
    Sym2.eq_iff, Bool.or_eq_true, Bool.and_eq_true, Function.comp_apply]

private theorem polyRowOK (H : SimpleGraph (Fin m)) :
    IsPolyTime fun s => rowOK H (firstFrame s) (afterFrame s) := by
  classical
  unfold rowOK
  refine combine Bool.and (combine Bool.and (polyEvery fun a => ?_)
    (polyEvery fun a => polyEvery fun b => ?_)) (polyEvery fun d => ?_)
  · exact polyNatLt (polyField polyAfterFrame a) (polyFirstFrame.comp polyFirstFrame)
  · exact combine Bool.or (polyNotB (polyNatEq (polyField polyAfterFrame a)
      (polyField polyAfterFrame b))) (polyHead (polyConst [decide (a = b)]))
  · exact polyAnyF (P := matchesEdge d) (polyMatches d polyFirstFrame polyAfterFrame)
      polyAfterFrame (polyFirstFrame.comp polyAfterFrame)

private theorem polyHit (H : SimpleGraph (Fin m)) {E R : Bits → Bits} (he : IsPolyTime E)
    (hr : IsPolyTime R) : IsPolyTime fun x => hit H (E x) (R x) := by
  classical
  unfold hit
  exact polyNotB (polyEvery fun d => polyNotB (polyMatches d hr he))

private theorem polyCovered (H : SimpleGraph (Fin m)) :
    IsPolyTime fun s => covered H (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hc : IsPolyTime fun s => compatible H (firstFrame s) (afterFrame s) := by
    unfold compatible
    refine combine Bool.or (polyNotB (polyHit H (hf.comp hf) ha)) (polyEvery fun a => ?_)
    exact polyNatEq (polyField ha a) (polyField (hf.comp ha) a)
  have ho : IsPolyTime fun s => owner H (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyHit H (hf.comp hf) ha)
      (polyAllF hc (polyPack (hf.comp hf) ha) (hf.comp ha))
  exact polyAnyF ho (polyPack ha hf) hf

private theorem polyVerify (H : SimpleGraph (Fin m)) : IsPolyTime (verify H) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hd : PolyDecodable HDecompositionInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hd _ hx) hg)
    (polyAllF (polyRowOK H) hx hw)) (polyAllF (polyCovered H) hw he)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Encoding a short certificate -/

private def row (c : H.Copy (Graph i)) : Bits := bitEncode (List.ofFn fun a => (c a).val)

private theorem vertex_row (c : H.Copy (Graph i)) : vertex (m := m) (row c) =
    fun a => (c a).val := by
  funext a
  have hj : decodeNat (bitEncode a.val) = a.val := Option.some.inj (bitDecode_bitEncode a.val)
  have hb : decodeNat (bitEncode a.val) < (List.ofFn fun b => (c b).val).length := by
    rw [hj, List.length_ofFn]
    exact a.isLt
  have hd := frameAt_decode (bitDecode_bitEncode (List.ofFn fun b => (c b).val)) hb
  rw [List.getElem_ofFn] at hd
  have hidx : decodeNat (bitEncode a.val) < m := by rwa [List.length_ofFn] at hb
  exact (show vertex (row c) a = (c ⟨_, hidx⟩).val from Option.some.inj hd).trans
    (congrArg (fun b => (c b).val) (Fin.ext hj))

open Polynomial in
private noncomputable def bound (m : ℕ) : Polynomial ℕ :=
  X * (C 2 * (C m * (C 2 * (X + 1) + 1)) + 1)

private theorem short {k : ℕ} (c : Fin k → H.Copy (Graph i)) {x : Bits}
    (hx : bitDecode x = some i) (hk : k ≤ i.2.length) :
    ((List.ofFn fun j => row (c j)).map delimit).flatten.length ≤ (bound m).eval x.length := by
  have hkx := hk.trans (decoded_snd_list_length_le hx)
  have hn : i.1.size ≤ x.length + 1 := by
    have he : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := length_frames x
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by omega)
  let B := m * (2 * (x.length + 1) + 1)
  have hr (j) : (row (c j)).length ≤ B := by
    unfold row
    refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans (by rw [List.length_ofFn])
    intro v hv
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
    exact (Nat.size_le_size (c j a).isLt.le).trans hn
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * B + 1) ?_).trans ?_
  · simp only [List.mem_map, List.mem_ofFn]
    rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hr j)) _
  · simp only [List.length_map, List.length_ofFn, smul_eq_mul, bound, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ hkx

/-- **H-DECOMPOSITION belongs to NP for every fixed `H` with a connected component of at least
three edges.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
public theorem hDecomposition_mem_NP (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    hDecompositionDec m hs ∈ Cslib.Complexity.NP := by
  have hd : Nonempty (Pattern m hs).Dart := by
    obtain ⟨C, hC⟩ := hH.2
    obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (s := C.toSimpleGraph.edgeSet) (by omega)
    induction z using Sym2.ind with
    | mk a b => exact ⟨⟨(a.val, b.val), hz⟩⟩
  refine ⟨bound m, verify (Pattern m hs), polyVerify _, fun x => ?_⟩
  cases hx : bitDecode (α := HDecompositionInstance) x with
  | none => simp [hDecompositionDec, hx, verify]
  | some i =>
    simp only [hDecompositionDec, hx, decide_eq_true_eq, verify_iff hx]
    constructor
    · rintro ⟨hw, k, c, hc⟩
      let rs := List.ofFn fun j => row (c j)
      refine ⟨(rs.map delimit).flatten, short c hx (copies_le_edges hd.some c hc),
        hw, rs, undelimitBlocks_flatten_delimit _, ?_⟩
      simpa only [rs, List.map_ofFn, Function.comp_def, vertex_row] using
        maps_of_decomposition c hw hc
    · rintro ⟨_, -, hw, _, -, hp⟩
      exact ⟨hw, sound hp⟩

end MetaMathlibExt.Complexity.NPComplete.HDecomposition
