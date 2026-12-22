/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SIMPLE MAX CUT on graphs of maximum degree 3 belongs to NP

The certificate selects `K` distinct edges and supplies two GRAPH COLORING certificates:
an `n`-coloring checks well-formedness of the input graph, and a `2`-coloring of the selected
edges gives the cut. Selection need not preserve order: filtering the original list recovers
at least `K` crossing edges.

The vertex count is binary, so the verifier does not enumerate all vertices. Instead, for
each endpoint of each edge, it looks for a list of at most three vertices covering all its
neighbors. One such list per endpoint suffices; isolated vertices require none.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification (ok gcCheck sound complete witness_length_le isPolyTime_gcCheck)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edges := List (ℕ × ℕ)

/-- Two coloring certificates, the selected edges and the candidate neighbor lists. -/
private abbrev Certificate := Edges × Edges × Edges × List (List ℕ)

private def Covered (E : Edges) (R : List (List ℕ)) (v : ℕ) : Prop :=
  ∃ L ∈ R, L.length ≤ 3 ∧ ∀ e ∈ E, (e.1 = v → e.2 ∈ L) ∧ (e.2 = v → e.1 ∈ L)

private def Pass (i : SimpleMaxCutDegreeThreeInstance) (c : Certificate) : Prop :=
  ok i.1 i.1 i.2.1 c.1 = true ∧ ok i.1 2 c.2.2.1 c.2.1 = true ∧
    0 < i.2.2 ∧ c.2.2.1.length = i.2.2 ∧ (∀ e ∈ c.2.2.1, e ∈ i.2.1) ∧
    ∀ e ∈ i.2.1, Covered i.2.1 c.2.2.2 e.1 ∧ Covered i.2.1 c.2.2.2 e.2

open Classical in
private theorem degree_of_covered {n : ℕ} {E : Edges} {R : List (List ℕ)}
    (h : ∀ e ∈ E, Covered E R e.1 ∧ Covered E R e.2) (v : Fin n) :
    (edgeGraph n E).degree v ≤ 3 := by
  let N := (edgeGraph n E).neighborFinset v
  have adj (w : Fin n) (hw : w ∈ N) : (v.val, w.val) ∈ E ∨ (w.val, v.val) ∈ E :=
    ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2
  change N.card ≤ 3
  by_cases hn : N.Nonempty
  · obtain ⟨w, hw⟩ := hn
    have hv : Covered E R v := (adj w hw).elim (fun he => (h _ he).1) (fun he => (h _ he).2)
    obtain ⟨L, -, hlen, hL⟩ := hv
    have hs : N.map Fin.valEmbedding ⊆ L.toFinset := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr <| (adj u hu).elim (fun he => (hL _ he).1 rfl)
        (fun he => (hL _ he).2 rfl)
    rw [← Finset.card_map Fin.valEmbedding]
    exact (Finset.card_le_card hs).trans ((List.toFinset_card_le _).trans hlen)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- The zero color class cuts all selected edges. -/
private theorem pass_sound {i : SimpleMaxCutDegreeThreeInstance} {c : Certificate}
    (h : Pass i c) : WellFormed i ∧ SimpleMaxCutDegreeThreeFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨A, B, T, R⟩ := c
  obtain ⟨ha, hb, hk, ht, hs, hd⟩ := h
  dsimp only at ha hb hk ht hs hd
  obtain ⟨hw, ⟨col⟩⟩ := sound hb
  change (edgeGraph n T).Coloring (Fin 2) at col
  let S := (Finset.univ.filter fun v : Fin n => col v = 0).map Fin.valEmbedding
  have mem (v : Fin n) : v.val ∈ S ↔ col v = 0 := by
    change Fin.valEmbedding v ∈ S ↔ _
    simp only [S, Finset.mem_map', Finset.mem_filter, Finset.mem_univ, true_and]
  let cut := E.filter fun e => decide (e ∈ T)
  have hsub : T ⊆ cut := fun e he => List.mem_filter.mpr ⟨hs e he, decide_eq_true he⟩
  refine ⟨⟨(sound ha).1, degree_of_covered hd, hk⟩, S, ?_, cut, List.filter_sublist,
    ht ▸ (hw.1.subperm hsub).length_le, ?_⟩
  · intro a ha
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ha
    exact u.isLt
  · intro e he
    have het : e ∈ T := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e het
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have hdiff : col u ≠ col v := col.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl het⟩
    change (u.val ∈ S ∧ v.val ∉ S) ∨ (u.val ∉ S ∧ v.val ∈ S)
    rw [mem, mem]
    omega

open Classical in
/-- Only vertices occurring as endpoints need a row. -/
private theorem rows_exist {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K)) :
    ∃ R : List (List ℕ), R.length = 2 * E.length ∧
      (∀ L ∈ R, L.length ≤ 3 ∧ ∀ a ∈ L, a < n) ∧
      ∀ e ∈ E, Covered E R e.1 ∧ Covered E R e.2 := by
  let row (a : ℕ) := if h : a < n then
    (((edgeGraph n E).neighborFinset ⟨a, h⟩).map Fin.valEmbedding).toList else []
  let ends := E.map Prod.fst ++ E.map Prod.snd
  have hends : ∀ a ∈ ends, a < n := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    · exact (hw.1.2 e he).1
    · exact (hw.1.2 e he).2.1
  have hlen (a : ℕ) (ha : a < n) : (row a).length ≤ 3 := by
    simpa only [row, dite_eq_left ha, Finset.length_toList, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree] using hw.2.1 ⟨a, ha⟩
  have hrow {a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b)
      (he : (a, b) ∈ E ∨ (b, a) ∈ E) : b ∈ row a := by
    simp only [row, dite_eq_left ha, Finset.mem_toList, Finset.mem_map]
    exact ⟨⟨b, hb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ⟨fun h => hne (congrArg Fin.val h), he⟩, rfl⟩
  have cov (a : ℕ) (ha : a ∈ ends) : Covered E (ends.map row) a := by
    refine ⟨row a, List.mem_map_of_mem ha, hlen a (hends a ha), fun e he => ?_⟩
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    constructor <;> rintro rfl
    · exact hrow hu hv hne (Or.inl he)
    · exact hrow hv hu hne.symm (Or.inr he)
  refine ⟨ends.map row, by simp [ends, two_mul], ?_, fun e he =>
    ⟨cov _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      cov _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩⟩
  intro L hL
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
  refine ⟨hlen a (hends a ha), fun b hb => ?_⟩
  simp only [row, dite_eq_left (hends a ha), Finset.mem_toList, Finset.mem_map] at hb
  obtain ⟨v, -, rfl⟩ := hb
  exact v.isLt

/-- Restrict a cut to exactly `K` edges and color their ends by side. -/
private theorem selected_edges {n K : ℕ} {E : Edges} (hw : MaxCut.WellFormed (n, E, K))
    (hf : SimpleMaxCutDegreeThreeFeasible (n, E, K)) :
    ∃ T : Edges, T.Sublist E ∧ T.length = K ∧ GraphColoring.WellFormed (n, T, 2) ∧
      GraphColoring.GraphColoringFeasible (n, T, 2) := by
  obtain ⟨S, -, C, hC, hk, hcross⟩ := hf
  let T := C.take K
  have hs : T.Sublist E := (List.take_sublist K C).trans hC
  refine ⟨T, hs, (List.length_take.trans (min_eq_left hk)),
    ⟨hw.1.sublist hs, fun e he => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, hrev⟩ := hw.2 e (hs.subset he)
    exact ⟨hu, hv, hne, fun h => hrev (hs.subset h)⟩
  · let f (v : Fin n) : Fin 2 := if v.val ∈ S then 0 else 1
    refine ⟨SimpleGraph.Coloring.mk f fun {u v} huv => ?_⟩
    have diff (a b : Fin n) (hab : (a.val, b.val) ∈ T) : f a ≠ f b := by
      rcases hcross _ (List.mem_of_mem_take hab) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [f, ha, hb]
    exact huv.2.elim (diff u v) (fun h => (diff v u h).symm)

/-- The two coloring certificates refer only to endpoints. Each row has at most three
labels, each with bit length at most the bit length of `n`. -/
private theorem pass_complete {x : List Bool} {i : SimpleMaxCutDegreeThreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : SimpleMaxCutDegreeThreeFeasible i) :
    ∃ c : Certificate, Pass i c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨T, hs, ht, hwT, hcolT⟩ := selected_edges hw.1 hf
  obtain ⟨R, hr, hb, hd⟩ := rows_exist hw
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨A, ha, haLen, haB⟩ := complete (K := n) hw.1 hcol
  obtain ⟨B, hc, hcLen, hcB⟩ := complete hwT hcolT
  refine ⟨(A, B, T, R), ⟨ha, hc, hw.2.2, ht, fun _ he => hs.subset he, hd⟩, ?_⟩
  have he : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hT := hs.length_le.trans he
  have hn : n.size ≤ x.length + 1 := by
    have h : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    rw [← h]
    have := length_frames x
    exact (size_decodeNat_le _).trans (by omega)
  have hA := witness_length_le A _ haB
  have hB := witness_length_le B _ hcB
  rw [haLen] at hA
  rw [hcLen] at hB
  have hC := length_encode_list_le T (3 * n.size + 1) fun e h => by
    have h₁ := Nat.size_le_size (hw.1.2 e (hs.subset h)).1.le
    have h₂ := Nat.size_le_size (hw.1.2 e (hs.subset h)).2.1.le
    dsimp only at h₁ h₂
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hR := length_encode_list_le R (3 * (2 * n.size + 1)) fun L h =>
    (list_nat_encode_length_le L n.size fun a ha => Nat.size_le_size ((hb L h).2 a ha).le).trans
      (Nat.mul_le_mul_right _ (hb L h).1)
  rw [hr] at hR
  have hA' := hA.trans (Nat.mul_le_mul he
    (show 6 * (2 * E.length) + 3 ≤ 12 * x.length + 3 by omega))
  have hB' := hB.trans (Nat.mul_le_mul hT
    (show 6 * (2 * T.length) + 3 ≤ 12 * x.length + 3 by omega))
  have hC' := hC.trans (Nat.mul_le_mul hT
    (show 2 * (3 * n.size + 1) + 1 ≤ 6 * x.length + 9 by omega))
  have hR' := hR.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 he)
    (show 2 * (3 * (2 * n.size + 1)) + 1 ≤ 12 * x.length + 19 by omega))
  change (delimit (bitEncode A) ++ (delimit (bitEncode B) ++
    (delimit (bitEncode T) ++ bitEncode R))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith only [hA', hB', hC', hR']

/-! ### Reading the certificate on raw bit strings -/

/-- The context packs a vertex and a candidate row. Check both orientations of an edge. -/
private def coveredEdge (ctx e : List Bool) : Bool :=
  let test (a b : List Bool) := !decide (decodeNat a = decodeNat (firstFrame ctx)) ||
    anyF (fun x y => decide (decodeNat x = decodeNat y)) b (afterFrame ctx)
  test (firstFrame e) (afterFrame e) && test (afterFrame e) (firstFrame e)

/-- The context packs a vertex and the full edge list. -/
private def goodRow (ctx L : List Bool) : Bool :=
  !frameLt (encodeNat 3) L && allF coveredEdge (delimit (firstFrame ctx) ++ L) (afterFrame ctx)

/-- The context packs the edge list and the table of rows. -/
private def endpoints (ctx e : List Bool) : Bool :=
  anyF goodRow (delimit (firstFrame e) ++ firstFrame ctx) (afterFrame ctx) &&
    anyF goodRow (delimit (afterFrame e) ++ firstFrame ctx) (afterFrame ctx)

/-- Compare the decoded labels, not their possibly noncanonical bit representations. -/
private def selectedIn (E T : List Bool) : Bool :=
  allF (fun es t => anyF (fun p q =>
    decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) t es) E T

private def fields (N E K A B T R : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ N)) A &&
    (gcCheck (delimit N ++ (delimit T ++ encodeNat 2)) B &&
    (decide (decodeNat [] < decodeNat K) && (frameCountEq K T &&
    (selectedIn E T && allF endpoints (delimit E ++ R) E))))

private def raw (x w : List Bool) : Bool :=
  fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (afterFrame (afterFrame (afterFrame w)))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SimpleMaxCutDegreeThreeInstance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2)

private theorem forall_frame {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Prop} {ctx x : List Bool} {L : List α} (hx : bitDecode x = some L)
    (hp : ∀ b a, bitDecode b = some a → (P ctx b = true ↔ Q a)) :
    allF P ctx x = true ↔ ∀ a ∈ L, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx fun b a h =>
    Bool.eq_iff_iff.mpr ((hp b a h).trans decide_eq_true_iff.symm)]
  simp

private theorem exists_frame {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Prop} {ctx x : List Bool} {L : List α} (hx : bitDecode x = some L)
    (hp : ∀ b a, bitDecode b = some a → (P ctx b = true ↔ Q a)) :
    anyF P ctx x = true ↔ ∃ a ∈ L, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx fun b a h =>
    Bool.eq_iff_iff.mpr ((hp b a h).trans decide_eq_true_iff.symm)]
  simp

private theorem row_iff {E R : List Bool} {es : Edges} {rs : List (List ℕ)}
    (he : bitDecode E = some es) (hr : bitDecode R = some rs) (v : List Bool) :
    anyF goodRow (delimit v ++ E) R = true ↔ Covered es rs (decodeNat v) := by
  unfold Covered
  refine exists_frame hr fun L l hl => ?_
  have hm (b : List Bool) : anyF (fun x y => decide (decodeNat x = decodeNat y)) b L = true ↔
      decodeNat b ∈ l := by
    rw [exists_frame (Q := fun a => decodeNat b = a) hl fun y a hy => by
      simp only [decide_eq_true_eq, Option.some.inj hy]]
    simp
  have h3 : decodeNat (encodeNat 3) = 3 := Option.some.inj (bitDecode_bitEncode (3 : ℕ))
  simp only [goodRow, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, Bool.not_eq_true',
    frameLt_decode hl, h3, decide_eq_false_iff_not, not_lt]
  refine and_congr_right fun _ => forall_frame he fun e a ha => ?_
  obtain ⟨hu, hw⟩ := decode_pair_fields ha
  simp only [coveredEdge, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hm, Option.some.inj hu,
    Option.some.inj hw, imp_iff_not_or]

private theorem selectedIn_iff {E T : List Bool} {es ts : Edges}
    (he : bitDecode E = some es) (ht : bitDecode T = some ts) :
    selectedIn E T = true ↔ ∀ e ∈ ts, e ∈ es := by
  unfold selectedIn
  refine forall_frame ht fun t a ha => ?_
  rw [exists_frame (Q := fun b => a = b) he]
  · simp
  · intro e b hb
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.inj ha₁, Option.some.inj ha₂,
      Option.some.inj hb₁, Option.some.inj hb₂, Prod.ext_iff]

private theorem coloring_eq {N E C : List Bool} {n : ℕ} {es cs : Edges}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hc : bitDecode C = some cs)
    (k : List Bool) : gcCheck (delimit N ++ (delimit E ++ k)) C = ok n (decodeNat k) es cs := by
  simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, he, hc, GraphColoring.Verification.Top.decode_nat, Option.bind_some,
    Option.map_some, Option.some.inj hn]

private theorem raw_iff {x w : List Bool} {i : SimpleMaxCutDegreeThreeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = true ↔ Pass i c := by
  obtain ⟨hn, hek⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hek
  obtain ⟨ha, hbtr⟩ := decode_pair_fields hw
  obtain ⟨hb, htr⟩ := decode_pair_fields hbtr
  obtain ⟨ht, hr⟩ := decode_pair_fields htr
  have h2 : decodeNat (encodeNat 2) = 2 := Option.some.inj (bitDecode_bitEncode (2 : ℕ))
  simp only [raw, fields, Pass, Bool.and_eq_true, coloring_eq hn he ha, coloring_eq hn ht hb,
    Option.some.inj hn, h2, frameCountEq_decode ht, Option.some.inj hk, decide_eq_true_eq,
    selectedIn_iff he ht, show decodeNat [] = 0 from rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall_frame he fun e a h => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  simp only [endpoints, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, row_iff he hr,
    Option.some.inj hu, Option.some.inj hv]

/-! ### Polynomial running time and membership -/

private theorem polyEndpoints : IsPolyTime fun s => endpoints (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have test {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => !decide (decodeNat (u s) = decodeNat (firstFrame (firstFrame s))) ||
        anyF (fun x y => decide (decodeNat x = decodeNat y)) (v s) (afterFrame (firstFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq hu (f.comp f)))
      (polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) (polyNatEq f a) hv (f.comp a))
  have edge : IsPolyTime fun s => coveredEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (test (a.comp f) (a.comp a)) (test (a.comp a) (a.comp f))
  have row : IsPolyTime fun s => goodRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat 3)) a))
      (polyAllF edge (polyPack (f.comp f) a) (f.comp a))
  exact combine Bool.and (polyAnyF row (polyPack (a.comp f) (f.comp f)) (f.comp a))
    (polyAnyF row (polyPack (a.comp a) (f.comp f)) (f.comp a))

private theorem polySelectedIn {E T : List Bool → List Bool} (he : IsPolyTime E)
    (ht : IsPolyTime T) : IsPolyTime fun s => selectedIn (E s) (T s) := by
  unfold selectedIn
  apply polyAllF _ he ht
  apply polyAnyF _ polyAfterFrame polyFirstFrame
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyRaw {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have n := hx.comp polyFirstFrame
  have e := (hx.comp polyAfterFrame).comp polyFirstFrame
  have k := (hx.comp polyAfterFrame).comp polyAfterFrame
  have a := hw.comp polyFirstFrame
  have b := (hw.comp polyAfterFrame).comp polyFirstFrame
  have tr := (hw.comp polyAfterFrame).comp polyAfterFrame
  have t := tr.comp polyFirstFrame
  have r := tr.comp polyAfterFrame
  have full := (StreamScan.polyPair (polyPack n (polyPack e n)) a).comp isPolyTime_gcCheck
  have part := (StreamScan.polyPair (polyPack n (polyPack t (polyConst (encodeNat 2)))) b).comp
    isPolyTime_gcCheck
  exact combine Bool.and full (combine Bool.and part (combine Bool.and (polyNatLt (polyConst []) k)
    (combine Bool.and (polyFrameCountEq k t) (combine Bool.and (polySelectedIn e t)
      (polyAllF polyEndpoints (polyPack e r) e)))))

private theorem polyVerify : IsPolyTime verify := by
  have edges : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable SimpleMaxCutDegreeThreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod edges (polyDecodable_prod edges
    (polyDecodable_prod edges (polyDecodable_list (polyDecodable_list polyDecodable_nat))))
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  refine polyFromRaw (combine Bool.and (inst _ x)
    (combine Bool.and (cert _ w) (polyRaw x w))) ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **SIMPLE MAX CUT on graphs of maximum degree 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutDegreeThree_mem_NP :
    simpleMaxCutDegreeThreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SimpleMaxCutDegreeThreeInstance) x with
  | none => simp [simpleMaxCutDegreeThreeDec, hx, verify]
  | some i =>
    simp only [simpleMaxCutDegreeThreeDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hp, hlen⟩ := pass_complete hx hw hf
      exact ⟨bitEncode c, hlen, by rw [bitDecode_bitEncode]; rfl,
        (raw_iff hx (bitDecode_bitEncode c)).mpr hp⟩
    · rintro ⟨w, -, dec, h⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp dec
      exact pass_sound ((raw_iff hx hc).mp h)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
