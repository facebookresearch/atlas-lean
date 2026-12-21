/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# HAMILTONIAN CIRCUIT for bipartite graphs belongs to NP

`hamiltonianCircuitBipartite_mem_NP` uses a cyclic vertex listing and a two-coloring as its
certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite

open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

section Helpers

open BitstringEncoding Computability ComplexityTheory
open ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Certificate := List ℕ × List Bool

-- The first bit accumulates the result while the remaining frames are consumed.
private def pairwiseStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  (s.headD false && allF P (firstFrame s.tail) (afterFrame s.tail)) :: afterFrame s.tail

private def pairwiseF (P : Bits → Bits → Bool) (xs : Bits) : Bool :=
  ((pairwiseStep P)^[3 * (xs.length + 1) + 1] (true :: xs)).headD false

private theorem pairwiseStep_iterate (P : Bits → Bits → Bool) (k : ℕ)
    (bs : List Bits) (v : Bool) (hk : bs.length ≤ k) :
    ((pairwiseStep P)^[k] (v :: (bs.map delimit).flatten)).headD false = true ↔
      v = true ∧ bs.Pairwise (fun a b => P a b = true) := by
  induction k generalizing v bs with
  | zero =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have he : pairwiseStep P [v] = [v] := by
        simp [pairwiseStep, allF, undelimitBlocks, undelimitBlocksAux]
      simpa [he] using ih [] v (by simp)
    | cons a bs =>
      have hb : bs.length ≤ k := by simpa using hk
      simp only [List.map_cons, List.flatten_cons, pairwiseStep, List.headD_cons,
        List.tail_cons, firstFrame_delimit, afterFrame_delimit, allF,
        undelimitBlocks_flatten_delimit]
      rw [ih bs _ hb]
      simp only [Bool.and_eq_true, List.all_eq_true, List.pairwise_cons]
      tauto

private theorem pairwiseF_decode {α : Type} [BitstringEncoding α] {xs : Bits}
    {as : List α} (h : bitDecode xs = some as) {P : Bits → Bits → Bool} {R : α → α → Prop}
    (hP : ∀ a b x y, bitDecode a = some x → bitDecode b = some y → (P a b = true ↔ R x y)) :
    pairwiseF P xs = true ↔ as.Pairwise R := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := blocks_decode_sound hb
  rw [pairwiseF, pairwiseStep_iterate P _ bs true (by
    have hlen := length_le_length_flatten_delimit bs
    omega)]
  simp only [true_and]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => simp
  | cons ha ht ih =>
    simp only [List.pairwise_cons, ih]
    apply and_congr_left'
    clear ih
    induction ht with
    | nil => simp
    | cons hb _ ih =>
      simpa only [List.forall_mem_cons] using and_congr (hP _ _ _ _ ha hb) ih

private theorem polyPairwise {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) : IsPolyTime (pairwiseF P) := by
  have hId : IsPolyTime (id : Bits → Bits) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyBlocks _ _ _ : IsPolyTime unframeBits) unframeBits_encode
  have hInit : IsPolyTime fun xs : Bits => true :: xs := polyAppend (polyConst [true]) hId
  have hTail := polyTail.comp polyAfterFrame
  have hTest := combine Bool.and (polyHead hId)
    (polyAllF hP (polyTail.comp polyFirstFrame) hTail)
  have hStep : IsPolyTime (pairwiseStep P) :=
    polyAppend (hTest.comp isPolyTime_singleton) hTail
  have hloop := IsPolyTime.iterate hStep 3 (fun s => by
    have h := length_afterFrame_le s.tail
    cases s <;> simp_all [pairwiseStep, length_bitEncode_bits]
    omega)
  unfold pairwiseF
  simpa only [Function.comp_apply, length_bitEncode_bits, List.length_cons] using
    polyHead (hInit.comp hloop)

private abbrev natValue (p : Bits) : ℕ := decodeNat p

private theorem natValue_eq {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    natValue p = n :=
  Option.some.inj h

private def differentEdges (e f : Edge) : Prop :=
  e ≠ f ∧ e ≠ (f.2, f.1)

private def differentEdgesRaw (e f : Bits) : Bool :=
  !(decide (natValue (firstFrame e) = natValue (firstFrame f)) &&
    decide (natValue (afterFrame e) = natValue (afterFrame f))) &&
  !(decide (natValue (firstFrame e) = natValue (afterFrame f)) &&
    decide (natValue (afterFrame e) = natValue (firstFrame f)))

private abbrev edgeOK (n : ℕ) (cs : List Bool) (e : Edge) : Prop :=
  e.1 < n ∧ e.2 < n ∧ cs.getD e.1 false ≠ cs.getD e.2 false

private def colorAt (cs p : Bits) : Bool := (frameAt p cs).headD false

private def edgeOKRaw (nc e : Bits) : Bool :=
  decide (natValue (firstFrame e) < natValue (firstFrame nc)) &&
  decide (natValue (afterFrame e) < natValue (firstFrame nc)) &&
  (colorAt (afterFrame nc) (firstFrame e) != colorAt (afterFrame nc) (afterFrame e))

private abbrev edgeRel (es : List Edge) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

private def edgeRelRaw (es u v : Bits) : Bool :=
  anyF (fun uv e =>
    (decide (natValue (firstFrame uv) = natValue (firstFrame e)) &&
      decide (natValue (afterFrame uv) = natValue (afterFrame e))) ||
    (decide (natValue (firstFrame uv) = natValue (afterFrame e)) &&
      decide (natValue (afterFrame uv) = natValue (firstFrame e))))
    (delimit u ++ v) es

private def checkRaw (x w : Bits) : Bool :=
  let n := firstFrame x
  let es := afterFrame x
  let vs := firstFrame w
  let cs := afterFrame w
  decide (3 ≤ natValue n) && frameCountEq n vs && frameCountEq n cs &&
    allF (fun n v => decide (natValue v < natValue n)) n vs &&
    pairwiseF (fun u v => !decide (natValue u = natValue v)) vs &&
    pairwiseF differentEdgesRaw es && allF edgeOKRaw (delimit n ++ cs) es &&
    all2 edgeRelRaw es vs (afterFrame vs ++ delimit (firstFrame vs))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem polyCheckRaw {X W : Bits → Bits} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hV := hW.comp hF
  have hC := hW.comp hA
  have hthree : IsPolyTime fun s => decide (3 ≤ natValue (firstFrame (X s))) := by
    have h := polyNotB (polyNatLt hN (polyConst (bitEncode (3 : ℕ))))
    convert h using 2 with s
    apply Bool.eq_iff_iff.mpr
    simp
  have hne := polyNotB (polyNatEq hF hA)
  have hfd : IsPolyTime fun s => differentEdgesRaw (firstFrame s) (afterFrame s) := by
    exact combine Bool.and
      (polyNotB (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
        (polyNatEq (hF.comp hA) (hA.comp hA))))
      (polyNotB (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA))
        (polyNatEq (hF.comp hA) (hA.comp hF))))
  have heo : IsPolyTime fun s => edgeOKRaw (firstFrame s) (afterFrame s) := by
    have hcs := hF.comp hA
    have hn := hF.comp hF
    have hu := hA.comp hF
    have hv := hA.comp hA
    exact combine Bool.and (combine Bool.and (polyNatLt hu hn) (polyNatLt hv hn))
      (combine (· != ·) (polyHead (polyFrameAt hu hcs)) (polyHead (polyFrameAt hv hcs)))
  have her : IsPolyTime fun s => edgeRelRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    apply polyAnyF _ (polyPack (hA.comp hF) (hA.comp hA)) hF
    exact combine Bool.or
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
        (polyNatEq (hF.comp hA) (hA.comp hA)))
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA))
        (polyNatEq (hF.comp hA) (hA.comp hF)))
  have hrot := polyAppend (hV.comp hA) ((hV.comp hF).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hthree (polyFrameCountEq hN hV))
      (polyFrameCountEq hN hC)) (polyAllF (polyNatLt hA hF) hN hV))
      (hV.comp (polyPairwise hne))) (hE.comp (polyPairwise hfd)))
    (polyAllF heo (polyPack hN hC) hE)) (polyAll2 her hE hV hrot)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hI : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hC : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hX) (hC _ hW))
    (polyCheckRaw hX hW)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem differentEdgesRaw_iff {p q : Bits} {e f : Edge}
    (hp : bitDecode p = some e) (hq : bitDecode q = some f) :
    differentEdgesRaw p q = true ↔ differentEdges e f := by
  obtain ⟨u, v⟩ := e
  obtain ⟨r, s⟩ := f
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  obtain ⟨hr, hs⟩ := decode_pair_fields hq
  simp [differentEdgesRaw, differentEdges, natValue_eq hu, natValue_eq hv,
    natValue_eq hr, natValue_eq hs]
  tauto

private theorem colorAt_eq {cs : Bits} {colors : List Bool}
    (hc : bitDecode cs = some colors) (p : Bits) (hp : natValue p < colors.length) :
    colorAt cs p = colors.getD (natValue p) false := by
  rw [colorAt, List.getD_eq_getElem _ _ hp, bool_eq_of_decode (frameAt_decode hc hp)]
  rfl

private theorem edgeOKRaw_iff {N cs e : Bits} {n : ℕ} {colors : List Bool} {uv : Edge}
    (hn : bitDecode N = some n) (hc : bitDecode cs = some colors)
    (he : bitDecode e = some uv) (hl : colors.length = n) :
    edgeOKRaw (delimit N ++ cs) e = true ↔ edgeOK n colors uv := by
  obtain ⟨u, v⟩ := uv
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  simp only [edgeOKRaw, firstFrame_delimit, afterFrame_delimit, edgeOK, natValue_eq hn,
    natValue_eq hu, natValue_eq hv, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases h₁ : u < n
  · by_cases h₂ : v < n
    · rw [colorAt_eq hc _ (by rwa [hl, natValue_eq hu]),
        colorAt_eq hc _ (by rwa [hl, natValue_eq hv])]
      simp [h₁, h₂, natValue_eq hu, natValue_eq hv]
    · simp [h₂]
  · simp [h₁]

private theorem edgeRelRaw_eq {es u v : Bits} {edges : List Edge} {a b : ℕ}
    (he : bitDecode es = some edges) (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    edgeRelRaw es u v = decide (edgeRel edges a b) := by
  unfold edgeRelRaw
  rw [anyF_decode he (Q := fun e => decide ((a, b) = e ∨ (b, a) = e))]
  · apply Bool.eq_iff_iff.mpr
    simp only [edgeRel, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
  · rintro p ⟨r, s⟩ hp
    obtain ⟨hr, hs⟩ := decode_pair_fields hp
    apply Bool.eq_iff_iff.mpr
    simp only [firstFrame_delimit, afterFrame_delimit, natValue_eq hu, natValue_eq hv,
      natValue_eq hr, natValue_eq hs, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq]
    tauto

private theorem decode_rotate {s : Bits} {a : ℕ} {l : List ℕ}
    (h : bitDecode s = some (a :: l)) :
    bitDecode (afterFrame s ++ delimit (firstFrame s)) = some (l ++ [a]) := by
  rw [decode_list_nat] at h ⊢
  obtain ⟨bs, hb, hm⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := blocks_decode_sound hb
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    have hm' : decodeNat b = a ∧ bs.map decodeNat = l := by simpa using hm
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    have he : (bs.map delimit).flatten ++ delimit b = ((bs ++ [b]).map delimit).flatten := by
      simp
    rw [he, undelimitBlocks_flatten_delimit]
    simp [hm'.1, hm'.2]

private theorem zip_chain {α : Type} {R : α → α → Prop} (l : List α) :
    (∀ e ∈ l.zip l.tail, R e.1 e.2) ↔ l.IsChain R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simpa [List.isChain_cons_cons] using and_congr Iff.rfl ih

private def Good (i : HamiltonianCycleUndirectedInstance) (vs : List ℕ) (cs : List Bool) : Prop :=
  3 ≤ i.1 ∧ vs.length = i.1 ∧ cs.length = i.1 ∧ (∀ v ∈ vs, v < i.1) ∧ vs.Nodup ∧
    i.2.Pairwise differentEdges ∧ (∀ e ∈ i.2, edgeOK i.1 cs e) ∧
    (vs ++ vs.take 1).IsChain (edgeRel i.2)

private theorem checkRaw_iff {x w : Bits} {i : HamiltonianCycleUndirectedInstance}
    {vs : List ℕ} {cs : List Bool}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (vs, cs)) :
    checkRaw x w = true ↔ Good i vs cs := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hv, hc⟩ := decode_pair_fields hw
  simp only [checkRaw, Good, Bool.and_eq_true, decide_eq_true_eq,
    frameCountEq_decode hv, frameCountEq_decode hc, natValue_eq hn]
  rw [allF_decode hv (fun _ _ h => by rw [natValue_eq h])]
  simp only [List.all_eq_true, decide_eq_true_eq, natValue_eq hn, List.Nodup]
  rw [pairwiseF_decode hv (R := (· ≠ ·)) (fun _ _ _ _ ha hb => by
    simp [natValue_eq ha, natValue_eq hb]),
    pairwiseF_decode he (fun _ _ _ _ hp hq => differentEdgesRaw_iff hp hq)]
  by_cases hl : cs.length = n
  · rw [allF_decode he (Q := fun e => decide (edgeOK n cs e))
      (fun _ _ h => Bool.eq_iff_iff.mpr ((edgeOKRaw_iff hn hc h hl).trans (by simp)))]
    simp only [List.all_eq_true, decide_eq_true_eq, hl, true_and, and_true]
    cases vs with
    | nil =>
      simp only [List.length_nil]
      constructor <;> intro h <;> omega
    | cons a l =>
      rw [all2_decode hv (decode_rotate hv) (fun _ _ _ _ hu hv' => edgeRelRaw_eq he hu hv')]
      have hlen : (a :: l).length = (l ++ [a]).length := by simp
      simp only [hlen, decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      have hz : ((a :: l) ++ [a]).zip ((a :: l) ++ [a]).tail =
          (a :: l).zip (l ++ [a]) := by
        change ((a :: l) ++ [a]).zip (l ++ [a]) = _
        conv => lhs; rw [← List.append_nil (l ++ [a]), List.zip_append hlen]
        simp
      have hchain := zip_chain (R := edgeRel es) ((a :: l) ++ [a])
      simp only [hz] at hchain
      simp only [List.take_succ_cons, List.take_zero]
      tauto
  · tauto

private theorem edgeOK_ne {n : ℕ} {cs : List Bool} {e : Edge} (h : edgeOK n cs e) :
    e.1 ≠ e.2 := fun he => h.2.2 (by rw [he])

private theorem wellFormedEdges {es : List Edge}
    (hp : es.Pairwise differentEdges) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    es.Nodup ∧ ∀ e ∈ es, (e.2, e.1) ∉ es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨hd, hr⟩ := ih hp.2 (fun f hf => hne f (List.mem_cons_of_mem _ hf))
    refine ⟨List.nodup_cons.mpr ⟨fun he => (hp.1 e he).1 rfl, hd⟩, ?_⟩
    intro f hf hrev
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases List.mem_cons.mp hrev with he | he
      · exact hne f List.mem_cons_self (congrArg Prod.snd he)
      · exact (hp.1 _ he).2 (by cases f; rfl)
    · rcases List.mem_cons.mp hrev with he | he
      · exact (hp.1 _ hf).2 he.symm
      · exact hr f hf he

private theorem pairwise_of_wellFormed {i : HamiltonianCycleUndirectedInstance}
    (hw : HamiltonianCycleUndirected.WellFormed i) : i.2.Pairwise differentEdges := by
  have hr : ∀ e ∈ i.2, (e.2, e.1) ∉ i.2 := fun e he => (hw.2.2 e he).2.2.2
  have hd := hw.2.1
  generalize i.2 = es at hr hd ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons] at hd
    refine List.pairwise_cons.mpr ⟨?_, ih (fun f hf hrev =>
      hr f (List.mem_cons_of_mem _ hf) (List.mem_cons_of_mem _ hrev)) hd.2⟩
    intro f hf
    refine ⟨fun h => hd.1 (h ▸ hf), fun h => ?_⟩
    exact hr f (List.mem_cons_of_mem _ hf) (h ▸ List.mem_cons_self)

private theorem adj_iff {i : HamiltonianCycleUndirectedInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ edgeRel i.2 u.val v.val := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, edgeRel]

private theorem adj_of_edgeRel {i : HamiltonianCycleUndirectedInstance}
    {u v : Fin i.1} (hne : ∀ e ∈ i.2, e.1 ≠ e.2) (h : edgeRel i.2 u.val v.val) :
    (Graph i).Adj u v := by
  refine adj_iff.mpr ⟨?_, h⟩
  rintro rfl
  exact h.elim (fun he => hne _ he rfl) (fun he => hne _ he rfl)

private theorem bipartite_of_colors {i : HamiltonianCycleUndirectedInstance} {cs : List Bool}
    (hc : ∀ e ∈ i.2, edgeOK i.1 cs e) : (Graph i).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if cs.getD v.val false then 1 else 0) ?_⟩
  intro u v huv h
  have heq : cs.getD u.val false = cs.getD v.val false := by
    cases hu : cs.getD u.val false <;> cases hv : cs.getD v.val false <;> simp_all
  exact (adj_iff.mp huv).2.elim (fun he => (hc _ he).2.2 heq)
    (fun he => (hc _ he).2.2 heq.symm)

private theorem colors_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i) :
    ∃ cs : List Bool, cs.length = i.1 ∧ ∀ e ∈ i.2, edgeOK i.1 cs e := by
  obtain ⟨c⟩ := hw.2
  let cs := List.ofFn fun v : Fin i.1 => decide ((c v).val = 1)
  refine ⟨cs, List.length_ofFn, ?_⟩
  rintro ⟨u, v⟩ he
  obtain ⟨hu, hv, huv, _⟩ := hw.1.2.2 _ he
  refine ⟨hu, hv, ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa [cs] using hu),
    List.getD_eq_getElem _ _ (by simpa [cs] using hv)]
  simp only [cs, List.getElem_ofFn]
  let a : Fin i.1 := ⟨u, hu⟩
  let b : Fin i.1 := ⟨v, hv⟩
  change decide ((c a).val = 1) ≠ decide ((c b).val = 1)
  have hne := c.valid (adj_iff.mpr ⟨fun h => huv (congrArg Fin.val h), Or.inl he⟩ :
    (Graph i).Adj a b)
  generalize c a = A at hne ⊢
  generalize c b = B at hne ⊢
  revert A B
  decide

private theorem hamiltonian_of_listing {i : HamiltonianCycleUndirectedInstance}
    {vs : List ℕ} (h₃ : 3 ≤ i.1) (hlen : vs.length = i.1)
    (hbound : ∀ v ∈ vs, v < i.1) (hnd : vs.Nodup)
    (hne : ∀ e ∈ i.2, e.1 ≠ e.2) (hch : (vs ++ vs.take 1).IsChain (edgeRel i.2)) :
    (Graph i).IsHamiltonian := by
  let f (v : ℕ) : Fin i.1 := ⟨v % i.1, Nat.mod_lt _ (by omega)⟩
  have hval : (vs.map f).map Fin.val = vs := by
    rw [List.map_map]
    calc
      _ = vs.map id := List.map_congr_left (fun v hv => Nat.mod_eq_of_lt (hbound _ hv))
      _ = vs := List.map_id _
  have hmaplen : (vs.map f).length = i.1 := by simpa using hlen
  have hmapnd : (vs.map f).Nodup := List.Nodup.of_map Fin.val (hval.symm ▸ hnd)
  have hcover : ∀ v : Fin i.1, v ∈ vs.map f := by
    classical
    have hcard : (vs.map f).toFinset.card = Fintype.card (Fin i.1) := by
      rw [List.toFinset_card_of_nodup hmapnd, hmaplen, Fintype.card_fin]
    intro v
    have hv : v ∈ (vs.map f).toFinset := by rw [Finset.eq_univ_of_card _ hcard]; simp
    simpa using hv
  have hch' : ((vs.map f) ++ (vs.map f).take 1).IsChain (Graph i).Adj := by
    refine List.IsChain.imp (R := fun a b : Fin i.1 => edgeRel i.2 a.val b.val)
      (fun _ _ h => adj_of_edgeRel hne h) ?_
    rw [← List.isChain_map, List.map_append, List.map_take, hval]
    exact hch
  generalize vs.map f = fs at hmaplen hmapnd hcover hch'
  cases fs with
  | nil => simp at hmaplen; omega
  | cons a l =>
    have hperm : (l ++ [a]).Perm (a :: l) := by simp
    refine SimpleGraph.IsHamiltonian.of_cyclic_list _ ((a :: l) ++ [a]) (by simp)
      (by simp) ?_ (by simpa using hperm.nodup_iff.mpr hmapnd)
      (fun v => by simpa using hperm.mem_iff.mpr (hcover v))
      (by simpa using h₃.trans_eq hmaplen.symm)
    simpa using hch'

private theorem good_sound {i : HamiltonianCycleUndirectedInstance} {vs : List ℕ}
    {cs : List Bool} (h : Good i vs cs) :
    WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨h₃, hlen, _, hb, hd, hp, hc, hch⟩ := h
  have hn : ∀ e ∈ i.2, e.1 ≠ e.2 := fun e he => edgeOK_ne (hc e he)
  obtain ⟨hed, hrev⟩ := wellFormedEdges hp hn
  refine ⟨⟨⟨by omega, hed, fun e he => ?_⟩, bipartite_of_colors hc⟩,
    h₃, hamiltonian_of_listing h₃ hlen hb hd hn hch⟩
  exact ⟨(hc e he).1, (hc e he).2.1, hn e he, hrev e he⟩

private theorem listing_complete {i : HamiltonianCycleUndirectedInstance}
    (h₃ : 3 ≤ i.1) (hh : (Graph i).IsHamiltonian) :
    ∃ vs : List ℕ, vs.length = i.1 ∧ (∀ v ∈ vs, v < i.1) ∧ vs.Nodup ∧
      (vs ++ vs.take 1).IsChain (edgeRel i.2) := by
  obtain ⟨v, p, hp⟩ := hh (by simp; omega)
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h q =>
    have hnd := hp.isHamiltonian_tail.isPath.support_nodup
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ hp.not_nil,
      SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
    have hlen : q.support.length = i.1 := by
      rw [SimpleGraph.Walk.length_support]
      simpa only [SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
    refine ⟨q.support.map Fin.val, by simpa using hlen, ?_,
      hnd.map Fin.val_injective, ?_⟩
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ j _ rfl
      exact j.isLt
    · rw [← List.map_take, ← List.map_append, List.isChain_map]
      refine List.IsChain.imp (R := (Graph i).Adj) (fun _ _ hab => (adj_iff.mp hab).2) ?_
      rw [List.isChain_append]
      refine ⟨q.isChain_adj_support, ?_, ?_⟩
      · cases q.support <;> simp
      · intro a ha b hb
        have ha' : a = v := by
          simpa [List.getLast?_eq_some_getLast, q.support_ne_nil] using ha.symm
        have hb' : b = q.support.head q.support_ne_nil := by
          rw [List.head?_take, ite_eq_right (by decide : ¬ (1 : ℕ) = 0),
            List.head?_eq_some_head q.support_ne_nil] at hb
          exact (Option.some.inj hb).symm
        subst a b
        simpa using h

private theorem subset_endpoints {es : List Edge} {vs : List ℕ}
    (h : (vs ++ vs.take 1).IsChain (edgeRel es)) :
    vs ⊆ es.flatMap (fun e => [e.1, e.2]) := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hs : j + 1 < (vs ++ vs.take 1).length := by
    simp only [List.length_append, List.length_take]
    omega
  have he := List.isChain_iff_getElem.mp h j hs
  rw [List.getElem_append_left hj] at he
  rcases he with he | he
  · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
  · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩

private theorem length_endpoints (es : List Edge) :
    (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih => simp [ih]; omega

private theorem cert_length {i : HamiltonianCycleUndirectedInstance} {x : Bits}
    {vs : List ℕ} {cs : List Bool} (hx : bitDecode x = some i) (hg : Good i vs cs) :
    (bitEncode (vs, cs)).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨_, hvs, hcs, hb, hd, _, _, he⟩ := hg
  dsimp only at hvs hcs hb he
  have hn := hd.length_le_of_subset (subset_endpoints he)
  rw [length_endpoints] at hn
  have hE := decoded_snd_list_length_le hx
  have hn' : n ≤ 2 * x.length := by
    change vs.length ≤ 2 * es.length at hn
    omega
  have hvs' := bounded_nat_list_encode_length_le vs n hvs.le hb
  have hm := Nat.mul_le_mul hn' (show 2 * n + 1 ≤ 4 * x.length + 1 by omega)
  change (delimit (bitEncode vs) ++ bitEncode cs).length ≤ _
  rw [List.length_append, length_delimit, length_bitEncode_bits, hcs]
  nlinarith

private theorem membership : hamiltonianCircuitBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, ?_⟩
  intro x
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitBipartiteDec, verify, hx]
  | some i =>
    simp only [hamiltonianCircuitBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h₃, hh⟩
      obtain ⟨vs, hv, hb, hd, hch⟩ := listing_complete h₃ hh
      obtain ⟨cs, hc, he⟩ := colors_complete hw
      have hg : Good i vs cs := ⟨h₃, hv, hc, hb, hd, pairwise_of_wellFormed hw.1, he, hch⟩
      have hpair : bitDecode (bitEncode (vs, cs)) = some (vs, cs) := bitDecode_bitEncode _
      refine ⟨bitEncode (vs, cs), ?_, ?_⟩
      · simpa using cert_length hx hg
      · simp [verify, hx, hpair, (checkRaw_iff hx hpair).mpr hg]
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hd] at hw
      | some c =>
        obtain ⟨vs, cs⟩ := c
        have hcheck : checkRaw x w = true := by simpa [verify, hx, hd] using hw
        exact good_sound ((checkRaw_iff hx hd).mp hcheck)

end Helpers

/-- **HAMILTONIAN CIRCUIT for bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitBipartite_mem_NP :
    hamiltonianCircuitBipartiteDec ∈ Cslib.Complexity.NP
    := by exact membership

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite
