/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeTSpannerDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# TREE t-SPANNER belongs to NP

Guess an edge list `T` with one fewer entry than the vertex count. Use the NP verifier for
MAXIMUM LEAF SPANNING TREE twice, with leaf threshold zero, to certify well-formedness and
connectivity of both the input and `T`. Each call checks its own witness length bound. Thus `T`
is a tree. To test inclusion and stretch, search for walks of length at most one in the input
for each edge of `T`, and of length at most `t` in `T` for each input edge. The latter suffices
by the triangle inequality along a shortest walk. The search nests a fixed number of loops over
edge lists; it never enumerates vertices up to a binary input bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)

/-! ### Edge lists and spanning trees -/

private theorem listed {n : ℕ} {E : Edges} (hw : WellFormed (n, E)) {u v : Fin n}
    (h : (u.val, v.val) ∈ E) : (edgeGraph n E).Adj u v := by
  rw [edgeGraph, fromRel_adj]
  exact ⟨fun he => (hw.2 _ h).2.2.1 (congrArg Fin.val he), Or.inl h⟩

private theorem edge_count {n : ℕ} {E : Edges} (hw : WellFormed (n, E)) :
    Nat.card (edgeGraph n E).edgeSet = E.length := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← List.toFinset_card_of_nodup hw.1]
  symm
  have bounds := fun e (he : e ∈ E.toFinset) => hw.2 e (List.mem_toFinset.mp he)
  refine Finset.card_bij (fun e he => s((⟨e.1, (bounds e he).1⟩ : Fin n),
    (⟨e.2, (bounds e he).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro e he
    exact mem_edgeFinset.mpr (listed hw (List.mem_toFinset.mp he))
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((bounds _ hab).2.2.2 (List.mem_toFinset.mp hcd)).elim
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      have hadj : (edgeGraph n E).Adj u v := mem_edgeFinset.mp he
      rw [edgeGraph, fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem represent {n : ℕ} {E : Edges} {G : SimpleGraph (Fin n)}
    (hle : G ≤ edgeGraph n E) : ∃ T : Edges, T.Sublist E ∧ edgeGraph n T = G := by
  classical
  let keep (e : ℕ × ℕ) := ∃ ha : e.1 < n, ∃ hb : e.2 < n, G.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩
  refine ⟨E.filter (fun e => decide (keep e)), List.filter_sublist, ?_⟩
  ext u v
  rw [edgeGraph, fromRel_adj]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨-, ⟨-, _, _, h⟩ | ⟨-, _, _, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have ha := hle h
    rw [edgeGraph, fromRel_adj] at ha
    refine ⟨h.ne, ?_⟩
    rcases ha.2 with he | he
    · exact Or.inl ⟨he, u.isLt, v.isLt, h⟩
    · exact Or.inr ⟨he, v.isLt, u.isLt, h.symm⟩

/-! ### Fixed-depth search -/

/-- Search from `a` to `b` by trying both orientations of every possible first edge. -/
private def within : ℕ → Edges → ℕ → ℕ → Bool
  | 0, _, a, b => decide (a = b)
  | t + 1, E, a, b => decide (a = b) || E.any fun e =>
      (decide (a = e.1) && within t E e.2 b) || (decide (a = e.2) && within t E e.1 b)

private theorem within_sound {n : ℕ} {E : Edges} (hw : WellFormed (n, E)) (t : ℕ)
    (u v : Fin n) (h : within t E u v = true) : (edgeGraph n E).edist u v ≤ t := by
  induction t generalizing u with
  | zero =>
    have he : u = v := Fin.ext (of_decide_eq_true h)
    simp [he]
  | succ t ih =>
    have step (w : Fin n) (ha : (edgeGraph n E).Adj u w) (hb : within t E w v = true) :
        (edgeGraph n E).edist u v ≤ ↑(t + 1) := by
      refine (SimpleGraph.edist_triangle (v := w)).trans ?_
      rw [edist_eq_one_iff_adj.mpr ha, Nat.cast_add, Nat.cast_one, add_comm (t : ℕ∞)]
      exact add_le_add le_rfl (ih w hb)
    simp only [within, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with he | ⟨⟨a, b⟩, he, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩
    · simp [Fin.ext he]
    · exact step ⟨b, (hw.2 _ he).2.1⟩ (listed hw he) hb
    · exact step ⟨a, (hw.2 _ he).1⟩ (listed hw he).symm hb

private theorem within_walk {n : ℕ} {E : Edges} {u v : Fin n} (p : (edgeGraph n E).Walk u v)
    (t : ℕ) (h : p.length ≤ t) : within t E u v = true := by
  induction p generalizing t with
  | nil => cases t <;> simp [within]
  | @cons u w v ha p ih =>
    cases t with
    | zero => simp at h
    | succ t =>
      have hp := ih t (Nat.le_of_succ_le_succ h)
      rw [edgeGraph, fromRel_adj] at ha
      simp only [within, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases ha.2 with he | he
      · exact Or.inr ⟨_, he, Or.inl ⟨rfl, hp⟩⟩
      · exact Or.inr ⟨_, he, Or.inr ⟨rfl, hp⟩⟩

private theorem search_iff {n : ℕ} {E T : Edges} (hw : WellFormed (n, E))
    (ht : WellFormed (n, T)) (t : ℕ) :
    (E.all fun e => within t T e.1 e.2) = true ↔
      ∀ u v, (edgeGraph n E).Adj u v → (edgeGraph n T).edist u v ≤ t := by
  rw [List.all_eq_true]
  constructor
  · intro h u v ha
    rw [edgeGraph, fromRel_adj] at ha
    rcases ha.2 with he | he
    · exact within_sound ht t u v (h _ he)
    · rw [edist_comm]
      exact within_sound ht t v u (h _ he)
  · intro h e he
    let u : Fin n := ⟨e.1, (hw.2 _ he).1⟩
    let v : Fin n := ⟨e.2, (hw.2 _ he).2.1⟩
    have hd := h u v (listed hw he)
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hd)
    rw [← hp] at hd
    exact within_walk p t (ENat.natCast_le_natCast.mp hd)

private theorem stretch {V : Type} {G T : SimpleGraph V} {t : ℕ} (ht : 0 < t)
    (h : ∀ u v, G.Adj u v → T.edist u v ≤ t) (u v : V) :
    T.edist u v ≤ (t : ℕ∞) * G.edist u v := by
  by_cases ht' : G.edist u v = ⊤
  · rw [ht', ENat.mul_top (by exact_mod_cast ht.ne')]
    exact le_top
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top ht'
  rw [← hp]
  clear ht' hp
  induction p with
  | nil => simp
  | @cons a b c ha p ih =>
    refine (SimpleGraph.edist_triangle (v := b)).trans ?_
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm (_ * _)]
    exact add_le_add (h a b ha) ih

/-! ### Searching directly on framed bit strings -/

/-- For one edge, try both orientations and invoke the shorter search `f` on the remaining
walk. The context holds the edge list, start and destination. -/
private def tryEdge (f : Bits → Bits → Bits → Bool) (c e : Bits) : Bool :=
  let E := firstFrame c
  let a := firstFrame (afterFrame c)
  let b := afterFrame (afterFrame c)
  (decide (decodeNat a = decodeNat (firstFrame e)) && f E (afterFrame e) b) ||
    (decide (decodeNat a = decodeNat (afterFrame e)) && f E (firstFrame e) b)

private def rawWithin : ℕ → Bits → Bits → Bits → Bool
  | 0, _, a, b => decide (decodeNat a = decodeNat b)
  | t + 1, E, a, b => decide (decodeNat a = decodeNat b) ||
      anyF (tryEdge (rawWithin t)) (delimit E ++ (delimit a ++ b)) E

private def search (t : ℕ) (T E : Bits) : Bool :=
  allF (fun F e => rawWithin t F (firstFrame e) (afterFrame e)) T E

private theorem rawWithin_eq {X : Bits} {E : Edges} (hE : bitDecode X = some E) (t : ℕ)
    (a b : Bits) : rawWithin t X a b = within t E (decodeNat a) (decodeNat b) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [rawWithin, within]
    congr 1
    refine anyF_decode hE fun e p he => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    simp only [tryEdge, firstFrame_delimit, afterFrame_delimit, ih, Option.some.inj hu,
      Option.some.inj hv]

private theorem search_eq {X Y : Bits} {E T : Edges} (hT : bitDecode Y = some T)
    (hE : bitDecode X = some E) (t : ℕ) :
    search t Y X = E.all fun e => within t T e.1 e.2 := by
  refine allF_decode hE fun e p he => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  simp only [rawWithin_eq hT, Option.some.inj hu, Option.some.inj hv]

private theorem polyRawWithin (t : ℕ) {X A B : Bits → Bits} (hX : IsPolyTime X)
    (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => rawWithin t (X s) (A s) (B s) := by
  induction t generalizing X A B with
  | zero => exact polyNatEq hA hB
  | succ t ih =>
    have hc := polyFirstFrame
    have ha := (hc.comp polyAfterFrame).comp polyFirstFrame
    have hb := (hc.comp polyAfterFrame).comp polyAfterFrame
    have hu := polyAfterFrame.comp polyFirstFrame
    have hv := polyAfterFrame.comp polyAfterFrame
    have hstep : IsPolyTime fun s => tryEdge (rawWithin t) (firstFrame s) (afterFrame s) :=
      combine Bool.or
        (combine Bool.and (polyNatEq ha hu) (ih (hc.comp hc) hv hb))
        (combine Bool.and (polyNatEq ha hv) (ih (hc.comp hc) hu hb))
    simp only [rawWithin]
    exact combine Bool.or (polyNatEq hA hB) (polyAnyF hstep (polyPack hX (polyPack hA hB)) hX)

private theorem polySearch (t : ℕ) {T E : Bits → Bits} (hT : IsPolyTime T) (hE : IsPolyTime E) :
    IsPolyTime fun s => search t (T s) (E s) := by
  unfold search
  apply polyAllF _ hT hE
  exact polyRawWithin t polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)

/-! ### Two calls to the spanning-tree verifier -/

open MaximumLeafSpanningTree (maximumLeafSpanningTreeDec MaximumLeafSpanningTreeFeasible
  maximumLeafSpanningTree_mem_NP)

/-- Set the leaf threshold to zero, keeping the raw vertex count and edge list. -/
private def inst (N E : Bits) : Bits := delimit N ++ (delimit E ++ bitEncode (0 : ℕ))

private theorem inst_iff {N X : Bits} {n : ℕ} {E : Edges} (hn : bitDecode N = some n)
    (he : bitDecode X = some E) : maximumLeafSpanningTreeDec (inst N X) = true ↔
      (0 < n ∧ WellFormed (n, E)) ∧ MaximumLeafSpanningTreeFeasible (n, E, 0) := by
  have hd : bitDecode (inst N X) = some (n, E, (0 : ℕ)) := by
    simp only [inst, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]
  simp only [maximumLeafSpanningTreeDec, hd, decide_eq_true_eq]
  rfl

private theorem inst_accept {N X : Bits} {n : ℕ} {E T : Edges} (hn : bitDecode N = some n)
    (he : bitDecode X = some E) (hw : WellFormed (n, E)) (hsub : T.Sublist E)
    (hlen : T.length + 1 = n) (hc : (edgeGraph n T).Connected) :
    maximumLeafSpanningTreeDec (inst N X) = true := by
  refine (inst_iff hn he).mpr ⟨⟨by omega, hw⟩, T, hsub, hsub.nodup hw.1, ?_, hc, ∅,
    Nat.zero_le _, ?_⟩
  · change T.length = n - 1
    omega
  · simp

private abbrev Verifier := Bits × Bits → Bool

/-- The inner verifier must be used only with witnesses within its own polynomial bound. -/
private def bounded (p : Polynomial ℕ) (R : Verifier) (x w : Bits) : Bool :=
  decide (w.length ≤ (List.replicate (p.eval x.length) false).length) && R (x, w)

private def extraEdge := delimit (bitEncode ((0, 0) : ℕ × ℕ))

private theorem treeSize {N Y : Bits} {n : ℕ} {T : Edges} (hn : bitDecode N = some n)
    (hy : bitDecode Y = some T) : frameCountEq N (extraEdge ++ Y) = true ↔ T.length + 1 = n := by
  have h : bitDecode (extraEdge ++ Y) = some ((0, 0) :: T) := by
    rw [extraEdge, decode_list_delimit, bitDecode_bitEncode, hy]
    rfl
  rw [frameCountEq_decode h, decide_eq_true_eq, List.length_cons, Option.some.inj hn]

/-- `w` consists of a framed tree list and two witnesses, the first of them framed. -/
private def verify (t : ℕ) (p : Polynomial ℕ) (R : Verifier) (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let E := afterFrame q.1
  let T := firstFrame q.2
  let W := afterFrame q.2
  (bitDecode (α := TreeTSpannerInstance) q.1).isSome && (bitDecode (α := Edges) T).isSome &&
    bounded p R (inst N E) (firstFrame W) && bounded p R (inst N T) (afterFrame W) &&
    frameCountEq N (extraEdge ++ T) && search 1 E T && search t T E

private theorem polyVerify (t : ℕ) (p : Polynomial ℕ) {R : Verifier} (hR : IsPolyTime R) :
    IsPolyTime (verify t p R) := by
  have call {N E W : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E) (hw : IsPolyTime W) :
      IsPolyTime fun s => bounded p R (inst (N s) (E s)) (W s) := by
    have hi := polyPack hn (polyPack he (polyConst (bitEncode (0 : ℕ))))
    exact combine Bool.and ((polyPair (hi.comp (polySize p)) hw).comp polyLengthLe)
      ((polyPair hi hw).comp hR)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hT := hw.comp polyFirstFrame
  have hc := hw.comp polyAfterFrame
  have hList := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hd := combine Bool.and (polyDecodable_prod polyDecodable_nat hList _ hx) (hList _ hT)
  have h₁ := combine Bool.and hd (call hn he (hc.comp polyFirstFrame))
  have h₂ := combine Bool.and h₁ (call hn hT (hc.comp polyAfterFrame))
  have h₃ := combine Bool.and h₂ (polyFrameCountEq hn (polyAppend (polyConst extraEdge) hT))
  have hv := combine Bool.and (combine Bool.and h₃ (polySearch 1 he hT)) (polySearch t hT he)
  refine polyFromRaw hv fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Correctness and certificate length -/

private theorem sound {t : ℕ} (ht : 0 < t) {p : Polynomial ℕ} {R : Verifier}
    (sem : ∀ x, maximumLeafSpanningTreeDec x = true ↔ ∃ w, bounded p R x w = true)
    {x w : Bits} (h : verify t p R (x, w) = true) : treeTSpannerDec t x = true := by
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n, E⟩, hx⟩, ⟨T, hy⟩⟩, hc⟩, hd⟩, hsize⟩, hsub⟩, hdist⟩ := h
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hw := ((inst_iff hn he).mp ((sem _).mpr ⟨_, hc⟩)).1.2
  obtain ⟨⟨-, hT⟩, F, hf, -, hlen, hconn, -⟩ := (inst_iff hn hy).mp ((sem _).mpr ⟨_, hd⟩)
  have hcount := (treeSize hn hy).mp hsize
  change F.length = n - 1 at hlen
  change F.Sublist T at hf
  have : F = T := hf.eq_of_length (by omega)
  subst F
  rw [search_eq he hy, search_iff hT hw] at hsub
  rw [search_eq hy he, search_iff hw hT] at hdist
  simp only [treeTSpannerDec, hx, decide_eq_true_eq]
  refine ⟨hw, edgeGraph n T, ?_, isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩,
    stretch ht hdist⟩
  · intro u v ha
    have hle := hsub u v ha
    rw [Nat.cast_one, edist_le_one_iff_adj_or_eq] at hle
    exact hle.resolve_right ha.ne
  · rw [edge_count hT, Nat.card_fin, hcount]

/-- Bounds both inner inputs and the framed tree list with room for the witness delimiter. -/
private noncomputable def budget : Polynomial ℕ := Polynomial.C 30 * (Polynomial.X + 1) ^ 2

private theorem short {x : Bits} {n : ℕ} {E T : Edges} (hx : bitDecode x = some (n, E))
    (hT : WellFormed (n, T)) (hsub : T.Sublist E) (hlen : T.length + 1 = n)
    {p : Polynomial ℕ} {R : Verifier} {c d : Bits}
    (hc : bounded p R (inst (firstFrame x) (afterFrame x)) c = true)
    (hd : bounded p R (inst (firstFrame x) (bitEncode T)) d = true) :
    (delimit (bitEncode T) ++ (delimit c ++ d)).length ≤
      (budget + Polynomial.C 3 * p.comp budget).eval x.length := by
  have he := decoded_snd_list_length_le hx
  have hl := hsub.length_le
  have henc := GraphColoring.Verification.witness_length_le T n fun e h =>
    ⟨(hT.2 e h).1, (hT.2 e h).2.1⟩
  have hsq : T.length * (6 * n + 3) ≤ 9 * (x.length + 1) ^ 2 := by nlinarith
  have hf := length_frames x
  have hb : budget.eval x.length = 30 * (x.length + 1) ^ 2 := by simp [budget]
  have hbase : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have hz : bitEncode (0 : ℕ) = [] := rfl
  have h₁ : (inst (firstFrame x) (afterFrame x)).length ≤ budget.eval x.length := by
    simp only [inst, List.length_append, length_delimit, hz, List.length_nil]
    omega
  have h₂ : (inst (firstFrame x) (bitEncode T)).length ≤ budget.eval x.length := by
    simp only [inst, List.length_append, length_delimit, hz, List.length_nil]
    omega
  have hc' := TM2Composition.eval_mono p h₁
  have hd' := TM2Composition.eval_mono p h₂
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at hc hd
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp]
  omega

private theorem complete {t : ℕ} {p : Polynomial ℕ} {R : Verifier}
    (sem : ∀ x, maximumLeafSpanningTreeDec x = true ↔ ∃ w, bounded p R x w = true)
    {x : Bits} (h : treeTSpannerDec t x = true) :
    ∃ w : Bits, w.length ≤ (budget + Polynomial.C 3 * p.comp budget).eval x.length ∧
      verify t p R (x, w) = true := by
  cases hx : bitDecode (α := TreeTSpannerInstance) x with
  | none => simp [treeTSpannerDec, hx] at h
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [treeTSpannerDec, hx, decide_eq_true_eq] at h
    obtain ⟨hw, G, hle, htree, hs⟩ := h
    change G ≤ edgeGraph n E at hle
    obtain ⟨T, hsub, rfl⟩ := represent hle
    have hT : WellFormed (n, T) := by
      refine ⟨hsub.nodup hw.1, fun e he => ?_⟩
      obtain ⟨ha, hb, hne, hrev⟩ := hw.2 e (hsub.subset he)
      exact ⟨ha, hb, hne, fun h => hrev (hsub.subset h)⟩
    have hlen := (isTree_iff_connected_and_card.mp htree).2
    rw [edge_count hT, Nat.card_fin] at hlen
    obtain ⟨hn, he⟩ := decode_pair_fields hx
    have hy := bitDecode_bitEncode T
    obtain ⟨c, hc⟩ := (sem _).mp (inst_accept hn he hw hsub hlen htree.connected)
    obtain ⟨d, hd⟩ := (sem _).mp (inst_accept hn hy hT (.refl T) hlen htree.connected)
    refine ⟨delimit (bitEncode T) ++ (delimit c ++ d), short hx hT hsub hlen hc hd, ?_⟩
    simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hy, Option.isSome_some,
      hc, hd, Bool.and_eq_true, treeSize hn hy, hlen, search_eq he hy, search_eq hy he,
      search_iff hT hw, search_iff hw hT, true_and]
    constructor
    · intro u v ha
      exact (edist_eq_one_iff_adj.mpr (hle ha)).le.trans (by simp)
    · intro u v ha
      have hv := hs u v
      change (edgeGraph n T).edist u v ≤ (t : ℕ∞) * (edgeGraph n E).edist u v at hv
      rwa [edist_eq_one_iff_adj.mpr ha, mul_one] at hv

/-- **TREE t-SPANNER belongs to NP for every fixed integer `t ≥ 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem treeTSpanner_mem_NP (t : ℕ) (_ht : 4 ≤ t) :
    treeTSpannerDec t ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, h⟩ := maximumLeafSpanningTree_mem_NP
  have sem : ∀ x, maximumLeafSpanningTreeDec x = true ↔ ∃ w, bounded p R x w = true := by
    intro x
    simpa only [bounded, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] using h x
  refine ⟨budget + Polynomial.C 3 * p.comp budget, verify t p R, polyVerify t p hR,
    fun x => ⟨complete sem, ?_⟩⟩
  rintro ⟨w, -, hw⟩
  exact sound (by omega) sem hw

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
