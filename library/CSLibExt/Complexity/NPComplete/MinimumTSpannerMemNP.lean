/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTSpannerDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# MINIMUM t-SPANNER belongs to NP

Use a MAXIMUM LEAF SPANNING TREE certificate with leaf bound zero to check that the
input is a simple connected graph. This also bounds the number of vertices by one more
than the number of listed edges, even though the vertex count is encoded in binary.

The rest of the certificate lists the retained edges. For each input edge we search the
retained list for a walk of length at most `t` joining its ends. Each level of the search
is a loop over frames, and the depth `t` is fixed. Concatenating the distance bounds
along shortest walks gives the required stretch for every pair of vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Edges := List (ℕ × ℕ)

variable {n K t : ℕ} {E F : Edges}

private theorem edge_mono (h : F ⊆ E) : edgeGraph n F ≤ edgeGraph n E := by
  intro u v huv
  simp only [edgeGraph, SimpleGraph.fromRel_adj] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun he => h he) (fun he => h he)⟩

-- Within an input list each unordered edge has a unique orientation. Repeated
-- certificate entries are harmless: they count only once in the graph.
private theorem count_edges (hw : WellFormed (n, E, K)) (h : F ⊆ E) :
    (edgeGraph n F).edgeSet.ncard = F.toFinset.card := by
  have bounds (e : ℕ × ℕ) (he : e ∈ (F.toFinset : Set (ℕ × ℕ))) :=
    hw.1.2 e (h (List.mem_toFinset.mp he))
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e he => s((⟨e.1, (bounds e he).1⟩ : Fin n),
    (⟨e.2, (bounds e he).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun eq => (bounds e he).2.2.1 (congrArg Fin.val eq), Or.inl (List.mem_toFinset.mp he)⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ ha hb he
    simp only [Sym2.eq_iff, Fin.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((bounds _ ha).2.2.2 (h (List.mem_toFinset.mp hb))).elim
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨-, he | he⟩
      · exact ⟨(u.val, v.val), List.mem_toFinset.mpr he, rfl⟩
      · exact ⟨(v.val, u.val), List.mem_toFinset.mpr he, Sym2.eq_swap⟩

private theorem list_of_subgraph {H : SimpleGraph (Fin n)} (hle : H ≤ edgeGraph n E) :
    ∃ F : Edges, F.Sublist E ∧ edgeGraph n F = H := by
  classical
  let keep (e : ℕ × ℕ) := ∃ u v : Fin n, (u.val, v.val) = e ∧ H.Adj u v
  refine ⟨E.filter (fun e => decide (keep e)), List.filter_sublist, ?_⟩
  ext u v
  have key (a b : Fin n) : keep (a.val, b.val) ↔ H.Adj a b := by
    simp [keep, Fin.val_inj]
  simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter, decide_eq_true_eq, key]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have he := hle h
    rw [edgeGraph, SimpleGraph.fromRel_adj] at he
    exact ⟨he.1, he.2.imp (fun m => ⟨m, h⟩) (fun m => ⟨m, h.symm⟩)⟩

/-! ### Certifying connectivity -/

private def zeroLeaves (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ [])

private theorem polyZeroLeaves : IsPolyTime zeroLeaves :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) (polyConst []))

private theorem connected_iff {x : Bits} (hx : bitDecode x = some (n, E, K)) :
    WellFormed (n, E, K) ↔
      MaximumLeafSpanningTree.maximumLeafSpanningTreeDec (zeroLeaves x) = true ∧ 0 < K := by
  classical
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  have hd : bitDecode (zeroLeaves x) = some (n, E, (0 : ℕ)) := by
    simp only [zeroLeaves, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he]
    rfl
  simp only [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hd, decide_eq_true_eq]
  constructor
  · intro hw
    have hc : (edgeGraph n E).Connected := hw.2.1
    obtain ⟨T, hle, ht⟩ := hc.exists_isTree_le
    obtain ⟨L, hL, rfl⟩ := list_of_subgraph hle
    have hnd := hw.1.1.sublist hL
    have hlen := ht.ncard_edgeSet_add_one
    rw [count_edges hw hL.subset, List.toFinset_card_of_nodup hnd, Nat.card_fin] at hlen
    refine ⟨⟨⟨show 0 < n by omega, hw.1⟩, L, hL, hnd, show L.length = n - 1 by omega,
      ht.connected, ∅, Nat.zero_le _, ?_⟩, hw.2.2⟩
    simp
  · rintro ⟨⟨hw, L, hL, -, -, hc, -⟩, hk⟩
    exact ⟨hw.2, hc.mono (edge_mono hL.subset), hk⟩

/-! ### From bounded walks on edges to all distances -/

private def shortWalk (F : Edges) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => decide (u = v) || F.any fun e =>
      (decide (u = e.1) && shortWalk F k e.2 v) || (decide (u = e.2) && shortWalk F k e.1 v)

private theorem shortWalk_iff (hw : WellFormed (n, E, K)) (hs : F ⊆ E) (u v : Fin n) :
    shortWalk F t u v = true ↔ ∃ p : (edgeGraph n F).Walk u v, p.length ≤ t := by
  induction t generalizing u with
  | zero =>
    simp only [shortWalk, decide_eq_true_eq, Fin.val_inj]
    constructor
    · rintro rfl
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p <;> simp_all
  | succ k ih =>
    simp only [shortWalk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Fin.val_inj]
    constructor
    · rintro (rfl | ⟨⟨a, b⟩, he, h⟩)
      · exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨ha, hb, hab, -⟩ := hw.1.2 _ (hs he)
      have step (w : Fin n) (hadj : (edgeGraph n F).Adj u w) (h : shortWalk F k w v = true) :
          ∃ p : (edgeGraph n F).Walk u v, p.length ≤ k + 1 := by
        obtain ⟨p, hp⟩ := (ih w).mp h
        exact ⟨.cons hadj p, Nat.succ_le_succ hp⟩
      simp only at h ha hb hab
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · refine step ⟨b, hb⟩ ?_ h
        rw [edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun eq => hab (congrArg Fin.val eq), Or.inl he⟩
      · refine step ⟨a, ha⟩ ?_ h
        rw [edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun eq => hab (congrArg Fin.val eq.symm), Or.inr he⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons u w v hadj q =>
        have hq := (ih w).mpr ⟨q, Nat.le_of_succ_le_succ hp⟩
        rw [edgeGraph, SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with h | h
        · exact Or.inr ⟨_, h, Or.inl ⟨rfl, hq⟩⟩
        · exact Or.inr ⟨_, h, Or.inr ⟨rfl, hq⟩⟩

private theorem stretch_of_edges {G H : SimpleGraph (Fin n)} (hc : G.Connected)
    (h : ∀ u v, G.Adj u v → H.edist u v ≤ t) (u v : Fin n) :
    H.edist u v ≤ (t : ℕ∞) * G.edist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_edist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u w v h₁ p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    exact SimpleGraph.edist_triangle.trans (add_le_add (h _ _ h₁) ih)

private def passes (t K : ℕ) (E F : Edges) : Bool :=
  decide (0 < K) && !decide (K < F.length) &&
    F.all (fun e => E.any fun f => decide (e = f)) &&
    E.all (fun e => shortWalk F t e.1 e.2)

private theorem passes_iff (hw : WellFormed (n, E, K)) :
    passes t K E F = true ↔ F.length ≤ K ∧ F ⊆ E ∧
      ∀ u v, (edgeGraph n E).Adj u v → (edgeGraph n F).edist u v ≤ t := by
  have hk : 0 < K := hw.2.2
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, hk, true_and, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨hlen, hs⟩, h⟩
    have sub : F ⊆ E := by
      intro e he
      obtain ⟨_, hm, rfl⟩ := hs e he
      exact hm
    have bound (u v : Fin n) (he : (u.val, v.val) ∈ E) : (edgeGraph n F).edist u v ≤ t := by
      obtain ⟨p, hp⟩ := (shortWalk_iff hw sub u v).mp (h _ he)
      exact p.edist_le.trans (by exact_mod_cast hp)
    refine ⟨hlen, sub, fun u v huv => ?_⟩
    rw [edgeGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with he | he
    · exact bound u v he
    · rw [SimpleGraph.edist_comm]
      exact bound v u he
  · rintro ⟨hlen, sub, h⟩
    refine ⟨⟨hlen, fun e he => ⟨e, sub he, rfl⟩⟩, ?_⟩
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := hw.1.2 _ he
    let u : Fin n := ⟨a, ha⟩
    let v : Fin n := ⟨b, hb⟩
    have huv : (edgeGraph n E).Adj u v := by
      rw [edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun eq => hab (congrArg Fin.val eq), Or.inl he⟩
    have hdist := h u v huv
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (hdist.trans_lt (ENat.natCast_lt_top t)).ne
    refine (shortWalk_iff hw sub u v).mpr ⟨p, ?_⟩
    rw [← hp] at hdist
    exact_mod_cast hdist

private theorem passes_sound (hw : WellFormed (n, E, K)) (h : passes t K E F = true) :
    MinimumTSpannerFeasible t (n, E, K) := by
  obtain ⟨hlen, hs, hdist⟩ := (passes_iff hw).mp h
  refine ⟨edgeGraph n F, edge_mono hs, ?_, stretch_of_edges hw.2.1 hdist⟩
  rw [count_edges hw hs]
  exact (List.toFinset_card_le F).trans hlen

private theorem passes_complete {x : Bits} (hx : bitDecode x = some (n, E, K))
    (hw : WellFormed (n, E, K)) (hf : MinimumTSpannerFeasible t (n, E, K)) :
    ∃ F, passes t K E F = true ∧ (bitEncode F).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨H, hle, hcard, hdist⟩ := hf
  obtain ⟨F, hs, rfl⟩ := list_of_subgraph hle
  rw [count_edges hw hs.subset, List.toFinset_card_of_nodup (hw.1.1.sublist hs)] at hcard
  refine ⟨F, (passes_iff hw).mpr ⟨hcard, hs.subset, ?_⟩, ?_⟩
  · intro u v huv
    have h := hdist u v
    rw [show (Graph (n, E, K)).edist u v = 1 from SimpleGraph.edist_eq_one_iff_adj.mpr huv,
      mul_one] at h
    exact h
  · have hc : (edgeGraph n E).Connected := hw.2.1
    have hn := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin, Nat.card_coe_set_eq, count_edges hw (List.Subset.refl E),
      List.toFinset_card_of_nodup hw.1.1] at hn
    change n ≤ E.length + 1 at hn
    have he := decoded_middle_list_length_le hx
    have hl : F.length ≤ E.length := hs.length_le
    apply (GraphColoring.Verification.witness_length_le F n fun e h =>
      ⟨(hw.1.2 _ (hs.subset h)).1, (hw.1.2 _ (hs.subset h)).2.1⟩).trans
    have : F.length * (6 * n + 3) ≤ x.length * (6 * (x.length + 1) + 3) :=
      Nat.mul_le_mul (hl.trans he) (by omega)
    nlinarith

/-! ### Searching the raw edge list -/

-- The context is the list of edges, the start and the target. Try one oriented
-- step `a → b`, then run `next` from `b` to the target.
private def advance (next : Bits → Bits → Bits → Bool) (c a b : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame c)) = decodeNat a) &&
    next (firstFrame c) b (afterFrame (afterFrame c))

private def search : ℕ → Bits → Bits → Bits → Bool
  | 0, _, u, v => decide (decodeNat u = decodeNat v)
  | k + 1, L, u, v => decide (decodeNat u = decodeNat v) ||
      anyF (fun c e => advance (search k) c (firstFrame e) (afterFrame e) ||
        advance (search k) c (afterFrame e) (firstFrame e)) (delimit L ++ (delimit u ++ v)) L

-- A single forward step with no remaining budget tests ordered list membership.
private def listed (L e : Bits) : Bool :=
  anyF (fun c f => advance (search 0) c (firstFrame f) (afterFrame f)) (delimit [] ++ e) L

private def checkBits (t : ℕ) (E F K : Bits) : Bool :=
  decide (decodeNat [] < decodeNat K) && !frameLt K F && allF listed E F &&
    allF (fun c e => search t c (firstFrame e) (afterFrame e)) F E

private theorem search_eq {L : Bits} (hL : bitDecode L = some F) (u v : Bits) :
    search t L u v = shortWalk F t (decodeNat u) (decodeNat v) := by
  induction t generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [search, shortWalk]
    congr 1
    apply anyF_decode hL
    rintro b ⟨a, d⟩ hb
    obtain ⟨ha, hd⟩ := decode_pair_fields hb
    simp only [advance, firstFrame_delimit, afterFrame_delimit, ih, Option.some.inj ha,
      Option.some.inj hd]

private theorem checkBits_eq {A B D : Bits} (ha : bitDecode A = some E)
    (hb : bitDecode B = some F) (hd : bitDecode D = some K) :
    checkBits t A B D = passes t K E F := by
  have sub : allF listed A B = F.all (fun e => E.any fun f => decide (e = f)) := by
    apply allF_decode hb
    rintro e ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    apply anyF_decode ha
    rintro f ⟨a, b⟩ hf
    obtain ⟨ha', hb'⟩ := decode_pair_fields hf
    simp only [advance, search, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv,
      Option.some.inj ha', Option.some.inj hb', Prod.mk.injEq, Bool.decide_and, eq_comm (a := b)]
  simp only [checkBits, frameLt_decode hb, Option.some.inj hd, sub, passes,
    show decodeNat [] = 0 from rfl]
  congr 1
  apply allF_decode ha
  rintro e ⟨u, v⟩ he
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  rw [search_eq hb, Option.some.inj hu, Option.some.inj hv]

private theorem polySearch {L u v : Bits → Bits} (hl : IsPolyTime L) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => search t (L s) (u s) (v s) := by
  induction t generalizing L u v with
  | zero => exact polyNatEq hu hv
  | succ k ih =>
    have hf := polyFirstFrame
    have ha := polyAfterFrame
    have step {a b : Bits → Bits} (h₁ : IsPolyTime a) (h₂ : IsPolyTime b) :
        IsPolyTime fun s => advance (search k) (firstFrame s) (a s) (b s) :=
      combine Bool.and (polyNatEq ((hf.comp ha).comp hf) h₁)
        (ih (hf.comp hf) h₂ ((hf.comp ha).comp ha))
    simp only [search]
    exact combine Bool.or (polyNatEq hu hv) (polyAnyF (combine Bool.or
      (step (ha.comp hf) (ha.comp ha)) (step (ha.comp ha) (ha.comp hf)))
        (polyPack hl (polyPack hu hv)) hl)

private theorem polyCheckBits {A B D : Bits → Bits} (ha : IsPolyTime A) (hb : IsPolyTime B)
    (hd : IsPolyTime D) : IsPolyTime fun s => checkBits t (A s) (B s) (D s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have mem : IsPolyTime fun s => listed (firstFrame s) (afterFrame s) := by
    unfold listed
    exact polyAnyF (combine Bool.and (polyNatEq ((f.comp r).comp f) (r.comp f))
      (polyNatEq (r.comp r) ((f.comp r).comp r))) (polyPack (polyConst []) r) f
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hd)
    (polyNotB (polyFrameLt hd hb))) (polyAllF mem ha hb))
    (polyAllF (P := fun c e => search t c (firstFrame e) (afterFrame e))
      (polySearch (t := t) f (r.comp f) (r.comp r)) hb ha)

/-! ### Combining the two certificates -/

-- A delimited edge list followed by the connectivity certificate. Enforce the
-- original verifier's own length bound: it need not be sound beyond that bound.
private def verify (t : ℕ) (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let x := q.1
  let F := firstFrame q.2
  let w := afterFrame q.2
  (bitDecode (α := MinimumTSpannerInstance) x).isSome && (bitDecode (α := Edges) F).isSome &&
    decide (w.length ≤ p.eval x.length) && R (x, w) &&
    checkBits t (firstFrame (afterFrame x)) F (afterFrame (afterFrame x))

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hr : IsPolyTime R) :
    IsPolyTime (verify t p R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hf := (polyAfterFrame.comp hu).comp polyFirstFrame
  have hw := (polyAfterFrame.comp hu).comp polyAfterFrame
  have edges : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable MinimumTSpannerInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have bound := (polyPair (hx.comp (polySize p)) hw).comp polyLengthLe
  have check := polyCheckBits (t := t) ((hx.comp polyAfterFrame).comp polyFirstFrame) hf
    ((hx.comp polyAfterFrame).comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (inst _ hx) (edges _ hf)) bound) ((polyPair hx hw).comp hr)) check
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify]

private theorem fixed_stretch (t : ℕ) : minimumTSpannerDec t ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, R, hr, hconn⟩ := comp_mem_NP
    MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP polyZeroLeaves
  refine ⟨Polynomial.C 18 * (Polynomial.X + 1) ^ 2 + 1 + p, verify t p R, polyVerify p hr,
    fun x => ?_⟩
  cases hx : bitDecode (α := MinimumTSpannerInstance) x with
  | none => simp [minimumTSpannerDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨he, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
    simp only [minimumTSpannerDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, hpass, hlen⟩ := passes_complete hx hw hf
      obtain ⟨w, hwlen, hwok⟩ := (hconn x).mp ((connected_iff hx).mp hw).1
      refine ⟨delimit (bitEncode F) ++ w, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, bitDecode_bitEncode,
          Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq, true_and, hwlen, hwok,
          checkBits_eq he (bitDecode_bitEncode F) hk, hpass]
    · rintro ⟨z, -, hz⟩
      cases hd : bitDecode (α := Edges) (firstFrame z) with
      | none => simp [verify, hd] at hz
      | some F =>
        simp only [verify, hx, hd, Option.isSome_some, Bool.and_eq_true, true_and,
          decide_eq_true_eq, checkBits_eq he hd hk] at hz
        obtain ⟨⟨hl, hrz⟩, hpass⟩ := hz
        have hpos : 0 < K := by
          simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hpass
          exact hpass.1.1.1
        have hw := (connected_iff hx).mpr ⟨(hconn x).mpr ⟨_, hl, hrz⟩, hpos⟩
        exact ⟨hw, passes_sound hw hpass⟩

-- The fixed-depth verifier works even for 0 and 1; the stated range is that
-- of the NP-completeness problem.
/-- **MINIMUM t-SPANNER belongs to NP for every fixed `t ≥ 2`.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumTSpanner_mem_NP (t : ℕ) (_ht : 2 ≤ t) :
    minimumTSpannerDec t ∈ Cslib.Complexity.NP :=
  fixed_stretch t

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner
