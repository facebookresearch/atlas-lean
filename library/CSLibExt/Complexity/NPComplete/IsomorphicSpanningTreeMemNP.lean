/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# ISOMORPHIC SPANNING TREE belongs to NP

Check the host edge list by using its endpoints as their own colors. For the pattern, check
that it has one fewer edge than vertices and use MAXIMUM LEAF SPANNING TREE at threshold zero
for connectivity. Its verifier's own witness bound is checked explicitly.

Two tables give a permutation and its inverse. It suffices to check the inverse identities on
the endpoints of pattern edges: a nontrivial tree has no isolated vertices. Table lookups use
binary indices directly, without enumerating the vertices of a possibly malformed input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyFromRaw)
open GraphColoring.Verification
open MaximumLeafSpanningTree (maximumLeafSpanningTreeDec maximumLeafSpanningTree_mem_NP)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ### Checking the graphs -/

private theorem self_colors {n : ℕ} {es : Edges} :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, fun h => ?_⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hn, -⟩ := h.2 e he
    exact ⟨ha, hb, ha, hb, hn, hn⟩
  · apply List.Pairwise.imp_of_mem _ h.1
    intro a b ha hb hab
    apply (pairOk_iff _ _).2
    exact ⟨fun he => hab (Prod.ext he.1 he.2), fun he => (h.2 a ha).2.2.2
      ((show b = (a.2, a.1) from Prod.ext he.2.symm he.1.symm) ▸ hb), id, id, id, id⟩

/-- Without loops, duplicates or reversed pairs, entries count undirected edges exactly. -/
private theorem edge_count {n : ℕ} {ts : Edges} (h : GraphColoring.WellFormed (n, ts, n)) :
    Nat.card (edgeGraph n ts).edgeSet = ts.length := by
  let s : Set (ℕ × ℕ) := ↑ts.toFinset
  have mem (e : ℕ × ℕ) : e ∈ s ↔ e ∈ ts := List.mem_toFinset
  have hs : s.ncard = ts.length := by
    rw [show s = ↑ts.toFinset from rfl, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1]
  rw [Nat.card_coe_set_eq, ← hs]
  symm
  refine Set.ncard_congr (fun e he =>
    s((⟨e.1, (h.2 e ((mem e).mp he)).1⟩ : Fin n), ⟨e.2, (h.2 e ((mem e).mp he)).2.1⟩)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨fun eq => (h.2 e ((mem e).mp he)).2.2.1 (congrArg Fin.val eq), Or.inl ((mem e).mp he)⟩
  · intro a b ha hb eq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at eq
    rcases eq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · have he : b = (a.2, a.1) := Prod.ext h₂.symm h₁.symm
      exact ((h.2 a ((mem a).mp ha)).2.2.2 (he ▸ ((mem b).mp hb))).elim
  · rintro ⟨u, v⟩ huv
    change _ ≠ _ ∧ ((u.val, v.val) ∈ ts ∨ (v.val, u.val) ∈ ts) at huv
    rcases huv.2 with he | he
    · exact ⟨_, (mem _).mpr he, rfl⟩
    · exact ⟨_, (mem _).mpr he, Sym2.eq_swap⟩

private theorem pattern_iff {n : ℕ} {ts : Edges} {y : Bits}
    (hy : bitDecode (α := MaximumLeafSpanningTree.MaximumLeafSpanningTreeInstance) y =
      some (n, ts, 0)) :
    (ts.length + 1 = n ∧ maximumLeafSpanningTreeDec y = true) ↔
      GraphColoring.WellFormed (n, ts, n) ∧ (edgeGraph n ts).IsTree := by
  classical
  simp only [maximumLeafSpanningTreeDec, hy, decide_eq_true_eq,
    SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin]
  constructor
  · rintro ⟨hl, ⟨-, hw⟩, t, hsub, -, ht, hc, -⟩
    change t.length = n - 1 at ht
    have he : t = ts := hsub.eq_of_length (by change t.length = ts.length; omega)
    subst t
    exact ⟨hw, hc, by rwa [edge_count (n := n) (ts := ts) hw]⟩
  · rintro ⟨hw, hc, hl⟩
    rw [edge_count hw] at hl
    exact ⟨hl, ⟨by change 0 < n; omega, hw⟩, ts, List.Sublist.refl _, hw.1,
      by change ts.length = n - 1; omega, hc, ∅, le_rfl, by simp⟩

/-! ### Permutation tables -/

/-- Even a malformed table determines a total function, with missing entries read as zero. -/
private def lookup (w : Bits) (v : ℕ) : ℕ :=
  decodeNat (match undelimitBlocks w with | some bs => bs.getD v [] | none => [])

private def table {n : ℕ} (f : Fin n → Fin n) : Bits :=
  bitEncode (List.ofFn fun i => (f i).val)

private theorem lookup_table {n : ℕ} (f : Fin n → Fin n) (v : Fin n) :
    lookup (table f) v.val = (f v).val := by
  have hv : decodeNat (bitEncode v.val) = v.val := Option.some.inj (bitDecode_bitEncode v.val)
  have he := frameAt_decode (bitDecode_bitEncode (List.ofFn fun i => (f i).val))
    (j := bitEncode v.val) (by simp)
  rw [List.getElem_ofFn] at he
  have eq : decodeNat (frameAt (bitEncode v.val) (table f)) = _ := Option.some.inj he
  rw [show decodeNat (frameAt (bitEncode v.val) (table f)) =
      lookup (table f) (decodeNat (bitEncode v.val)) from rfl] at eq
  simpa only [hv, Fin.eta] using eq

private theorem table_length {n : ℕ} (f : Fin n → Fin n) :
    (table f).length ≤ n * (2 * n + 1) := by
  apply bounded_nat_list_encode_length_le _ _ (by simp)
  intro a ha
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
  exact (f v).isLt

private def Fits (es ts : Edges) (f g : ℕ → ℕ) : Prop :=
  ∀ e ∈ ts, g (f e.1) = e.1 ∧ g (f e.2) = e.2 ∧
    ((f e.1, f e.2) ∈ es ∨ (f e.2, f e.1) ∈ es)

private theorem fits_of_feasible {n : ℕ} {es ts : Edges}
    (hw : GraphColoring.WellFormed (n, ts, n))
    (hf : IsomorphicSpanningTreeFeasible (n, es, n, ts)) :
    ∃ f : Fin n ≃ Fin n, Fits es ts (lookup (table f)) (lookup (table f.symm)) := by
  obtain ⟨H, hle, -, ⟨iso⟩⟩ := hf
  let f : Fin n ≃ Fin n := iso.symm.toEquiv
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
  let u : Fin n := ⟨e.1, ha⟩
  let v : Fin n := ⟨e.2, hb⟩
  have hadj : (edgeGraph n ts).Adj u v := ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  have hg : (edgeGraph n es).Adj (f u) (f v) := hle (iso.symm.map_adj_iff.mpr hadj)
  change lookup _ (lookup _ u.val) = u.val ∧ lookup _ (lookup _ v.val) = v.val ∧
    ((lookup _ u.val, lookup _ v.val) ∈ es ∨ (lookup _ v.val, lookup _ u.val) ∈ es)
  simp only [lookup_table, Equiv.symm_apply_apply, true_and]
  exact hg.2

private theorem feasible_of_fits {n : ℕ} {es ts : Edges} {f g : ℕ → ℕ}
    (hw : GraphColoring.WellFormed (n, es, n)) (ht : (edgeGraph n ts).IsTree)
    (hf : Fits es ts f g) : IsomorphicSpanningTreeFeasible (n, es, n, ts) := by
  have hn := Fin.pos_iff_nonempty.mpr ht.connected.nonempty
  let F : Fin n → Fin n := fun u => ⟨f u.val % n, Nat.mod_lt _ hn⟩
  have step {u v : Fin n} (h : (edgeGraph n ts).Adj u v) :
      g (F u).val = u.val ∧ (edgeGraph n es).Adj (F u) (F v) := by
    have hp : g (f u.val) = u.val ∧
        ((f u.val, f v.val) ∈ es ∨ (f v.val, f u.val) ∈ es) := by
      rcases h.2 with he | he
      · exact ⟨(hf _ he).1, (hf _ he).2.2⟩
      · exact ⟨(hf _ he).2.1, (hf _ he).2.2.symm⟩
    have hb : f u.val < n ∧ f v.val < n ∧ f u.val ≠ f v.val := by
      rcases hp.2 with he | he
      · obtain ⟨ha, hb, hn, -⟩ := hw.2 _ he
        exact ⟨ha, hb, hn⟩
      · obtain ⟨ha, hb, hn, -⟩ := hw.2 _ he
        exact ⟨hb, ha, hn.symm⟩
    simp only [F, edgeGraph, SimpleGraph.fromRel_adj, Fin.mk.injEq, Nat.mod_eq_of_lt hb.1,
      Nat.mod_eq_of_lt hb.2.1, ne_eq]
    exact ⟨hp.1, hb.2.2, hp.2⟩
  have inj : Function.Injective F := by
    intro a b hab
    by_contra hne
    let : Nontrivial (Fin n) := ⟨a, b, hne⟩
    obtain ⟨u, hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial a
    obtain ⟨v, hv⟩ := ht.connected.preconnected.exists_adj_of_nontrivial b
    exact hne (Fin.ext (by rw [← (step hu).1, hab, (step hv).1]))
  let e := Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj)
  let iso := SimpleGraph.Iso.comap e.symm (edgeGraph n ts)
  refine ⟨_, ?_, iso.isTree_iff.mpr ht, ⟨iso⟩⟩
  intro u v huv
  have he : (edgeGraph n es).Adj (e (e.symm u)) (e (e.symm v)) := (step huv).2
  simpa [Graph] using he

/-! ### Checking all pattern edges on the raw encoding -/

private def sameEdge (p q : Bits) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let c := decodeNat (firstFrame q)
  let d := decodeNat (afterFrame q)
  decide (a = c) && decide (b = d) || decide (b = c) && decide (a = d)

private def testEdge (ctx e : Bits) : Bool :=
  let A := firstFrame (afterFrame ctx)
  let B := afterFrame (afterFrame ctx)
  let u := frameAt (firstFrame e) A
  let v := frameAt (afterFrame e) A
  decide (decodeNat (frameAt u B) = decodeNat (firstFrame e)) &&
    decide (decodeNat (frameAt v B) = decodeNat (afterFrame e)) &&
    anyF sameEdge (delimit u ++ v) (firstFrame ctx)

private theorem sameEdge_iff {E : Bits} {es : Edges} (he : bitDecode E = some es) (u v : Bits) :
    anyF sameEdge (delimit u ++ v) E = true ↔
      (decodeNat u, decodeNat v) ∈ es ∨ (decodeNat v, decodeNat u) ∈ es := by
  let Q := fun e : ℕ × ℕ =>
    decide ((decodeNat u, decodeNat v) = e ∨ (decodeNat v, decodeNat u) = e)
  rw [anyF_decode (Q := Q) he]
  · simp only [List.any_eq_true, Q, decide_eq_true_eq]
    grind
  · rintro b ⟨a, c⟩ hb
    obtain ⟨ha, hc⟩ := decode_pair_fields hb
    simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, Q, Prod.mk.injEq,
      Bool.decide_or, Bool.decide_and, Option.some.inj ha, Option.some.inj hc]

private theorem lookup_eq (w j : Bits) : decodeNat (frameAt j w) = lookup w (decodeNat j) := rfl

private theorem edges_iff {E T : Bits} {es ts : Edges} (he : bitDecode E = some es)
    (ht : bitDecode T = some ts) (A B : Bits) :
    allF testEdge (delimit E ++ (delimit A ++ B)) T = true ↔
      Fits es ts (lookup A) (lookup B) := by
  let Q := fun e : ℕ × ℕ =>
    decide (lookup B (lookup A e.1) = e.1 ∧ lookup B (lookup A e.2) = e.2 ∧
      ((lookup A e.1, lookup A e.2) ∈ es ∨ (lookup A e.2, lookup A e.1) ∈ es))
  rw [allF_decode (Q := Q) ht]
  · simp only [List.all_eq_true, Q, decide_eq_true_eq, Fits]
  · rintro b ⟨a, c⟩ hb
    obtain ⟨ha, hc⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff]
    simp only [testEdge, Q, firstFrame_delimit, afterFrame_delimit,
      Bool.and_eq_true, decide_eq_true_eq, sameEdge_iff he, lookup_eq, Option.some.inj ha,
      Option.some.inj hc, and_assoc]

private theorem polyTestEdge : IsPolyTime fun s => testEdge (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have D := polyAfterFrame
  have p := F.comp F
  have q := F.comp D
  have u := D.comp F
  have v := D.comp D
  have h : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq p u) (polyNatEq q v))
      (combine Bool.and (polyNatEq q u) (polyNatEq p v))
  have a := polyFrameAt u (q.comp F)
  have b := polyFrameAt v (q.comp F)
  exact combine Bool.and (combine Bool.and (polyNatEq (polyFrameAt a (q.comp D)) u)
    (polyNatEq (polyFrameAt b (q.comp D)) v)) (polyAnyF h (polyPack a b) p)

/-! ### The full verifier -/

private def patternInput (M T : Bits) : Bits := delimit M ++ delimit T

private def fields (p : Polynomial ℕ) (R : Bits × Bits → Bool) (N E M T A B w : Bits) : Bool :=
  let y := patternInput M T
  decide (decodeNat N = decodeNat M) && gcCheck (delimit N ++ (delimit E ++ N)) E &&
    frameCountEq M (delimit [] ++ T) && allF testEdge (delimit E ++ (delimit A ++ B)) T &&
    decide (w.length ≤ p.eval y.length) && R (y, w)

private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := IsomorphicSpanningTreeInstance) x).isSome &&
    fields p R (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (firstFrame (afterFrame w))
      (afterFrame (afterFrame w))

private theorem polyFields (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R)
    {N E M T A B w : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E) (hM : IsPolyTime M)
    (hT : IsPolyTime T) (hA : IsPolyTime A) (hB : IsPolyTime B) (hw : IsPolyTime w) :
    IsPolyTime fun s => fields p R (N s) (E s) (M s) (T s) (A s) (B s) (w s) := by
  have hy : IsPolyTime fun s => patternInput (M s) (T s) := polyPack hM (hT.comp polyDelimit)
  have hb : IsPolyTime fun s =>
      decide ((w s).length ≤ p.eval (patternInput (M s) (T s)).length) := by
    convert (polyPair (hy.comp (polySize p)) hw).comp polyLengthLe using 1
    funext s
    simp
  have hg := (polyPair (polyPack hN (polyPack hE hN)) hE).comp isPolyTime_gcCheck
  have hc := polyFrameCountEq hM (polyPack (Complexity.KeyTheorems.PHCollapse.polyConst []) hT)
  have he := polyAllF polyTestEdge (polyPack hE (polyPack hA hB)) hT
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatEq hN hM) hg) hc) he) hb) ((polyPair hy hw).comp hR)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have U : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp U
  have W := polyAfterFrame.comp U
  have D := X.comp polyAfterFrame
  have S := D.comp polyAfterFrame
  have V := W.comp polyAfterFrame
  have he := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable IsomorphicSpanningTreeInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod he (polyDecodable_prod polyDecodable_nat he))
  have h := combine Bool.and (hi _ X) (polyFields p hR (X.comp polyFirstFrame)
    (D.comp polyFirstFrame) (S.comp polyFirstFrame) (S.comp polyAfterFrame) (W.comp polyFirstFrame)
    (V.comp polyFirstFrame) (V.comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem fields_iff {n m : ℕ} {es ts : Edges} {N E M T : Bits}
    (hN : bitDecode N = some n) (hE : bitDecode E = some es) (hM : bitDecode M = some m)
    (hT : bitDecode T = some ts) (p : Polynomial ℕ) (R : Bits × Bits → Bool) (A B w : Bits) :
    fields p R N E M T A B w = true ↔
      n = m ∧ GraphColoring.WellFormed (n, es, n) ∧ ts.length + 1 = m ∧
      Fits es ts (lookup A) (lookup B) ∧ w.length ≤ p.eval (patternInput M T).length ∧
      R (patternInput M T, w) = true := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ N)) = some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  have hc : frameCountEq M (delimit [] ++ T) = decide (ts.length + 1 = m) := by
    obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hT
    have hl := length_eq_of_mapM_eq_some _ hd
    simp [frameCountEq, blocks_delimit, hb, hl, Option.some.inj hM]
  simp only [fields, gcCheck, hg, hE, hc, Bool.and_eq_true, self_colors, edges_iff hE hT,
    Option.some.inj hN, Option.some.inj hM, decide_eq_true_eq, and_assoc]

private theorem decode_pattern {M T : Bits} {m : ℕ} {ts : Edges}
    (hM : bitDecode M = some m) (hT : bitDecode T = some ts) :
    bitDecode (α := MaximumLeafSpanningTree.MaximumLeafSpanningTreeInstance) (patternInput M T) =
      some (m, ts, 0) := by
  rw [patternInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hM, Option.bind_some, ← List.append_nil (delimit T),
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hT]
  rfl

/-- **ISOMORPHIC SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTree_mem_NP :
    isomorphicSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, R, hR, spec⟩ := maximumLeafSpanningTree_mem_NP
  refine ⟨Polynomial.C 14 * (Polynomial.X + 1) ^ 2 + p.comp (2 * Polynomial.X + 1),
    verify p R, polyVerify p hR, fun x => ?_⟩
  cases hx : bitDecode (α := IsomorphicSpanningTreeInstance) x with
  | none => simp [isomorphicSpanningTreeDec, hx, verify]
  | some i =>
    obtain ⟨n, es, m, ts⟩ := i
    obtain ⟨N, rest, rfl, hN, hr⟩ := decoded_pair_parts hx
    obtain ⟨E, tail, rfl, hE, hs⟩ := decoded_pair_parts hr
    obtain ⟨M, T, rfl, hM, hT⟩ := decoded_pair_parts hs
    have hy := pattern_iff (decode_pattern hM hT)
    simp only [isomorphicSpanningTreeDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, firstFrame_delimit, afterFrame_delimit, fields_iff hN hE hM hT]
    constructor
    · rintro ⟨⟨hg, ht, htree⟩, hf⟩
      have heq : n = m := by
        obtain ⟨_, _, _, ⟨iso⟩⟩ := hf
        exact Fin.equiv_iff_eq.mp ⟨iso.toEquiv⟩
      subst m
      obtain ⟨hl, hyes⟩ := hy.mpr ⟨ht, htree⟩
      obtain ⟨w, hw, hv⟩ := (spec _).mp hyes
      obtain ⟨f, hf⟩ := fits_of_feasible ht hf
      refine ⟨delimit (table f) ++ (delimit (table f.symm) ++ w), ?_, ?_⟩
      · let x := delimit N ++ (delimit E ++ (delimit M ++ T))
        have hi : n ≤ x.length + 1 := by
          have := decoded_list_length_le hT
          simp only [x, List.length_append, length_delimit]
          omega
        have hylen : (patternInput M T).length ≤ 2 * x.length + 1 := by
          simp only [patternInput, x, List.length_append, length_delimit]
          omega
        have hw' := hw.trans (TM2Composition.eval_mono p hylen)
        have hsize := Nat.mul_le_mul hi (show 2 * n + 1 ≤ 2 * (x.length + 1) + 1 by omega)
        have hb : n * (2 * n + 1) ≤ 3 * (x.length + 1) ^ 2 := by nlinarith
        have ha := (table_length f).trans hb
        have hc := (table_length f.symm).trans hb
        have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        change _ ≤ Polynomial.eval x.length _
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one,
          Polynomial.eval_ofNat, Polynomial.eval_comp]
        omega
      · simp only [firstFrame_delimit, afterFrame_delimit]
        exact ⟨trivial, hg, hl, hf, hw, hv⟩
    · rintro ⟨w, -, rfl, hg, hl, hf, hw, hv⟩
      obtain ⟨ht, htree⟩ := hy.mp ⟨hl, (spec _).mpr ⟨_, hw, hv⟩⟩
      exact ⟨⟨hg, ht, htree⟩, feasible_of_fits hg htree hf⟩

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree
