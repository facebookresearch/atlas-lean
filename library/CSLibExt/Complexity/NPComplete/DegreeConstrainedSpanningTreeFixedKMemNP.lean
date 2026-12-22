/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.GetD
import MathlibExt.Computability.TuringMachine.Composition

/-!
# DEGREE CONSTRAINED SPANNING TREE with fixed bound belongs to NP

Guess a subgraph `T` and one list of at most `K` edges per vertex. Every edge of `T` must
occur in the input and in both endpoint lists. Extra entries in those lists do no harm.
Use MAXIMUM LEAF SPANNING TREE with leaf threshold zero twice: on the input to check
well-formedness, and on `T` to get a spanning tree. The tree inherits the degree bound,
and its edges can be put in input order. Conversely a solution serves as `T` itself.

The verifier also checks the two subsidiary witness lengths against their own input sizes.
It scans only supplied lists, never a range of the binary vertex count. The range used to
construct a witness is small on yes-instances because the input contains at least `n - 1`
edges. For positive `K`, the test `K - 1 < n` checks the instance bound `K ≤ n` directly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open DegreeConstrainedSpanningTree (DegreeConstrainedSpanningTreeFeasible)
open MaximumLeafSpanningTree (maximumLeafSpanningTreeDec MaximumLeafSpanningTreeFeasible)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Word := List Bool

/-! ### Incidence lists -/

private def covers (E : Edges) (R : List Edges) (e : ℕ × ℕ) : Prop :=
  e ∈ E ∧ e ∈ R.getD e.1 [] ∧ e ∈ R.getD e.2 []

private theorem tree_of_cover {K n : ℕ} {E T : Edges} {R : List Edges}
    (ht : MaximumLeafSpanningTreeFeasible (n, T, 0)) (hr : ∀ r ∈ R, r.length ≤ K)
    (hc : ∀ e ∈ T, covers E R e) :
    DegreeConstrainedSpanningTreeFeasible (withBound K (n, E)) := by
  obtain ⟨U, hsub, hnd, hlen, hconn, -⟩ := ht
  have hUE : U ⊆ E := fun {_} he => (hc _ (hsub.subset he)).1
  obtain ⟨S, hp, hs⟩ := hnd.subperm hUE
  have hS := hp.nodup_iff.mpr hnd
  refine ⟨S, hs, hS, hp.length_eq.trans hlen, ?_, ?_⟩
  · have heq : Cslib.Complexity.Karp.edgeGraph n S = Cslib.Complexity.Karp.edgeGraph n U := by
      ext i j
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hp.mem_iff]
    exact heq.symm ▸ hconn
  · rintro v _ ⟨D, hd, hl, hv⟩
    have hin : D ⊆ R.getD v [] := by
      intro e he
      have he' := (hc _ (hsub.subset (hp.mem_iff.mp (hd.subset he)))).2
      rcases hv e he with rfl | rfl
      · exact he'.1
      · exact he'.2
    have hlim : (R.getD v []).length ≤ K := by
      by_cases h : v < R.length
      · rw [List.getD_eq_getElem _ _ h]
        exact hr _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (le_of_not_gt h)]
        exact Nat.zero_le _
    have := ((hS.sublist hd).subperm hin).length_le.trans hlim
    change D.length = K + 1 at hl
    omega

private def rows (n : ℕ) (T : Edges) : List Edges :=
  (List.range n).map fun v => T.filter fun e => decide (e.1 = v ∨ e.2 = v)

private theorem rows_cover {n : ℕ} {T E : Edges} (hsub : T.Sublist E)
    (hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n) : ∀ e ∈ T, covers E (rows n T) e := by
  intro e he
  have h (v : ℕ) (hv : v < n) (ht : e.1 = v ∨ e.2 = v) : e ∈ (rows n T).getD v [] := by
    rw [List.getD_eq_getElem _ _ (by simpa [rows] using hv)]
    simp [rows, he, ht]
  exact ⟨hsub.subset he, h _ (hb e he).1 (.inl rfl), h _ (hb e he).2 (.inr rfl)⟩

private theorem rows_short {K n : ℕ} {T : Edges}
    (h : ∀ v < n, ¬ ∃ D : Edges, D.Sublist T ∧ D.length = K + 1 ∧ ∀ e ∈ D, e.1 = v ∨ e.2 = v) :
    ∀ r ∈ rows n T, r.length ≤ K := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
  by_contra! hlong
  apply h v (List.mem_range.mp hv)
  have ht := List.take_sublist (K + 1) (T.filter fun e => decide (e.1 = v ∨ e.2 = v))
  refine ⟨_, ht.trans List.filter_sublist, ?_, ?_⟩
  · rw [List.length_take, min_eq_left hlong]
  · intro e he
    exact of_decide_eq_true (List.mem_filter.mp (ht.subset he)).2

/-! ### The checks on raw strings -/

private def endpoints (e : Word) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private theorem endpoints_eq {e : Word} {a : ℕ × ℕ} (he : bitDecode e = some a) :
    endpoints e = a :=
  Prod.ext (Option.some.inj (decode_pair_fields he).1) (Option.some.inj (decode_pair_fields he).2)

-- Compare decoded endpoints: a number in the input need not use its canonical encoding.
private def supported (c e : Word) : Bool :=
  let R := afterFrame c
  let occurs := anyF (fun a b => decide (endpoints a = endpoints b)) e
  occurs (firstFrame c) &&
    (frameLt (firstFrame e) R && occurs (frameAt (firstFrame e) R)) &&
    (frameLt (afterFrame e) R && occurs (frameAt (afterFrame e) R))

private theorem supported_iff {Ew Rw e : Word} {E : Edges} {R : List Edges} {a : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hR : bitDecode Rw = some R) (he : bitDecode e = some a) :
    supported (delimit Ew ++ Rw) e = true ↔ covers E R a := by
  let occurs := anyF (fun u v => decide (endpoints u = endpoints v)) e
  have mem {w : Word} {L : Edges} (hw : bitDecode w = some L) : occurs w = true ↔ a ∈ L := by
    unfold occurs
    rw [anyF_decode (Q := fun b => decide (a = b)) hw fun v b hv => by
      rw [endpoints_eq he, endpoints_eq hv]]
    simp
  have row (j : Word) : (frameLt j Rw && occurs (frameAt j Rw)) = true ↔
      a ∈ R.getD (decodeNat j) [] := by
    rw [Bool.and_eq_true, frameLt_decode hR, decide_eq_true_eq]
    by_cases hj : decodeNat j < R.length
    · rw [and_iff_right hj, mem (frameAt_decode hR hj), List.getD_eq_getElem _ _ hj]
    · simp [hj]
  simp only [supported, firstFrame_delimit, afterFrame_delimit]
  rw [Bool.and_eq_true, Bool.and_eq_true, mem hE, row, row, and_assoc]
  rw [Option.some.inj (decode_pair_fields he).1, Option.some.inj (decode_pair_fields he).2]
  rfl

private def localChecks (K : ℕ) (N E T R : Word) : Bool :=
  decide (decodeNat (bitEncode (K - 1)) < decodeNat N) &&
    allF (fun k r => !frameLt k r) (bitEncode K) R && allF supported (delimit E ++ R) T

private theorem localChecks_iff {K n : ℕ} (hK : 0 < K) {N Ew Tw Rw : Word} {E T : Edges}
    {R : List Edges}
    (hn : bitDecode (α := ℕ) N = some n) (he : bitDecode Ew = some E)
    (ht : bitDecode Tw = some T) (hr : bitDecode Rw = some R) :
    localChecks K N Ew Tw Rw = true ↔
      (K ≤ n ∧ ∀ r ∈ R, r.length ≤ K) ∧ ∀ e ∈ T, covers E R e := by
  classical
  unfold localChecks
  rw [allF_decode (Q := fun r => !decide (K < r.length)) hr fun w r h => by
        simp [frameLt_decode h],
      allF_decode (Q := fun e => decide (covers E R e)) ht fun w e h => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, supported_iff he hr h]]
  simp [Option.some.inj hn, show K - 1 < n ↔ K ≤ n by omega]

private theorem polyLocalChecks (K : ℕ) {N E T R : Word → Word} (hn : IsPolyTime N)
    (he : IsPolyTime E) (ht : IsPolyTime T) (hr : IsPolyTime R) :
    IsPolyTime fun s => localChecks K (N s) (E s) (T s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have eq : IsPolyTime fun s => decide (endpoints (firstFrame s) = endpoints (afterFrame s)) := by
    simp only [endpoints, Prod.mk.injEq, Bool.decide_and]
    exact combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have side {j : Word → Word} (hj : IsPolyTime j) : IsPolyTime fun s =>
      frameLt (j s) (afterFrame (firstFrame s)) &&
        anyF (fun a b => decide (endpoints a = endpoints b)) (afterFrame s)
          (frameAt (j s) (afterFrame (firstFrame s))) :=
    combine Bool.and (polyFrameLt hj (F.comp A)) (polyAnyF eq A (polyFrameAt hj (F.comp A)))
  have edge : IsPolyTime fun s => supported (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyAnyF eq A (F.comp F)) (side (A.comp F)))
      (side (A.comp A))
  have hk := polyConst (bitEncode K)
  have hmin := polyNatLt (polyConst (bitEncode (K - 1))) hn
  exact combine Bool.and (combine Bool.and hmin
    (polyAllF (P := fun k r => !frameLt k r) (polyNotB (polyFrameLt F A)) hk hr))
    (polyAllF edge (polyPack he hr) ht)

/-! ### Two calls to the maximum-leaf verifier -/

private def zeroLeaf (N E : Word) : Word := delimit N ++ (delimit E ++ bitEncode (0 : ℕ))

private theorem zeroLeaf_iff {N Ew : Word} {n : ℕ} {E : Edges}
    (hn : bitDecode (α := ℕ) N = some n) (he : bitDecode Ew = some E) :
    maximumLeafSpanningTreeDec (zeroLeaf N Ew) = true ↔
      MaximumLeafSpanningTree.WellFormed (n, E, 0) ∧ MaximumLeafSpanningTreeFeasible (n, E, 0) := by
  simp only [maximumLeafSpanningTreeDec, zeroLeaf,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some, decide_eq_true_eq]

private abbrev Test := Word × Word → Bool

private def bounded (p : Polynomial ℕ) (V : Test) (x w : Word) : Bool :=
  decide (w.length ≤ p.eval x.length) && V (x, w)

private theorem polyBounded (p : Polynomial ℕ) {V : Test} (hV : IsPolyTime V)
    {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => bounded p V (x s) (w s) := by
  have h := (polyPair (hx.comp (polySize p)) hw).comp polyLengthLe
  simp only [Function.comp_def, List.length_replicate] at h
  exact combine Bool.and h ((polyPair hx hw).comp hV)

private def check (K : ℕ) (p : Polynomial ℕ) (V : Test) (x T R u v : Word) : Bool :=
  (bitDecode (α := DegreeConstrainedSpanningTreeFixedKInstance) x).isSome &&
    (bitDecode (α := Edges) T).isSome && (bitDecode (α := List Edges) R).isSome &&
    localChecks K (firstFrame x) (afterFrame x) T R &&
    bounded p V (zeroLeaf (firstFrame x) (afterFrame x)) u &&
    bounded p V (zeroLeaf (firstFrame x) T) v

private def verify (K : ℕ) (p : Polynomial ℕ) (V : Test) (q : Word × Word) : Bool :=
  let w := q.2
  let rest := afterFrame (afterFrame w)
  check K p V q.1 (firstFrame w) (firstFrame (afterFrame w)) (firstFrame rest) (afterFrame rest)

private theorem polyVerify (K : ℕ) (p : Polynomial ℕ) {V : Test} (hV : IsPolyTime V) :
    IsPolyTime (verify K p V) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht := hw.comp polyFirstFrame
  have hr := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hs := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hd : PolyDecodable Edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hdX := polyDecodable_prod polyDecodable_nat hd
  have formats := combine Bool.and (combine Bool.and (hdX _ hx) (hd _ ht))
    (polyDecodable_list hd _ hr)
  have hzero := polyConst (bitEncode (0 : ℕ))
  have first := polyBounded p hV (polyPack hn (polyPack he hzero)) (hs.comp polyFirstFrame)
  have second := polyBounded p hV (polyPack hn (polyPack ht hzero)) (hs.comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and formats
    (polyLocalChecks K hn he ht hr)) first) second
  apply polyFromRaw h
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private def certifies (p : Polynomial ℕ) (V : Test) : Prop :=
  ∀ x, maximumLeafSpanningTreeDec x = true ↔
    ∃ w : Word, w.length ≤ p.eval x.length ∧ V (x, w) = true

private theorem sound {K : ℕ} (hK : 0 < K) {p : Polynomial ℕ} {V : Test} (spec : certifies p V)
    {x T R u v : Word} (h : check K p V x T R u v = true) :
    degreeConstrainedSpanningTreeFixedKDec K x = true := by
  simp only [check, bounded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, ht⟩, hr⟩, hlocal⟩, hu⟩, hv⟩ := h
  obtain ⟨⟨n, E⟩, hx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨⟨hk, hshort⟩, hcover⟩ := (localChecks_iff hK hn he ht hr).mp hlocal
  have hwf := ((zeroLeaf_iff hn he).mp ((spec _).mpr ⟨u, hu⟩)).1
  have htree := ((zeroLeaf_iff hn ht).mp ((spec _).mpr ⟨v, hv⟩)).2
  simp only [degreeConstrainedSpanningTreeFixedKDec, hx, decide_eq_true_eq]
  exact ⟨⟨hwf, hk⟩, tree_of_cover htree hshort hcover⟩

/-! ### Constructing a short witness -/

private def pack (n : ℕ) (T : Edges) (u v : Word) : Word :=
  delimit (bitEncode T) ++ (delimit (bitEncode (rows n T)) ++ (delimit u ++ v))

open Polynomial in
private noncomputable def budget (p : Polynomial ℕ) : Polynomial ℕ :=
  let b := (X + 1) * (C 6 * (X + 1) + C 3)
  let r := (X + 1) * (C 2 * b + 1)
  let m := C 2 * X + C 2 * b + C 2
  C 2 * b + C 2 * r + C 3 * p.comp m + C 3

private theorem pack_length {n : ℕ} {T : Edges} {x u v : Word} {p : Polynomial ℕ}
    (hn : n ≤ x.length + 1) (ht : T.length ≤ x.length)
    (hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n)
    (hu : u.length ≤ p.eval (zeroLeaf (firstFrame x) (afterFrame x)).length)
    (hv : v.length ≤ p.eval (zeroLeaf (firstFrame x) (bitEncode T)).length) :
    (pack n T u v).length ≤ (budget p).eval x.length := by
  let b := (x.length + 1) * (6 * (x.length + 1) + 3)
  have bound {L : Edges} (hl : L.Sublist T) : (bitEncode L).length ≤ b := by
    apply (GraphColoring.Verification.witness_length_le L n fun e he => hb e (hl.subset he)).trans
    exact Nat.mul_le_mul (hl.length_le.trans (ht.trans (Nat.le_succ _))) (by omega)
  have hT := bound (List.Sublist.refl T)
  have hR : (bitEncode (rows n T)).length ≤ (x.length + 1) * (2 * b + 1) := by
    apply (MaximumLeafSpanningTree.length_encode_list_le (rows n T) (B := b) ?_).trans
    · exact Nat.mul_le_mul_right _ (by simpa [rows] using hn)
    · intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact bound List.filter_sublist
  have hx := length_frames x
  have hxb : x.length ≤ b := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have aux (w : Word) (hw : w.length ≤ b) :
      p.eval (zeroLeaf (firstFrame x) w).length ≤ p.eval (2 * x.length + 2 * b + 2) := by
    apply TM2Composition.eval_mono
    simp only [zeroLeaf, List.length_append, length_delimit, show bitEncode (0 : ℕ) = [] from rfl,
      List.length_nil]
    omega
  have hu' := hu.trans (aux _ ((length_afterFrame_le _).trans hxb))
  have hv' := hv.trans (aux _ hT)
  simp only [pack, List.length_append, length_delimit, budget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_comp]
  unfold b at *
  omega

private theorem complete {K : ℕ} (hK : 0 < K) {p : Polynomial ℕ} {V : Test} (spec : certifies p V)
    {x : Word} (h : degreeConstrainedSpanningTreeFixedKDec K x = true) :
    ∃ w : Word, w.length ≤ (budget p).eval x.length ∧ verify K p V (x, w) = true := by
  cases hx : bitDecode (α := DegreeConstrainedSpanningTreeFixedKInstance) x with
  | none => simp [degreeConstrainedSpanningTreeFixedKDec, hx] at h
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [degreeConstrainedSpanningTreeFixedKDec, hx, decide_eq_true_eq] at h
    simp only [WellFormed, DegreeConstrainedSpanningTreeFeasible, withBound] at h
    obtain ⟨⟨hw, hk⟩, T, hsub, hnd, hlen, hconn, hdeg⟩ := h
    obtain ⟨hn, he⟩ := decode_pair_fields hx
    have hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n := fun e he' =>
      ⟨(hw.2.2 e (hsub.subset he')).1, (hw.2.2 e (hsub.subset he')).2.1⟩
    have hwT : MaximumLeafSpanningTree.WellFormed (n, T, 0) := by
      refine ⟨hw.1, hnd, fun e he' => ?_⟩
      have hs := hw.2.2 e (hsub.subset he')
      exact ⟨hs.1, hs.2.1, hs.2.2.1, fun hrev => hs.2.2.2 (hsub.subset hrev)⟩
    have feasible (L : Edges) (hl : T.Sublist L) : MaximumLeafSpanningTreeFeasible (n, L, 0) :=
      ⟨T, hl, hnd, hlen, hconn, ∅, Nat.zero_le _, by simp⟩
    obtain ⟨u, hu, huV⟩ := (spec _).mp ((zeroLeaf_iff hn he).mpr ⟨hw, feasible E hsub⟩)
    obtain ⟨v, hv, hvV⟩ := (spec _).mp ((zeroLeaf_iff hn (bitDecode_bitEncode T)).mpr
      ⟨hwT, feasible T (.refl _)⟩)
    have ht := hsub.length_le.trans (decoded_snd_list_length_le hx)
    refine ⟨pack n T u v, pack_length (by omega) ht hb hu hv, ?_⟩
    simp only [verify, pack, firstFrame_delimit, afterFrame_delimit, check, hx,
      bitDecode_bitEncode, Option.isSome_some, Bool.and_eq_true, bounded, decide_eq_true_eq,
      true_and]
    exact ⟨⟨(localChecks_iff hK hn he (bitDecode_bitEncode T)
      (bitDecode_bitEncode (rows n T))).mpr ⟨⟨hk, rows_short hdeg⟩, rows_cover hsub hb⟩,
      hu, huV⟩, hv, hvV⟩

/-- **DEGREE CONSTRAINED SPANNING TREE belongs to NP for every fixed `K ≥ 2`.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem degreeConstrainedSpanningTreeFixedK_mem_NP (K : ℕ) (hK : 2 ≤ K) :
    degreeConstrainedSpanningTreeFixedKDec K ∈ Cslib.Complexity.NP := by
  have hpos : 0 < K := by omega
  obtain ⟨p, V, hV, spec⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  refine ⟨budget p, verify K p V, polyVerify K p hV, fun x => ⟨complete hpos spec, ?_⟩⟩
  rintro ⟨w, -, hw⟩
  exact sound hpos (p := p) (V := V) spec (x := x) (T := firstFrame w)
    (R := firstFrame (afterFrame w)) (u := firstFrame (afterFrame (afterFrame w)))
    (v := afterFrame (afterFrame (afterFrame w))) hw

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK
