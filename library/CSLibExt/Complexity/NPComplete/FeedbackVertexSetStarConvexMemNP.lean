/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# FEEDBACK VERTEX SET on star convex bipartite graphs belongs to NP

This module proves `feedbackVertexSetStarConvex_mem_NP`: the decision problem
`feedbackVertexSetStarConvexDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
  (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw polySize
  polyLengthLe)

-- The certificate verified here, on top of a certificate for the bipartite problem, is a pair
-- `(xs, c)`: a list `xs` of the vertices of the centre's side `X` and the centre `c`. A vertex
-- `y` outside `X` is joined only to `X`, and the star on `X` induces a preconnected graph on the
-- neighbourhood of `y` exactly when `y` is adjacent to `c` or has at most one neighbour. It
-- suffices to test the listed side on edge endpoints, since isolated vertices impose nothing.

/-! ## Star convexity on decoded instances -/

/-- `v` occurs in `xs`. -/
private def listed (xs : List ℕ) (v : ℕ) : Bool := xs.any fun u => decide (v = u)

/-- The edge `e` joins `y` and `z`, in either order. -/
private def joins (y z : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (y = e.1) && decide (z = e.2)) || (decide (y = e.2) && decide (z = e.1))

/-- If the edge `e` has the end `y`, its other end is `z`. -/
private def leadsTo (y z : ℕ) (e : ℕ × ℕ) : Bool :=
  (!decide (y = e.1) || decide (z = e.2)) && (!decide (y = e.2) || decide (z = e.1))

/-- The end `y` of an edge to `z` is listed, adjacent to the centre `c`, or joined to `z` only. -/
private def endOk (es : List (ℕ × ℕ)) (xs : List ℕ) (c y z : ℕ) : Bool :=
  listed xs y || es.any (joins y c) || es.all (leadsTo y z)

/-- The star convexity test on a decoded instance and certificate. -/
private def starCheck (i : FeedbackVertexSetInstance) (s : List ℕ × ℕ) : Bool :=
  decide (0 < i.2.2) && decide (s.2 < i.1) && listed s.1 s.2 &&
    i.2.1.all fun e => (listed s.1 e.1 != listed s.1 e.2) &&
      endOk i.2.1 s.1 s.2 e.1 e.2 && endOk i.2.1 s.1 s.2 e.2 e.1

private theorem listed_iff {xs : List ℕ} {v : ℕ} : listed xs v = true ↔ v ∈ xs := by
  simp [listed]

private theorem eq_of_leadsTo_fst {y z w : ℕ} (h : leadsTo y z (y, w) = true) : z = w := by
  by_contra hne
  simp [leadsTo, hne] at h

private theorem eq_of_leadsTo_snd {y z w : ℕ} (h : leadsTo y z (w, y) = true) : z = w := by
  by_contra hne
  simp [leadsTo, hne] at h

private theorem leadsTo_of {y z : ℕ} {e : ℕ × ℕ} (h₁ : y = e.1 → z = e.2)
    (h₂ : y = e.2 → z = e.1) : leadsTo y z e = true := by
  have k₁ : (!decide (y = e.1) || decide (z = e.2)) = true := by
    by_cases a : y = e.1
    · simp [h₁ a]
    · simp [a]
  have k₂ : (!decide (y = e.2) || decide (z = e.1)) = true := by
    by_cases a : y = e.2
    · simp [h₂ a]
    · simp [a]
  simp only [leadsTo, k₁, k₂, Bool.and_self]

private theorem nat_eq {p : Bits} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    decodeNat p = a :=
  Option.some.inj h

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := by
  change (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The test at the two ends of every edge, read off at adjacent vertices. -/
private theorem starCheck_adj {n K : ℕ} {es : List (ℕ × ℕ)} {s : List ℕ × ℕ}
    (h : starCheck (n, es, K) s = true) {y z : Fin n} (hyz : (Graph (n, es, K)).Adj y z) :
    (listed s.1 y.val != listed s.1 z.val) = true ∧ endOk es s.1 s.2 y.val z.val = true := by
  simp only [starCheck, Bool.and_eq_true, List.all_eq_true] at h
  rcases (graph_adj.1 hyz).2 with he | he
  · exact ⟨(h.2 _ he).1.1, (h.2 _ he).1.2⟩
  · have hc := (h.2 _ he).1.1
    refine ⟨?_, (h.2 _ he).2⟩
    simpa [bne_comm] using hc

private theorem starCheck_sound {n K : ℕ} {es : List (ℕ × ℕ)} {s : List ℕ × ℕ}
    (h : starCheck (n, es, K) s = true) : IsStarConvex (Graph (n, es, K)) ∧ 0 < K := by
  obtain ⟨xs, c⟩ := s
  have h' := h
  simp only [starCheck, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hK, hc⟩, hcx⟩, -⟩ := h'
  let X : Set (Fin n) := {v | listed xs v.val = true}
  refine ⟨⟨X, fun u v huv => ?_, ⟨⟨c, hc⟩, hcx⟩, fun y hy => ?_⟩, hK⟩
  · have hb := (starCheck_adj h huv).1
    change listed xs u.val = true ↔ ¬listed xs v.val = true
    revert hb
    cases listed xs u.val <;> cases listed xs v.val <;> simp
  · change ¬listed xs y.val = true at hy
    by_cases hyc : (Graph (n, es, K)).Adj y ⟨c, hc⟩
    · -- Every neighbour of `y` is the centre or adjacent to it in the star.
      have hmem : (⟨⟨c, hc⟩, hcx⟩ : X) ∈ {x : X | (Graph (n, es, K)).Adj y x} := hyc
      have toC (a : {x : X | (Graph (n, es, K)).Adj y x}) :
          ((SimpleGraph.starGraph (⟨⟨c, hc⟩, hcx⟩ : X)).induce
            {x : X | (Graph (n, es, K)).Adj y x}).Reachable a ⟨_, hmem⟩ := by
        by_cases ha : a.val = ⟨⟨c, hc⟩, hcx⟩
        · obtain rfl : a = ⟨_, hmem⟩ := Subtype.ext ha
          exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            (by simp [SimpleGraph.starGraph_adj, ha])
      exact fun a b => (toC a).trans (toC b).symm
    · -- Otherwise `y` has at most one neighbour.
      intro a b
      have hab : a = b := by
        have ha := (starCheck_adj (z := a.val.val) h a.property).2
        simp only [endOk, hy, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
          List.all_eq_true] at ha
        rcases ha with ⟨e, he, hj⟩ | hall
        · refine absurd (graph_adj.2 ⟨fun hy' => hy ?_, ?_⟩) hyc
          · rw [hy']
            exact hcx
          · change (y.val, c) ∈ es ∨ (c, y.val) ∈ es
            simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
            rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · left
              rw [show ((y.val, c) : ℕ × ℕ) = e from Prod.ext h₁ h₂]
              exact he
            · right
              rw [show ((c, y.val) : ℕ × ℕ) = e from Prod.ext h₂ h₁]
              exact he
        · have key : a.val.val.val = b.val.val.val := by
            rcases (graph_adj.1 (show (Graph (n, es, K)).Adj y b.val.val from b.property)).2
              with he | he
            · exact eq_of_leadsTo_fst (hall _ he)
            · exact eq_of_leadsTo_snd (hall _ he)
          exact Subtype.ext (Subtype.ext (Fin.ext key))
      obtain rfl := hab
      exact SimpleGraph.Reachable.refl _

/-- A star induced on a set without its centre is preconnected only if the set has at most one
element. -/
private theorem subsingleton_of_preconnected {V : Type*} {r : V} {S : Set V} (hr : r ∉ S)
    (h : ((SimpleGraph.starGraph r).induce S).Preconnected) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨p⟩ := h ⟨a, ha⟩ ⟨b, hb⟩
  have hne : ¬p.Nil := fun hn => hab (congrArg Subtype.val hn.eq)
  have hadj := p.adj_snd hne
  rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj] at hadj
  rcases hadj.2 with h' | h'
  · exact hr (h' ▸ ha)
  · exact hr (h' ▸ (p.getVert 1).property)

private theorem isBipartite_of_isStarConvex {V : Type*} {G : SimpleGraph V}
    (h : IsStarConvex G) : G.IsBipartite := by
  obtain ⟨X, hX, -⟩ := h
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := X) (t := Xᶜ)
    ⟨disjoint_compl_right, fun v w hvw => ?_⟩
  by_cases hv : v ∈ X
  · exact Or.inl ⟨hv, (hX v w hvw).1 hv⟩
  · exact Or.inr ⟨hv, Classical.byContradiction fun hw => hv ((hX v w hvw).2 hw)⟩

private theorem starCheck_complete {x : Bits} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : FeedbackVertexSetInstance))
    (hw : FeedbackVertexSet.WellFormed (n, es, K)) (hs : IsStarConvex (Graph (n, es, K)))
    (hK : 0 < K) :
    ∃ s : List ℕ × ℕ, starCheck (n, es, K) s = true ∧
      (bitEncode s).length ≤ 32 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨X, hX, c, hstar⟩ := hs
  let G := Graph (n, es, K)
  let xs : List ℕ := c.val.val :: (es.map Prod.fst ++ es.map Prod.snd).filter
    fun v => decide (∃ u ∈ X, u.val = v)
  have mem_es {v : Fin n} {w : Fin n} (h : G.Adj v w) :
      v.val ∈ es.map Prod.fst ++ es.map Prod.snd := by
    rcases (graph_adj.1 h).2 with he | he
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, he, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, he, rfl⟩)
  -- On the ends of edges, the list `xs` names exactly the side `X`.
  have side {v w : Fin n} (h : G.Adj v w) : listed xs v.val = true ↔ v ∈ X := by
    rw [listed_iff]
    simp only [xs, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (hv | ⟨-, u, hu, huv⟩)
      · rw [show v = c.val from Fin.ext hv]
        exact c.property
      · rwa [show v = u from Fin.ext huv.symm]
    · exact fun hv => Or.inr ⟨mem_es h, v, hv, rfl⟩
  have hend {v w : Fin n} (h : G.Adj v w) : endOk es xs c.val.val v.val w.val = true := by
    simp only [endOk, Bool.or_eq_true]
    by_cases hv : v ∈ X
    · exact Or.inl (Or.inl ((side h).2 hv))
    by_cases hvc : G.Adj v c.val
    · refine Or.inl (Or.inr (List.any_eq_true.2 ?_))
      rcases (graph_adj.1 hvc).2 with he | he
      · exact ⟨_, he, by simp [joins]⟩
      · exact ⟨_, he, by simp [joins]⟩
    -- The neighbours of `v` lie in `X` and form a subsingleton.
    have hsub := subsingleton_of_preconnected (S := {x : X | G.Adj v x}) hvc (hstar v hv)
    have nbr {u : Fin n} (hu : G.Adj v u) : u = w := by
      have hu' : u ∈ X := Classical.byContradiction fun h' => hv ((hX v u hu).2 h')
      have hw' : w ∈ X := Classical.byContradiction fun h' => hv ((hX v w h).2 h')
      exact congrArg Subtype.val
        (hsub (show (⟨u, hu'⟩ : X) ∈ {x : X | G.Adj v x} from hu)
          (show (⟨w, hw'⟩ : X) ∈ {x : X | G.Adj v x} from h))
    refine Or.inr (List.all_eq_true.2 fun e he => ?_)
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    refine leadsTo_of (fun hve => ?_) (fun hve => ?_)
    · have hadj : G.Adj v ⟨e.2, h₂⟩ :=
        graph_adj.2 ⟨fun h' => hne (hve.symm.trans (congrArg Fin.val h')), Or.inl (by
          rw [hve]
          exact he)⟩
      exact (congrArg Fin.val (nbr hadj)).symm
    · have hadj : G.Adj v ⟨e.1, h₁⟩ :=
        graph_adj.2 ⟨fun h' => hne ((congrArg Fin.val h').symm.trans hve), Or.inr (by
          rw [hve]
          exact he)⟩
      exact (congrArg Fin.val (nbr hadj)).symm
  refine ⟨(xs, c.val.val), ?_, ?_⟩
  · simp only [starCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨hK, c.val.isLt⟩, listed_iff.2 List.mem_cons_self⟩, fun e he => ?_⟩
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    have hadj : G.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
      graph_adj.2 ⟨fun h' => hne (congrArg Fin.val h'), Or.inl he⟩
    refine ⟨⟨?_, hend hadj⟩, hend hadj.symm⟩
    have hx' := hX _ _ hadj
    rw [← side hadj, ← side hadj.symm] at hx'
    dsimp only at hx'
    revert hx'
    cases listed xs e.1 <;> cases listed xs e.2 <;> simp
  · -- Every listed vertex is below `n`, so its binary size is at most that of `n`.
    have hn : decodeNat (firstFrame x) = n := nat_eq (decode_pair_fields hx).1
    have hsize : n.size ≤ x.length + 1 := by
      have h₁ := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
      have h₂ := length_frames x
      rw [hn] at h₁
      omega
    have hes := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hlt : ∀ v ∈ xs, v < n := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact c.val.isLt
      obtain ⟨hv, -⟩ := List.mem_filter.1 hv
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
        exact (hw.2 e he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
        exact (hw.2 e he).2.1
    have hlen : xs.length ≤ 2 * x.length + 1 := by
      have := List.length_filter_le (fun v => decide (∃ u ∈ X, u.val = v))
        (es.map Prod.fst ++ es.map Prod.snd)
      simp only [List.length_append, List.length_map] at this
      simp only [xs, List.length_cons]
      omega
    have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le xs n.size
      fun v hv => Nat.size_le_size (hlt v hv).le
    have hc := Nat.size_le_size c.val.isLt.le
    change (delimit (bitEncode xs) ++ bitEncode c.val.val).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have hm := Nat.mul_le_mul hlen (show 2 * n.size + 1 ≤ 2 * x.length + 3 by omega)
    nlinarith

/-! ## The raw test -/

-- Raw strings: a context lists the side `xs`, then the centre `c`, then the edges; a pair of
-- ends is framed as the first end followed by the second.
private def listedRaw (xs v : Bits) : Bool :=
  anyF (fun v u => decide (decodeNat v = decodeNat u)) v xs

private def joinsRaw (yz e : Bits) : Bool :=
  joins (decodeNat (firstFrame yz)) (decodeNat (afterFrame yz))
    (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def leadsToRaw (yz e : Bits) : Bool :=
  leadsTo (decodeNat (firstFrame yz)) (decodeNat (afterFrame yz))
    (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def endOkRaw (t yz : Bits) : Bool :=
  listedRaw (firstFrame t) (firstFrame yz) ||
    anyF joinsRaw (delimit (firstFrame yz) ++ firstFrame (afterFrame t))
      (afterFrame (afterFrame t)) ||
    allF leadsToRaw yz (afterFrame (afterFrame t))

private def edgeRaw (t e : Bits) : Bool :=
  (listedRaw (firstFrame t) (firstFrame e) != listedRaw (firstFrame t) (afterFrame e)) &&
    endOkRaw t e && endOkRaw t (delimit (afterFrame e) ++ firstFrame e)

private def starRaw (x w : Bits) : Bool :=
  let es := firstFrame (afterFrame x)
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    decide (decodeNat (afterFrame w) < decodeNat (firstFrame x)) &&
    listedRaw (firstFrame w) (afterFrame w) &&
    allF edgeRaw (delimit (firstFrame w) ++ (delimit (afterFrame w) ++ es)) es

/-- The certificate must decode, including the frames the raw test reads only in part. -/
private def checkSide (q : Bits × Bits) : Bool :=
  (bitDecode (α := List ℕ × ℕ) q.2).isSome && starRaw q.1 q.2

private theorem listedRaw_eq {xsR v : Bits} {xs : List ℕ} (h : bitDecode xsR = some xs) :
    listedRaw xsR v = listed xs (decodeNat v) :=
  anyF_decode h fun u a hu => by simp only [nat_eq hu]

private theorem joinsRaw_eq (yz : Bits) {e : Bits} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    joinsRaw yz e = joins (decodeNat (firstFrame yz)) (decodeNat (afterFrame yz)) a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  simp only [joinsRaw, nat_eq h₁, nat_eq h₂]

private theorem leadsToRaw_eq (yz : Bits) {e : Bits} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    leadsToRaw yz e = leadsTo (decodeNat (firstFrame yz)) (decodeNat (afterFrame yz)) a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  simp only [leadsToRaw, nat_eq h₁, nat_eq h₂]

private theorem endOkRaw_eq {xsR cR esR : Bits} {xs : List ℕ} {es : List (ℕ × ℕ)}
    (hxs : bitDecode xsR = some xs) (hes : bitDecode esR = some es) (yz : Bits) :
    endOkRaw (delimit xsR ++ (delimit cR ++ esR)) yz =
      endOk es xs (decodeNat cR) (decodeNat (firstFrame yz)) (decodeNat (afterFrame yz)) := by
  simp only [endOkRaw, endOk, firstFrame_delimit, afterFrame_delimit, listedRaw_eq hxs]
  rw [anyF_decode hes fun e a he => joinsRaw_eq (delimit (firstFrame yz) ++ cR) he,
    allF_decode hes fun e a he => leadsToRaw_eq yz he]
  simp only [firstFrame_delimit, afterFrame_delimit]

private theorem checkSide_eq {x w : Bits} {i : FeedbackVertexSetInstance} {s : List ℕ × ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some s) :
    checkSide (x, w) = starCheck i s := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨xs, c⟩ := s
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hxs, hc⟩ := decode_pair_fields hw
  have h0 : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).2 rfl
  simp only [checkSide, hw, Option.isSome_some, Bool.true_and, starRaw, starCheck, h0, nat_eq hn,
    nat_eq hk, nat_eq hc, listedRaw_eq hxs]
  congr 1
  refine allF_decode he fun e a hea => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hea
  simp only [edgeRaw, firstFrame_delimit, listedRaw_eq hxs, endOkRaw_eq hxs he,
    afterFrame_delimit, nat_eq h₁, nat_eq h₂, nat_eq hc]

/-! ## Polynomial time -/

private theorem polyStarRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => starRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have heq : IsPolyTime fun s => decide (decodeNat (firstFrame s) = decodeNat (afterFrame s)) :=
    polyNatEq F A
  -- Frames of a context `δ(y) z` and of an edge `δ(a) b`, packed as `δ(context) edge`.
  have y := F.comp F
  have z := F.comp A
  have a := A.comp F
  have b := A.comp A
  have hjoins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq y a) (polyNatEq z b))
      (combine Bool.and (polyNatEq y b) (polyNatEq z a))
  have hleads : IsPolyTime fun s => leadsToRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyNotB (polyNatEq y a)) (polyNatEq z b))
      (combine Bool.or (polyNotB (polyNatEq y b)) (polyNatEq z a))
  -- Frames of a context `δ(xs) δ(c) es` packed in front of a second argument.
  have xsT := F.comp F
  have cT := (F.comp A).comp F
  have esT := (F.comp A).comp A
  have hend : IsPolyTime fun s => endOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyAnyF heq (A.comp F) xsT)
      (polyAnyF hjoins (polyPack (A.comp F) cT) esT)) (polyAllF hleads A esT)
  have hend' : IsPolyTime fun s => endOkRaw (firstFrame s)
      (delimit (afterFrame (afterFrame s)) ++ firstFrame (afterFrame s)) := by
    have h := (polyPack F (polyPack b a)).comp hend
    simpa [Function.comp_def] using h
  have hedge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (combine bne (polyAnyF heq a xsT) (polyAnyF heq b xsT)) hend) hend'
  have N := hx.comp F
  have E := (hx.comp A).comp F
  have Kr := (hx.comp A).comp A
  have XS := hw.comp F
  have C := hw.comp A
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) Kr) (polyNatLt C N)) (polyAnyF heq C XS))
    (polyAllF hedge (polyPack XS (polyPack C E)) E)

private theorem polyCheckSide : IsPolyTime checkSide := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs : PolyDecodable (List ℕ × ℕ) := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    polyDecodable_nat
  have h := combine Bool.and (hs _ hw) (polyStarRaw hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, checkSide]

/-! ## Membership -/

-- A language contained in an NP language `L₁` is in NP when a polynomial-time test, sound for
-- every certificate on the yes-instances of `L₁`, has short certificates on its yes-instances.
-- The combined certificate frames a certificate for `L₁` before one for the test; its length is
-- checked, since the verifier of `L₁` need not be sound for long certificates.
private theorem mem_NP_of_verify {L L₁ : DecisionProblem} (h₁ : L₁ ∈ NP)
    (hL : ∀ x, L x = true → L₁ x = true) (q : Polynomial ℕ) {V : Bits × Bits → Bool}
    (hV : IsPolyTime V)
    (complete : ∀ x, L x = true → ∃ w : Bits, w.length ≤ q.eval x.length ∧ V (x, w) = true)
    (sound : ∀ x w, L₁ x = true → V (x, w) = true → L x = true) : L ∈ NP := by
  obtain ⟨p, R, hR, hp⟩ := h₁
  have fst : IsPolyTime fun r : Bits × Bits => (r.1, firstFrame r.2) :=
    (isPolyTime_swap.comp polyFirstFrame.map_fst).comp isPolyTime_swap
  have snd : IsPolyTime fun r : Bits × Bits => (r.1, afterFrame r.2) :=
    (isPolyTime_swap.comp polyAfterFrame.map_fst).comp isPolyTime_swap
  have bound := (fst.comp (polySize p).map_fst).comp polyLengthLe
  refine ⟨Polynomial.C 2 * p + q + 1, fun r =>
    (decide ((firstFrame r.2).length ≤ (List.replicate (p.eval r.1.length) false).length) &&
      R (r.1, firstFrame r.2)) && V (r.1, afterFrame r.2),
    StreamScan.polyCombinePair (StreamScan.polyCombinePair bound (fst.comp hR)) (snd.comp hV),
    fun x => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate]
  constructor
  · intro hx
    obtain ⟨w₁, hw₁, hR₁⟩ := (hp x).1 (hL x hx)
    obtain ⟨w₂, hw₂, hV₂⟩ := complete x hx
    refine ⟨delimit w₁ ++ w₂, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one]
      omega
    · simpa using hw₁
    · simpa using hR₁
    · simpa using hV₂
  · rintro ⟨w, -, ⟨hb, hR₁⟩, hV₂⟩
    exact sound x _ ((hp x).2 ⟨_, hb, hR₁⟩) hV₂

/-- **FEEDBACK VERTEX SET on star convex bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetStarConvex_mem_NP :
    feedbackVertexSetStarConvexDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_verify FeedbackVertexSetBipartite.feedbackVertexSetBipartite_mem_NP
    (fun x hx => ?_) (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) polyCheckSide (fun x hx => ?_)
    (fun x w hx hv => ?_)
  · cases hd : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetStarConvexDec, hd] at hx
    | some i =>
      simp only [feedbackVertexSetStarConvexDec, hd, decide_eq_true_eq] at hx
      simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hd,
        decide_eq_true_eq]
      exact ⟨⟨hx.1.1, isBipartite_of_isStarConvex hx.1.2.1⟩, hx.2⟩
  · cases hd : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetStarConvexDec, hd] at hx
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [feedbackVertexSetStarConvexDec, hd, decide_eq_true_eq] at hx
      obtain ⟨s, hs, hlen⟩ := starCheck_complete hd hx.1.1 hx.1.2.1 hx.1.2.2
      refine ⟨bitEncode s, ?_, (checkSide_eq hd (bitDecode_bitEncode s)).trans hs⟩
      simpa using hlen
  · cases hd : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hd] at hx
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hd,
        decide_eq_true_eq] at hx
      cases hc : bitDecode (α := List ℕ × ℕ) w with
      | none => simp [checkSide, hc] at hv
      | some s =>
        obtain ⟨hsc, hK⟩ := starCheck_sound ((checkSide_eq hd hc).symm.trans hv)
        simp only [feedbackVertexSetStarConvexDec, hd, decide_eq_true_eq]
        exact ⟨⟨hx.1.1, hsc, hK⟩, hx.2⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
