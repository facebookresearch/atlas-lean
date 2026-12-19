/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 4-COLORABILITY OF P7-FREE GRAPHS belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FourColorabilityP7FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# 4-COLORABILITY OF P7-FREE GRAPHS belongs to NP

This module proves `fourColorabilityP7Free_mem_NP`.

The certificate is the one of GRAPH COLORING: the colors of the endpoints of each listed edge,
checked by `GraphColoring.Verification.gcCheck`. Before running that check, the verifier tests
the extra conditions of the restricted problem on the raw input: `K = 4`, and that the graph has
no induced path `P_7`. Every vertex of an induced `P_7` has a neighbor in the path, so on the
graph of a well-formed instance such a path is a list of seven pairwise distinct endpoints of
listed edges whose adjacencies are exactly those of the path. The test runs seven nested loops
over the endpoints of the edge list and compares binary payloads, with the polynomial-time loops
over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. If the test fails, the instance
is replaced by the empty bit string, which the GRAPH COLORING check rejects.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The raw test -/

-- Equality of the binary naturals two payloads decode to.
private def natEqR (p q : List Bool) : Bool := decide (decodeNat p = decodeNat q)

-- The raw edge `e` joins the two vertices of the raw pair `c`, in some order.
private def hitR (c e : List Bool) : Bool :=
  (natEqR (firstFrame c) (firstFrame e) && natEqR (afterFrame c) (afterFrame e)) ||
    (natEqR (firstFrame c) (afterFrame e) && natEqR (afterFrame c) (firstFrame e))

-- Adjacency of two raw vertices in a raw edge list.
private def adjR (E u v : List Bool) : Bool := anyF hitR (delimit u ++ v) E

-- The `i`-th frame of a raw context `delimit E ++ delimit v₁ ++ ⋯`.
private def fr (i : ℕ) (ctx : List Bool) : List Bool := firstFrame (afterFrame^[i] ctx)

private def pairsK (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i => (List.range k).map fun j => (i, j)

-- Adjacency in the path `0 - 1 - 2 - ⋯`.
private def pth (i j : ℕ) : Bool := decide (i + 1 = j ∨ j + 1 = i)

private def pairR (p : ℕ × ℕ) (ctx : List Bool) : Bool :=
  decide (p.1 = p.2) || (!natEqR (fr (p.1 + 1) ctx) (fr (p.2 + 1) ctx) &&
    (adjR (fr 0 ctx) (fr (p.1 + 1) ctx) (fr (p.2 + 1) ctx) == pth p.1 p.2))

-- The vertices of the context are distinct and span an induced `P_k`.
private def checkR (k : ℕ) (ctx : List Bool) : Bool := (pairsK k).all fun p => pairR p ctx

-- Extend the context by an endpoint of some edge.
private def extR (Q : List Bool → Bool) (ctx : List Bool) : Bool :=
  anyF (fun c e => Q (c ++ delimit (firstFrame e)) || Q (c ++ delimit (afterFrame e))) ctx
    (firstFrame ctx)

-- The raw instance has an induced `P_7`.
private def pathR (x : List Bool) : Bool :=
  extR^[7] (checkR 7) (delimit (firstFrame (afterFrame x)))

private def extra (x : List Bool) : Bool :=
  natEqR (afterFrame (afterFrame x)) (bitEncode (4 : ℕ)) && !pathR x

private def filt (x : List Bool) : List Bool := if extra x then x else []

/-! ### The raw test is polynomial-time -/

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyBool (b : Bool) : IsPolyTime (fun _ : List Bool => b) := by
  simpa using polyHead (polyConst [b])

private theorem polyHit : IsPolyTime fun s => hitR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h := combine Bool.or
    (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA)))
    (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA))
      (polyNatEq (hF.comp hA) (hA.comp hF)))
  exact h

private theorem polyAdj {E u v : List Bool → List Bool} (hE : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => adjR (E s) (u s) (v s) :=
  polyAnyF polyHit (polyPack hu hv) hE

private theorem polyIterAfter (i : ℕ) : IsPolyTime (afterFrame^[i]) := by
  induction i with
  | zero => exact polyId
  | succ i ih =>
    rw [Function.iterate_succ]
    exact polyAfterFrame.comp ih

private theorem polyFr (i : ℕ) : IsPolyTime (fr i) := (polyIterAfter i).comp polyFirstFrame

private theorem polyPairR (p : ℕ × ℕ) : IsPolyTime (pairR p) := by
  have hAdj := polyAdj (polyFr 0) (polyFr (p.1 + 1)) (polyFr (p.2 + 1))
  have h := combine Bool.or (polyBool (decide (p.1 = p.2)))
    (combine Bool.and (polyNotB (polyNatEq (polyFr (p.1 + 1)) (polyFr (p.2 + 1))))
      (combine (fun a _ => a == pth p.1 p.2) hAdj hAdj))
  exact h

private theorem polyAllList {α : Type} (L : List α) (g : α → List Bool → Bool)
    (hg : ∀ a, IsPolyTime (g a)) : IsPolyTime fun s => L.all fun a => g a s := by
  induction L with
  | nil => exact polyBool true
  | cons a L ih =>
    have h := combine Bool.and (hg a) ih
    exact h

private theorem polyCheckR (k : ℕ) : IsPolyTime (checkR k) :=
  polyAllList (pairsK k) pairR polyPairR

private theorem polyExtR {Q : List Bool → Bool} (hQ : IsPolyTime Q) : IsPolyTime (extR Q) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := (polyAppend hF ((hA.comp hF).comp polyDelimit)).comp hQ
  have h2 := (polyAppend hF ((hA.comp hA).comp polyDelimit)).comp hQ
  have h := polyAnyF
    (P := fun c e => Q (c ++ delimit (firstFrame e)) || Q (c ++ delimit (afterFrame e)))
    (combine Bool.or h1 h2) polyId hF
  exact h

private theorem polyIterExtR {Q : List Bool → Bool} (hQ : IsPolyTime Q) (m : ℕ) :
    IsPolyTime (extR^[m] Q) := by
  induction m with
  | zero => exact hQ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact polyExtR ih

private theorem polyPathR : IsPolyTime pathR :=
  ((polyAfterFrame.comp polyFirstFrame).comp polyDelimit).comp
    (polyIterExtR (polyCheckR 7) 7)

private theorem polyExtra : IsPolyTime extra := by
  have hA := polyAfterFrame
  have h := combine Bool.and (polyNatEq (hA.comp hA) (polyConst (bitEncode (4 : ℕ))))
    (polyNotB polyPathR)
  exact h

private theorem polyFilt : IsPolyTime filt := polyIte polyExtra polyId (polyConst [])

/-! ### What the raw test computes -/

-- The endpoints of the listed edges.
private def verts (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private def adjN (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e => (decide (u = e.1) && decide (v = e.2)) || (decide (u = e.2) && decide (v = e.1))

private def checkS (k : ℕ) (es : List (ℕ × ℕ)) (vs : List ℕ) : Bool :=
  (pairsK k).all fun p => decide (p.1 = p.2) || (!decide (vs.getD p.1 0 = vs.getD p.2 0) &&
    (adjN es (vs.getD p.1 0) (vs.getD p.2 0) == pth p.1 p.2))

-- Some `m` endpoints, appended to `vs`, pass `q`.
private def anyT (V : List ℕ) : ℕ → (List ℕ → Bool) → List ℕ → Bool
  | 0, q, vs => q vs
  | m + 1, q, vs => V.any fun w => anyT V m q (vs ++ [w])

private theorem decodeNat_of {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n := by
  have h' : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
  rw [h'] at h
  exact Option.some.inj h

private theorem decodeNat_nil : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).2 rfl

private theorem adjR_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) (u v : List Bool) :
    adjR E u v = adjN es (decodeNat u) (decodeNat v) := by
  unfold adjR adjN
  apply anyF_decode hE
  intro b a hb
  obtain ⟨h1, h2⟩ := decode_pair_fields hb
  simp [hitR, natEqR, decodeNat_of h1, decodeNat_of h2]

private theorem iterate_after_nil (i : ℕ) : afterFrame^[i] [] = [] :=
  Function.iterate_fixed afterFrame_nil i

private theorem first_after_frames (i : ℕ) (ps : List (List Bool)) :
    firstFrame (afterFrame^[i] (ps.map delimit).flatten) = ps.getD i [] := by
  induction i generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons p ps => simp
  | succ i ih =>
    cases ps with
    | nil => simp [iterate_after_nil]
    | cons p ps =>
      rw [Function.iterate_succ_apply]
      simpa using ih ps

private theorem fr_zero (E : List Bool) (ps : List (List Bool)) :
    fr 0 (delimit E ++ (ps.map delimit).flatten) = E := by
  simp [fr]

private theorem fr_succ (E : List Bool) (ps : List (List Bool)) (i : ℕ) :
    fr (i + 1) (delimit E ++ (ps.map delimit).flatten) = ps.getD i [] := by
  simp only [fr, Function.iterate_succ_apply, afterFrame_delimit]
  exact first_after_frames i ps

private theorem getD_decode (ps : List (List Bool)) (i : ℕ) :
    decodeNat (ps.getD i []) = (ps.map decodeNat).getD i 0 := by
  rw [← decodeNat_nil, List.getD_map]

private theorem checkR_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) (k : ℕ) (ps : List (List Bool)) :
    checkR k (delimit E ++ (ps.map delimit).flatten) = checkS k es (ps.map decodeNat) := by
  unfold checkR checkS
  congr 1
  funext p
  simp only [pairR, fr_zero, fr_succ, adjR_eq hE, natEqR, getD_decode]

private theorem extR_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) {Q : List Bool → Bool}
    {q : List ℕ → Bool}
    (hQ : ∀ ps : List (List Bool), Q (delimit E ++ (ps.map delimit).flatten) =
      q (ps.map decodeNat))
    (ps : List (List Bool)) :
    extR Q (delimit E ++ (ps.map delimit).flatten) =
      (verts es).any fun w => q (ps.map decodeNat ++ [w]) := by
  unfold extR
  rw [firstFrame_delimit]
  rw [anyF_decode hE (Q := fun a => q (ps.map decodeNat ++ [a.1]) ||
    q (ps.map decodeNat ++ [a.2]))]
  · simp [verts, List.any_flatMap]
  · intro b a hb
    obtain ⟨h1, h2⟩ := decode_pair_fields hb
    have e1 : delimit E ++ (ps.map delimit).flatten ++ delimit (firstFrame b) =
        delimit E ++ ((ps ++ [firstFrame b]).map delimit).flatten := by simp
    have e2 : delimit E ++ (ps.map delimit).flatten ++ delimit (afterFrame b) =
        delimit E ++ ((ps ++ [afterFrame b]).map delimit).flatten := by simp
    rw [e1, e2, hQ, hQ]
    simp [decodeNat_of h1, decodeNat_of h2]

private theorem iterExtR_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) {Q : List Bool → Bool}
    {q : List ℕ → Bool}
    (hQ : ∀ ps : List (List Bool), Q (delimit E ++ (ps.map delimit).flatten) =
      q (ps.map decodeNat))
    (m : ℕ) (ps : List (List Bool)) :
    extR^[m] Q (delimit E ++ (ps.map delimit).flatten) =
      anyT (verts es) m q (ps.map decodeNat) := by
  induction m generalizing ps with
  | zero => exact hQ ps
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rw [extR_eq hE (q := anyT (verts es) m q) ih]
    rfl

private theorem anyT_iff (V : List ℕ) (m : ℕ) (q : List ℕ → Bool) (vs : List ℕ) :
    anyT V m q vs = true ↔
      ∃ ws : List ℕ, ws.length = m ∧ (∀ w ∈ ws, w ∈ V) ∧ q (vs ++ ws) = true := by
  induction m generalizing vs with
  | zero =>
    constructor
    · intro h
      exact ⟨[], rfl, by simp, by simpa [anyT] using h⟩
    · rintro ⟨ws, hl, -, hq⟩
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simpa [anyT] using hq
  | succ m ih =>
    simp only [anyT, List.any_eq_true, ih]
    constructor
    · rintro ⟨w, hw, ws, hl, hall, hq⟩
      refine ⟨w :: ws, by simp [hl], ?_, by simpa using hq⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hw
      · exact hall u hu
    · rintro ⟨ws, hl, hall, hq⟩
      cases ws with
      | nil => simp at hl
      | cons w ws =>
        refine ⟨w, hall w (by simp), ws, by simpa using hl, fun u hu => hall u (by simp [hu]),
          by simpa using hq⟩

/-! ### Induced paths in the graph of an instance -/

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem adjN_iff (es : List (ℕ × ℕ)) (u v : ℕ) :
    adjN es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [adjN, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem mem_verts (es : List (ℕ × ℕ)) (w : ℕ) :
    w ∈ verts es ↔ ∃ e ∈ es, w = e.1 ∨ w = e.2 := by
  simp [verts]

private theorem checkS_iff (k : ℕ) (es : List (ℕ × ℕ)) (vs : List ℕ) :
    checkS k es vs = true ↔ ∀ i < k, ∀ j < k, i ≠ j →
      vs.getD i 0 ≠ vs.getD j 0 ∧ adjN es (vs.getD i 0) (vs.getD j 0) = pth i j := by
  simp only [checkS, pairsK, List.all_eq_true, List.mem_flatMap, List.mem_range, List.mem_map,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · intro h i hi j hj hij
    rcases h (i, j) ⟨i, hi, j, hj, rfl⟩ with h' | h'
    · exact absurd h' hij
    · exact h'
  · rintro h ⟨i, j⟩ ⟨i', hi, j', hj, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    by_cases hij : i' = j'
    · exact Or.inl hij
    · exact Or.inr (h i' hi j' hj hij)

private theorem path_adj {k : ℕ} (i j : Fin k) :
    (SimpleGraph.pathGraph k).Adj i j ↔ pth i j = true := by
  simp [SimpleGraph.pathGraph_adj, pth]

private theorem deg_seven : ∀ i : Fin 7, ∃ j, (SimpleGraph.pathGraph 7).Adj i j := by
  simp only [SimpleGraph.pathGraph_adj]
  decide

private theorem path_iff {n K k : ℕ} {es : List (ℕ × ℕ)}
    (hdeg : ∀ i : Fin k, ∃ j, (SimpleGraph.pathGraph k).Adj i j)
    (hw : GraphColoring.WellFormed (n, es, K)) :
    (SimpleGraph.pathGraph k).IsIndContained (Graph (n, es, K)) ↔
      ∃ ws : List ℕ, ws.length = k ∧ (∀ w ∈ ws, w ∈ verts es) ∧
        checkS k es ([] ++ ws) = true := by
  constructor
  · rintro ⟨f⟩
    refine ⟨List.ofFn fun i => (f i : ℕ), by simp, ?_, ?_⟩
    · intro w hw'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw'
      obtain ⟨j, hij⟩ := hdeg i
      have hG := (graph_adj _ _).1 (f.map_adj_iff.2 hij)
      rw [mem_verts]
      rcases hG.2 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · rw [List.nil_append, checkS_iff]
      intro i hi j hj hij
      have gi : (List.ofFn fun i => (f i : ℕ)).getD i 0 = f ⟨i, hi⟩ := by
        simp [List.getD_eq_getElem?_getD, hi]
      have gj : (List.ofFn fun i => (f i : ℕ)).getD j 0 = f ⟨j, hj⟩ := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [gi, gj]
      have hne : f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ := fun h => hij (by simpa using f.injective h)
      have hne' : (f ⟨i, hi⟩ : ℕ) ≠ f ⟨j, hj⟩ := fun h => hne (Fin.ext h)
      refine ⟨hne', ?_⟩
      rw [Bool.eq_iff_iff, adjN_iff, ← path_adj ⟨i, hi⟩ ⟨j, hj⟩, ← f.map_adj_iff, graph_adj]
      exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩
  · rintro ⟨ws, hl, hall, hc⟩
    rw [List.nil_append, checkS_iff] at hc
    have hlt : ∀ i : Fin k, ws.getD i 0 < n := by
      intro i
      have hmem : ws.getD i 0 ∈ ws := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      obtain ⟨e, he, hwe⟩ := (mem_verts _ _).1 (hall _ hmem)
      have := hw.2 e he
      rcases hwe with h | h <;> omega
    let f : Fin k → Fin n := fun i => ⟨ws.getD i 0, hlt i⟩
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro a b hab
      by_contra hne
      have hv : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
      exact (hc a a.2 b b.2 hv).1 (congrArg Fin.val hab)
    · intro a b
      change (Graph (n, es, K)).Adj (f a) (f b) ↔ (SimpleGraph.pathGraph k).Adj a b
      by_cases hab : a = b
      · subst hab
        simp
      · have hv : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
        obtain ⟨hne, hadj⟩ := hc a a.2 b b.2 hv
        rw [graph_adj, path_adj, ← hadj, adjN_iff]
        have hfne : f a ≠ f b := fun h => hne (congrArg Fin.val h)
        exact ⟨fun h => h.2, fun h => ⟨hfne, h⟩⟩

private theorem pathR_iff {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (h : bitDecode (α := GraphColoringInstance) x = some (n, es, K))
    (hw : GraphColoring.WellFormed (n, es, K)) :
    pathR x = true ↔ (SimpleGraph.pathGraph 7).IsIndContained (Graph (n, es, K)) := by
  obtain ⟨-, h2⟩ := decode_pair_fields h
  obtain ⟨hE, -⟩ := decode_pair_fields h2
  have e := iterExtR_eq hE (q := checkS 7 es) (checkR_eq hE 7) 7 []
  simp only [List.map_nil, List.flatten_nil, List.append_nil] at e
  rw [path_iff deg_seven hw, pathR, e, anyT_iff]

private theorem extra_iff {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (h : bitDecode (α := GraphColoringInstance) x = some (n, es, K))
    (hw : GraphColoring.WellFormed (n, es, K)) :
    extra x = true ↔ K = 4 ∧
      ¬ (SimpleGraph.pathGraph 7).IsIndContained (Graph (n, es, K)) := by
  obtain ⟨-, h2⟩ := decode_pair_fields h
  obtain ⟨-, h4⟩ := decode_pair_fields h2
  have hp := pathR_iff h hw
  have hK : natEqR (afterFrame (afterFrame x)) (bitEncode (4 : ℕ)) = decide (K = 4) := by
    simp only [natEqR, decodeNat_of h4, decodeNat_of (bitDecode_bitEncode (4 : ℕ))]
  unfold extra
  rw [hK, ← hp]
  cases pathR x <;> simp

private theorem dec_iff (x : List Bool) : fourColorabilityP7FreeDec x = true ↔
    GraphColoring.graphColoringDec x = true ∧ extra x = true := by
  unfold fourColorabilityP7FreeDec GraphColoring.graphColoringDec
  rcases h : bitDecode (α := GraphColoringInstance) x with _ | ⟨n, es, K⟩
  · simp
  · simp only [decide_eq_true_eq]
    unfold WellFormed
    constructor
    · rintro ⟨⟨hw, hK, hp⟩, hf⟩
      exact ⟨⟨hw, hf⟩, (extra_iff h hw).2 ⟨hK, hp⟩⟩
    · rintro ⟨⟨hw, hf⟩, he⟩
      obtain ⟨hK, hp⟩ := (extra_iff h hw).1 he
      exact ⟨⟨hw, hK, hp⟩, hf⟩

private theorem gcCheck_nil (w : List Bool) : GraphColoring.Verification.gcCheck [] w = false := by
  have h : bitDecode (α := GraphColoringInstance) [] = none := rfl
  simp [GraphColoring.Verification.gcCheck, h]

end Helpers

/-- **4-COLORABILITY OF P7-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem fourColorabilityP7Free_mem_NP :
    fourColorabilityP7FreeDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨GraphColoring.Verification.witnessBound,
    fun q => GraphColoring.Verification.gcCheck (filt q.1) q.2, ?_, fun x => ?_⟩
  · exact polyFilt.map_fst.comp GraphColoring.Verification.isPolyTime_gcCheck
  · rw [dec_iff]
    by_cases he : extra x = true
    · have hf : filt x = x := by simp [filt, he]
      simp only [hf, he, and_true]
      exact GraphColoring.Verification.graphColoringDec_iff x
    · have hf : filt x = [] := by simp [filt, he]
      simp [hf, he, gcCheck_nil]

end MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free
