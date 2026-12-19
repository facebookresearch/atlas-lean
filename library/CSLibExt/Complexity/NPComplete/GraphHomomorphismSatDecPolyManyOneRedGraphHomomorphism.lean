/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphHomomorphismDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to graph homomorphism

`satDec_polyManyOneRed_graphHomomorphism` reduces SAT to homomorphism into the triangle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ

/-- Remove loops and keep the last occurrence of each undirected edge. -/
private def clean : List Edge → List Edge
  | [] => []
  | e :: es =>
    if e.1 = e.2 ∨ e ∈ es ∨ e.swap ∈ es then clean es else e :: clean es

private theorem clean_subset (es : List Edge) : clean es ⊆ es := by
  induction es with
  | nil => exact List.Subset.refl _
  | cons e es ih =>
    intro d hd
    rw [clean] at hd
    split at hd
    · exact List.mem_cons_of_mem _ (ih hd)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hd)

private theorem clean_simple (es : List Edge) :
    (clean es).Nodup ∧ ∀ e ∈ clean es, e.1 ≠ e.2 ∧ e.swap ∉ clean es := by
  induction es with
  | nil => simp [clean]
  | cons e es ih =>
    rw [clean]
    split
    · exact ih
    · rename_i h
      push Not at h
      refine ⟨List.nodup_cons.mpr ⟨fun he => h.2.1 (clean_subset es he), ih.1⟩, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨h.1, fun hs => ?_⟩
        rcases List.mem_cons.mp hs with hs | hs
        · exact h.1 (congrArg Prod.snd hs)
        · exact h.2.2 (clean_subset es hs)
      · obtain ⟨hne, hswap⟩ := ih.2 d hd
        refine ⟨hne, fun hs => ?_⟩
        rcases List.mem_cons.mp hs with hs | hs
        · apply h.2.2
          rw [← hs, Prod.swap_swap]
          exact clean_subset es hd
        · exact hswap hs

private theorem clean_mem_iff (es : List Edge) (e : Edge) (hne : e.1 ≠ e.2) :
    (e ∈ clean es ∨ e.swap ∈ clean es) ↔ (e ∈ es ∨ e.swap ∈ es) := by
  induction es with
  | nil => rfl
  | cons d es ih =>
    rw [clean]
    split
    · rename_i hskip
      rw [ih]
      constructor
      · exact fun h => h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · intro h
        rcases h with h | h
        · rcases List.mem_cons.mp h with h | h
          · subst d
            exact hskip.resolve_left hne
          · exact Or.inl h
        · rcases List.mem_cons.mp h with h | h
          · subst d
            rcases e with ⟨a, b⟩
            have hne' : b ≠ a := Ne.symm hne
            simpa [Prod.swap, hne', or_comm] using hskip
          · exact Or.inr h
    · simp only [List.mem_cons]
      tauto

private theorem edgeGraph_clean (n : ℕ) (es : List Edge) :
    edgeGraph n (clean es).reverse = edgeGraph n es := by
  rw [edgeGraph_reverse]
  ext u v
  simp only [edgeGraph, SimpleGraph.fromRel_adj]
  by_cases h : u = v
  · simp [h]
  · exact and_congr_right fun _ => clean_mem_iff es (u.val, v.val)
      (fun hv => h (Fin.ext hv))

private def triangle : List Edge := [(0, 1), (0, 2), (1, 2)]

private def toInstance (n : ℕ) (es : List Edge) : GraphHomomorphismInstance :=
  (n, (clean es).reverse, 3, triangle)

private theorem triangle_adj (u v : Fin 3) : (edgeGraph 3 triangle).Adj u v ↔ u ≠ v := by
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem toInstance_wellFormed {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (toInstance n es) := by
  obtain ⟨hn, hs⟩ := clean_simple es
  refine ⟨List.nodup_reverse.mpr hn, ?_, ?_⟩
  · intro e he
    have hc : e ∈ clean es := List.mem_reverse.mp he
    obtain ⟨h₁, h₂⟩ := hb e (clean_subset es hc)
    exact ⟨h₁, h₂, (hs e hc).1, fun hm => (hs e hc).2 (List.mem_reverse.mp hm)⟩
  · change triangle.Nodup ∧ ∀ e ∈ triangle,
        e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ triangle
    simp [triangle, forall_and]

private theorem toInstance_feasible {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    GraphHomomorphismFeasible (toInstance n es) ↔ (edgeGraph n es).Colorable 3 := by
  have hw : ∀ e ∈ (clean es).reverse, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ (clean es).reverse := (toInstance_wellFormed hb).2.1
  rw [← edgeGraph_clean n es, colorable_iff_exists_colProper
    (fun e he => ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩)]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun k => if h : k < n then f ⟨k, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨h₁, h₂, -⟩ := hw e he
    have key : ∀ (k : ℕ) (hk : k < n),
        (if h : k < n then f ⟨k, h⟩ else (0 : Fin 3)) = f ⟨k, hk⟩ := fun k hk => by
      simp only [hk, ↓reduceDIte]
    change (if h : e.1 < n then f ⟨e.1, h⟩ else (0 : Fin 3)) ≠
      (if h : e.2 < n then f ⟨e.2, h⟩ else (0 : Fin 3))
    rw [key _ h₁, key _ h₂]
    exact (triangle_adj _ _).mp (hf e he h₁ h₂)
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i.val, fun e he _ _ => (triangle_adj _ _).mpr (hc e he)⟩

/-- The emitter for binary CSP already converts both unary endpoints to binary. -/
private def constraints (es : List Edge) : List (ℕ × ℕ × List Edge) :=
  es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)

private def endpoint₁ := firstFrame
private def endpoint₂ (x : Bits) := firstFrame (afterFrame x)

/-- Compare constraint endpoints, ignoring the relation payload and the order of the endpoints. -/
private def sameEdge (x y : Bits) : Bool :=
  let a := decodeNat (endpoint₁ x)
  let b := decodeNat (endpoint₂ x)
  let c := decodeNat (endpoint₁ y)
  let d := decodeNat (endpoint₂ y)
  (decide (a = c) && decide (b = d)) || (decide (a = d) && decide (b = c))

private theorem polySameEdge :
    IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) := by
  have h₁ := polyFirstFrame.comp polyFirstFrame
  have h₂ := polyFirstFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have h₃ := polyAfterFrame.comp polyFirstFrame
  have h₄ := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  exact IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.and (polyNatEq h₁ h₃) (polyNatEq h₂ h₄))
    (IsPolyTime.combine Bool.and (polyNatEq h₁ h₄) (polyNatEq h₂ h₃))

private def skipEdge (p r : Bits) : Bool :=
  decide (decodeNat (endpoint₁ p) = decodeNat (endpoint₂ p)) || anyF sameEdge p r

/-- The first frame holds unprocessed constraints. The suffix holds emitted edges. -/
private def edgeStep (s : Bits) : Bits :=
  let pending := firstFrame s
  let p := firstFrame pending
  let r := afterFrame pending
  delimit r ++ ((if skipEdge p r then [] else
    delimit (delimit (endpoint₁ p) ++ endpoint₂ p)) ++ afterFrame s)

private theorem polyEdgeStep : IsPolyTime edgeStep := by
  have hp := polyFirstFrame.comp polyFirstFrame
  have hr := polyFirstFrame.comp polyAfterFrame
  have h₁ := hp.comp polyFirstFrame
  have h₂ := hp.comp (polyAfterFrame.comp polyFirstFrame)
  have hs := IsPolyTime.combine Bool.or (polyNatEq h₁ h₂) (polyAnyF polySameEdge hp hr)
  exact polyPack hr (polyAppend
    (polyIte hs (polyConst []) ((polyPack h₁ h₂).comp polyDelimit)) polyAfterFrame)

private theorem edgeStep_length (s : Bits) : (edgeStep s).length ≤ s.length + 1 := by
  have hs := length_frames s
  have hp := length_frames (firstFrame s)
  have h := length_frames (firstFrame (firstFrame s))
  have h' := length_frames (afterFrame (firstFrame (firstFrame s)))
  unfold edgeStep endpoint₁ endpoint₂
  dsimp only
  split
  · simp only [List.length_append, List.length_nil, length_delimit]
    omega
  · rename_i hskip
    have hne : firstFrame (firstFrame s) ≠ [] := by
      intro he
      exact hskip (by simp [he, skipEdge, endpoint₁, endpoint₂])
    have hpos := List.length_pos_of_ne_nil hne
    simp only [List.length_append, length_delimit]
    omega

private theorem polyEdgeLoop :
    IsPolyTime (fun s : Bits => edgeStep^[(bitEncode s).length + 1] s) :=
  polyEdgeStep.iterate 3 (fun s => by
    simp only [length_bitEncode_bits]
    have := edgeStep_length s
    omega)

private theorem skipEdge_encode (e : Edge) (es : List Edge) :
    skipEdge (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) (bitEncode (constraints es)) = true ↔
      e.1 = e.2 ∨ e ∈ es ∨ e.swap ∈ es := by
  change (decide _ || anyF sameEdge _ ((((constraints es).map bitEncode).map
    delimit).flatten)) = true ↔ _
  rw [anyF, undelimitBlocks_flatten_delimit]
  simp only [Bool.or_eq_true, decide_eq_true_eq, constraints, List.any_map,
    Function.comp_apply, List.any_eq_true, sameEdge, endpoint₁, endpoint₂, EmitCsp.bitEncode_edge,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, Bool.and_eq_true]
  constructor
  · rintro (h | ⟨d, hd, h | h⟩)
    · exact Or.inl h
    · have he : e = d := Prod.ext h.1 h.2
      exact Or.inr (Or.inl (he.symm ▸ hd))
    · have he : e.swap = d := Prod.ext h.2 h.1
      exact Or.inr (Or.inr (he.symm ▸ hd))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨e.swap, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem encodeList_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change ((((xs ++ ys).map bitEncode).map delimit).flatten) =
    (((xs.map bitEncode).map delimit).flatten) ++ (((ys.map bitEncode).map delimit).flatten)
  simp only [List.map_append, List.flatten_append]

private theorem edgeStep_encode (e : Edge) (es : List Edge) (out : Bits) :
    edgeStep (delimit (bitEncode (constraints (e :: es))) ++ out) =
      delimit (bitEncode (constraints es)) ++
        ((if e.1 = e.2 ∨ e ∈ es ∨ e.swap ∈ es then [] else delimit (bitEncode e)) ++ out) := by
  change edgeStep (delimit (delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) ++
    bitEncode (constraints es)) ++ out) = _
  unfold edgeStep
  dsimp only
  simp only [firstFrame_delimit, afterFrame_delimit]
  have hbits : delimit (endpoint₁ (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))) ++
      endpoint₂ (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) = bitEncode e := by
    simp only [endpoint₁, endpoint₂, EmitCsp.bitEncode_edge, firstFrame_delimit, afterFrame_delimit]
    rfl
  rw [hbits, if_congr (skipEdge_encode e es) rfl rfl]

private theorem edgeLoop_encode (es : List Edge) (out : Bits) {fuel : ℕ}
    (hf : es.length ≤ fuel) :
    edgeStep^[fuel] (delimit (bitEncode (constraints es)) ++ out) =
      delimit [] ++ (bitEncode (clean es).reverse ++ out) := by
  induction fuel generalizing es out with
  | zero =>
    cases es with
    | nil => rfl
    | cons e es => simp at hf
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases es with
    | nil =>
      have h : edgeStep (delimit [] ++ out) = delimit [] ++ out := by
        simp [edgeStep, skipEdge, endpoint₁, endpoint₂]
      change edgeStep^[fuel] (edgeStep (delimit [] ++ out)) = delimit [] ++ ([] ++ out)
      rw [h]
      exact ih [] out (Nat.zero_le _)
    | cons e es =>
      rw [edgeStep_encode, ih es _ (by simpa using hf), clean]
      split
      · simp
      · have he : bitEncode [e] = delimit (bitEncode e) := by
          change delimit (bitEncode e) ++ [] = _
          exact List.append_nil _
        simp [List.reverse_cons, encodeList_append, List.append_assoc, he]

private theorem constraint_count_le (es : List Edge) :
    es.length ≤ (bitEncode (constraints es)).length := by
  change es.length ≤ (((constraints es).map bitEncode).map delimit).flatten.length
  simpa only [List.length_map, constraints] using
    length_le_length_flatten_delimit ((constraints es).map bitEncode)

private def cleanBits (s : Bits) : Bits :=
  let start := delimit s
  afterFrame (edgeStep^[(bitEncode start).length + 1] start)

private theorem polyCleanBits : IsPolyTime cleanBits :=
  (polyDelimit.comp polyEdgeLoop).comp polyAfterFrame

private theorem cleanBits_encode (es : List Edge) :
    cleanBits (bitEncode (constraints es)) = bitEncode (clean es).reverse := by
  unfold cleanBits
  dsimp only
  have h := constraint_count_le es
  have hf : es.length ≤ (bitEncode (delimit (bitEncode (constraints es)))).length + 1 := by
    rw [length_bitEncode_bits, length_delimit]
    omega
  have he := edgeLoop_encode es [] hf
  simp only [List.append_nil] at he
  rw [he, afterFrame_delimit]

/-- Convert the length of a bit list to a framed binary natural. -/
private theorem polyFramedLength : IsPolyTime (fun x : Bits => delimit (encodeNat x.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-- Count the domains for the vertex count and turn the constraint list into a simple edge list. -/
private def fromCsp (x : Bits) : Bits :=
  delimit (encodeNat ((marks [true] (firstFrame x)).length)) ++
    (delimit (cleanBits (afterFrame x)) ++ bitEncode (3, triangle))

private theorem polyFromCsp : IsPolyTime fromCsp :=
  polyAppend ((polyFirstFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))).comp
    polyFramedLength) (polyPack (polyAfterFrame.comp polyCleanBits) (polyConst _))

private theorem fromCsp_encode (n : ℕ) (es : List Edge) :
    fromCsp (bitEncode (cspOfGraph n es)) = bitEncode (toInstance n es) := by
  change fromCsp (delimit (bitEncode (List.replicate n cspColors)) ++
    bitEncode (constraints es)) = _
  unfold fromCsp
  simp only [firstFrame_delimit, afterFrame_delimit, cleanBits_encode]
  change delimit (encodeNat ((marks [true] ((((List.replicate n cspColors).map
    bitEncode).map delimit).flatten)).length)) ++ _ = _
  rw [marks_frames]
  have h : ((List.replicate n [true]).flatten).length = n := by simp
  rw [List.length_map, List.length_replicate, h]
  rfl

private theorem col3Dec_eq_fromCsp {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    col3Dec (encodeE n es) = graphHomomorphismDec (fromCsp (reduceCsp (encodeE n es))) := by
  rw [show reduceCsp (encodeE n es) = bitEncode (cspOfGraph n es) by
    simp [reduceCsp, decodeE_encodeE], fromCsp_encode, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true]
  simp only [graphHomomorphismDec, bitDecode_bitEncode, decide_eq_true_eq,
    toInstance_wellFormed hb, toInstance_feasible hb, true_and]
  exact ⟨And.right, fun h => ⟨hb, h⟩⟩

private theorem reduceCol_bounded (x : Bits) :
    ∃ n es, reduceCol x = encodeE n es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceCol
  split
  · rename_i φ _
    exact ⟨_, _, rfl, fun e he => colSt_em_lt φ e (List.mem_reverse.mp he)⟩
  · refine ⟨_, _, rfl, ?_⟩
    simp [forall_and]

end Helpers

/-- **SAT reduces to GRAPH HOMOMORPHISM.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), GRAPH HOMOMORPHISM; P. Hell and J. Nesetril, "On the complexity of
H-coloring" (1990). -/
public theorem satDec_polyManyOneRed_graphHomomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphHomomorphismDec := by
  refine ⟨fun x => fromCsp (Cslib.Complexity.Karp.reduceCsp (Cslib.Complexity.Karp.reduceCol x)),
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
      Cslib.Complexity.Karp.isPolyTime_reduceCsp).comp polyFromCsp, fun x => ?_⟩
  change _ = graphHomomorphismDec (fromCsp (Cslib.Complexity.Karp.reduceCsp
    (Cslib.Complexity.Karp.reduceCol x)))
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x]
  obtain ⟨n, es, he, hb⟩ := reduceCol_bounded x
  rw [he]
  exact col3Dec_eq_fromCsp hb

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism
