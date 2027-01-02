/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import Mathlib.Data.List.Sort
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Shared frame-based graph adjacency, vertex enumeration, and connected vertex bound

Internal helpers shared by NP membership verifiers that enumerate the vertices `0, ..., n - 1` of a
connected graph `Cslib.Complexity.Karp.edgeGraph n es` as frames and test adjacency directly on raw
bit strings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Internal.GraphFrames

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/- A connected `edgeGraph` on `Fin n` has at most `es.length + 1` vertices. -/
theorem vertices_le_of_connected {n : ℕ} {es : List (ℕ × ℕ)}
    (hconn : (edgeGraph n es).Connected) : n ≤ es.length + 1 := by
  classical
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hcard
  let f : ℕ × ℕ → Option (Sym2 (Fin n)) := fun e =>
    if h : e.1 < n ∧ e.2 < n then some s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
  have hsub : (edgeGraph n es).edgeFinset ⊆ (es.filterMap f).toFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (edgeGraph n es).Adj u v := SimpleGraph.mem_edgeFinset.mp he
      change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at hadj
      rw [List.mem_toFinset, List.mem_filterMap]
      rcases hadj.2 with h | h
      · exact ⟨(u.val, v.val), h, by simp [f, u.isLt, v.isLt]⟩
      · exact ⟨(v.val, u.val), h, by simp [f, u.isLt, v.isLt, Sym2.eq_swap]⟩
  have hle : (edgeGraph n es).edgeFinset.card ≤ es.length :=
    (Finset.card_le_card hsub).trans
      ((List.toFinset_card_le _).trans (List.length_filterMap_le f es))
  omega

/- The two fields of `p` are distinct and match the edge `e` in either orientation. -/
def matchesEdge (p e : List Bool) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  !decide (a = b) && ((decide (a = u) && decide (b = v)) || (decide (b = u) && decide (a = v)))

/- Test whether the encoded edge list `E` joins vertices decoded from `x` and `y`. -/
def hasAdj (E x y : List Bool) : Bool :=
  anyF matchesEdge (delimit x ++ y) E

theorem hasAdj_iff {E x y : List Bool} {es : List (ℕ × ℕ)} {n : ℕ} {u v : Fin n}
    (hE : bitDecode E = some es) (hx : decodeNat x = u.val) (hy : decodeNat y = v.val) :
    hasAdj E x y = true ↔ (edgeGraph n es).Adj u v := by
  let P : ℕ × ℕ → Bool := fun e => !decide (u.val = v.val) &&
    (decide ((u.val, v.val) = e) || decide ((v.val, u.val) = e))
  have heq : hasAdj E x y = es.any P := by
    refine anyF_decode hE fun e ⟨a, b⟩ he => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, hx, hy, Option.some.inj ha,
      Option.some.inj hb, P, Prod.mk.injEq, Bool.decide_and]
  change _ ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)
  rw [heq, List.any_eq_true, Ne, Fin.ext_iff]
  simp only [P, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, hne, rfl | rfl⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨_, h, hne, Or.inl rfl⟩
    · exact ⟨_, h, hne, Or.inr rfl⟩

theorem polyMatchesEdge : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.and (polyNotB (polyNatEq (f.comp f) (f.comp a)))
    (combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a)))
      (combine Bool.and (polyNatEq (f.comp a) (a.comp f)) (polyNatEq (f.comp f) (a.comp a))))

theorem polyHasAdj {E x y : List Bool → List Bool} (hE : IsPolyTime E) (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => hasAdj (E s) (x s) (y s) :=
  polyAnyF polyMatchesEdge (polyPack hx hy) hE

/- Check that prepending `0` to `Vpos` gives `decodeNat N` strictly increasing naturals below
`decodeNat N`. -/
def enumTest (N Vpos : List Bool) : Bool :=
  let V := delimit [] ++ Vpos
  frameCountEq N V &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] V (Vpos ++ delimit N)

theorem enumTest_iff {N Vpos : List Bool} {vs : List (List Bool)}
    (hV : undelimitBlocks Vpos = some vs) :
    enumTest N Vpos = true ↔ vs.length + 1 = decodeNat N ∧
      (([] :: vs ++ [N]).map decodeNat).SortedLT := by
  have hleft : undelimitBlocks (delimit [] ++ Vpos) = some ([] :: vs) := by
    rw [blocks_delimit, hV]; rfl
  have hright : undelimitBlocks (Vpos ++ delimit N) = some (vs ++ [N]) := by
    rw [blocks_decode_sound hV]
    simpa using undelimitBlocks_flatten_delimit (vs ++ [N])
  have horder : all2 (fun _ a b => decide (decodeNat a < decodeNat b)) []
      (delimit [] ++ Vpos) (Vpos ++ delimit N) = true ↔
      (([] :: vs ++ [N]).map decodeNat).SortedLT := by
    rw [List.sortedLT_iff_isChain, List.isChain_map,
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp [all2, hleft, hright]
  simp only [enumTest, frameCountEq, hleft, List.length_cons, Bool.and_eq_true,
    decide_eq_true_eq, horder]

theorem enum_covers {N : List Bool} {vs : List (List Bool)}
    (hlen : vs.length + 1 = decodeNat N)
    (hsorted : (([] :: vs ++ [N]).map decodeNat).SortedLT) :
    ∀ i, i ∈ ([] :: vs).map decodeNat ↔ i < decodeNat N := by
  let L := ([] :: vs).map decodeNat
  have hs : (L ++ [decodeNat N]).SortedLT := by simpa [L] using hsorted
  obtain ⟨hsL, -, hub⟩ := List.sortedLT_append.mp hs
  have hsub : L.toFinset ⊆ Finset.range (decodeNat N) := fun i hi =>
    Finset.mem_range.mpr (hub i (List.mem_toFinset.mp hi) _ (List.mem_singleton_self _))
  have heq : L.toFinset = Finset.range (decodeNat N) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hsL.nodup, Finset.card_range]
    simp [L, hlen]
  intro i
  change i ∈ L ↔ _
  rw [← List.mem_toFinset, heq, Finset.mem_range]

theorem enumTest_complete {N : List Bool} (hn : 0 < decodeNat N) :
    enumTest N (bitEncode (List.range (decodeNat N)).tail) = true := by
  have h := bitDecode_bitEncode (List.range (decodeNat N)).tail
  rw [decode_list_nat] at h
  obtain ⟨vs, hv, hvs⟩ := Option.map_eq_some_iff.mp h
  have hr : ([] :: vs).map decodeNat = List.range (decodeNat N) := by
    rw [List.map_cons, hvs]
    generalize decodeNat N = n at hn ⊢
    cases n with
    | zero => contradiction
    | succ n => rw [List.range_succ_eq_map]; rfl
  refine (enumTest_iff hv).mpr ⟨by simpa using congrArg List.length hr, ?_⟩
  rw [List.map_append, hr, List.map_singleton, ← List.range_succ]
  exact List.sortedLT_range _

theorem polyEnumTest {N Vpos : List Bool → List Bool} (hN : IsPolyTime N)
    (hV : IsPolyTime Vpos) : IsPolyTime fun s => enumTest (N s) (Vpos s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hall := polyPack (polyConst []) hV
  have hasc := polyAll2 (P := fun _ u v => decide (decodeNat u < decodeNat v))
    (polyNatLt (a.comp f) (a.comp a)) (polyConst []) hall (polyAppend hV (hN.comp polyDelimit))
  exact combine Bool.and (polyFrameCountEq hN hall) hasc

end MetaMathlibExt.Complexity.NPComplete.Internal.GraphFrames
