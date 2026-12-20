/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM CUT: a sparse cut certificate

A cut of at least `K` edges of a well-formed MAXIMUM CUT instance `(n, E, K)` with `0 < K` is
certified by `K` distinct edges of `E` with a proper 2-coloring of the graph they form, checked
with the GRAPH COLORING verifier `GraphColoring.Verification.ok`, which also checks the edge list
`E` itself (with `n` colors). The colors are given per edge, so the certificate stays short when
`n` is binary and most vertices are isolated.

* `cutOk`, `cutOk_sound`, `cutOk_complete`: the check on decoded data, and its soundness and
  completeness, with colors below `2 |E|`.
* `cutRaw`, `cutRaw_eq`, `polyCutRaw`: the same check on raw bit strings, equal to `cutOk` on
  decodable fields, and polynomial-time.

The proofs reuse the public lemmas `cut_of_bipartite` and `bipartite_of_cut` and the raw lookups
`coords` and `occurs` of `SimpleMaxCutCoBipartiteMemNP`. These checks package the cut part of the
certificate there for reuse in other membership proofs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCut.Verification

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring.Verification (ok gcCheck sound complete isPolyTime_gcCheck)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open SimpleMaxCutCoBipartite (cut_of_bipartite bipartite_of_cut coords_eq occurs occurs_eq
  polyOccurs)

/-! ### The check on decoded data -/

/- **The cut check.** For an instance `(n, E, K)`, color pairs `C` for the edges of `E`, a list
`T` of edges and color pairs `W` for the edges of `T`: `0 < K`, `C` passes the GRAPH COLORING
check of `(n, E, n)`, `W` passes that of `(n, T, 2)`, `T` has length `K`, and every entry of `T`
is an entry of `E`. -/
def cutOk (n K : ℕ) (E C T W : List (ℕ × ℕ)) : Bool :=
  decide (0 < K) && ok n n E C && ok n 2 T W && decide (T.length = K) &&
    T.all fun e => decide (e ∈ E)

/- **Soundness of the cut check.** If `cutOk n K E C T W` holds, then `(n, E, K)` is a
well-formed MAXIMUM CUT instance, `0 < K`, and some set of vertices below `n` cuts at least `K`
edges of `E`. -/
theorem cutOk_sound {n K : ℕ} {E C T W : List (ℕ × ℕ)} (h : cutOk n K E C T W = true) :
    WellFormed (n, E, K) ∧ 0 < K ∧ MaxCutFeasible (n, E, K) := by
  simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk, hc⟩, hw⟩, hl⟩, hsub⟩ := h
  obtain ⟨ht, hb⟩ := sound hw
  have he := (sound hc).1
  exact ⟨he, hk, cut_of_bipartite he.1 ht hb hl hsub⟩

/- **Completeness of the cut check.** If `(n, E, K)` is a well-formed MAXIMUM CUT instance with
`0 < K` and some set of vertices below `n` cuts at least `K` edges of `E`, then `cutOk n K E C T W`
holds for some `C`, `T` and `W` with `T` a sublist of `E` of length `K`, one color pair in `C`
per edge of `E` and one in `W` per edge of `T`, the colors in `C` below `2 |E|` and those in `W`
below `2 |T|`. -/
theorem cutOk_complete {n K : ℕ} {E : List (ℕ × ℕ)} (he : WellFormed (n, E, K)) (hk : 0 < K)
    (hf : MaxCutFeasible (n, E, K)) :
    ∃ C T W : List (ℕ × ℕ), cutOk n K E C T W = true ∧ T.Sublist E ∧ T.length = K ∧
      C.length = E.length ∧ W.length = T.length ∧
      (∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) ∧
      ∀ c ∈ W, c.1 < 2 * T.length ∧ c.2 < 2 * T.length := by
  obtain ⟨T, ht, hTl, htw, htf⟩ := bipartite_of_cut he hf
  obtain ⟨W, hW, hWl, hWb⟩ := complete (n := n) (K := 2) (es := T) htw htf
  have hcolor : GraphColoring.GraphColoringFeasible (n, E, n) :=
    ⟨SimpleGraph.Coloring.mk id fun {_ _} h => h.ne⟩
  obtain ⟨C, hC, hCl, hCb⟩ := complete (show GraphColoring.WellFormed (n, E, n) from he) hcolor
  refine ⟨C, T, W, ?_, ht, hTl, hCl, hWl, hCb, hWb⟩
  simp only [cutOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hk, hC⟩, hW⟩, hTl⟩, fun _ h => ht.subset h⟩

/-! ### Reading raw bit strings -/

/- **The cut check on raw bit strings.** `cutOk` on the raw fields `N`, `E`, `K` of an instance
and `C`, `T`, `W` of a certificate. -/
def cutRaw (N E K C T W : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat K) && gcCheck (delimit N ++ (delimit E ++ N)) C &&
    gcCheck (delimit N ++ (delimit T ++ bitEncode (2 : ℕ))) W && frameCountEq K T &&
    allF occurs E T

/- **`cutRaw` on decodable fields is `cutOk`.** If `N`, `E`, `K`, `C`, `T` and `W` decode as
`n`, `es`, `k`, `cs`, `ts` and `ws`, then `cutRaw N E K C T W = cutOk n k es cs ts ws`. -/
theorem cutRaw_eq {N E K C T W : List Bool} {n k : ℕ} {es cs ts ws : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hk : bitDecode K = some k)
    (hc : bitDecode C = some cs) (ht : bitDecode T = some ts) (hw : bitDecode W = some ws) :
    cutRaw N E K C T W = cutOk n k es cs ts ws := by
  have hsub : allF occurs E T = ts.all (fun e => decide (e ∈ es)) :=
    allF_decode ht fun _ _ h => by rw [occurs_eq he, coords_eq h]
  simp only [cutRaw, cutOk, gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hn, he, ht,
    bitDecode_bitEncode, Option.bind_some, Option.map_some, hc, hw, frameCountEq_decode ht,
    hsub, Option.some.inj hk]
  rfl

/- **`cutRaw` is polynomial-time.** If `N`, `E`, `K`, `C`, `T` and `W` are polynomial-time
computable maps from bit strings to bit strings, so is the test
`z ↦ cutRaw (N z) (E z) (K z) (C z) (T z) (W z)`. -/
theorem polyCutRaw {N E K C T W : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) (ht : IsPolyTime T)
    (hw : IsPolyTime W) :
    IsPolyTime fun z => cutRaw (N z) (E z) (K z) (C z) (T z) (W z) := by
  have g := (polyPair (polyPack hn (polyPack he hn)) hc).comp isPolyTime_gcCheck
  have t := (polyPair (polyPack hn (polyPack ht (polyConst (bitEncode (2 : ℕ))))) hw).comp
    isPolyTime_gcCheck
  have sub := polyAllF (P := occurs) (polyOccurs polyFirstFrame polyAfterFrame) he ht
  have edges := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hk) g) t
  exact combine Bool.and (combine Bool.and edges (polyFrameCountEq hk ht)) sub

end MetaMathlibExt.Complexity.NPComplete.MaxCut.Verification
