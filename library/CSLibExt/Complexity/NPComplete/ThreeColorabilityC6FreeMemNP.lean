/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# 3-COLORABILITY OF C6-FREE GRAPHS belongs to NP

An instance `(n, E, K)` of 3-COLORABILITY OF C6-FREE GRAPHS is a yes-instance exactly when it is
a yes-instance of GRAPH COLORING, `K = 3`, and the graph has no induced cycle on six vertices. So
the verifier of GRAPH COLORING (`GraphColoring.Verification.graphColoringDec_mem_NP`), together
with a polynomial-time check of the two extra conditions on the instance (`sideCheck`), is a
verifier for this problem. The restriction pattern follows the proof that 3-SAT WITH BOUNDED
OCCURRENCES belongs to NP (`CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat`), and the
final theorem restricts GRAPH COLORING's verifier as `fixedKColorabilityDec_mem_NP` does
(`CSLibExt.Complexity.NPComplete.FixedKColorability`).

The check for induced cycles works on the edge list. Every vertex of an induced copy of the cycle
`0 - 1 - 2 - 3 - 4 - 5 - 0` lies on one of the edges `01`, `23` and `45`, so it is enough to run
through all triples of edges of the list, each in either order, take their six endpoints as the
vertices `0, …, 5`, and test whether they are distinct and adjacent exactly as in the cycle. The
general pieces are kept apart: adjacency on a raw edge list (`adjRaw`), loops over tuples of edges
(`allEdgeTuplesRaw`), the table of a pattern graph (`patternTable`) with the test that a vertex
list follows it (`followsTable`), and the characterization of induced copies of a pattern on six
vertices with a perfect matching `01`, `23`, `45` (`isIndContained_iff_not_allEdgeTuples`).

* `dec_eq`: on every bit string, the problem is GRAPH COLORING together with `sideCheck`.
* `threeColorabilityC6Free_mem_NP`: 3-COLORABILITY OF C6-FREE GRAPHS belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-! ### Comparing raw pairs and reading raw lists

General helpers on raw pairs and lists of numbers, kept together so that shared public versions
can replace them. `pairEqRaw` is the same as the private one of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `isPolyTime_pairEqRaw` repeats a
step of that module's proof. -/

/-- The raw pair of numbers `p` equals the raw pair of numbers `k`, read on `delimit k ++ p`:
both components have the same values. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

private theorem isPolyTime_pairEqRaw :
    IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))

/-- The value of the frame at a raw index of a raw list of numbers. -/
private theorem decodeNat_frameAt {r : List Bool} {row : List ℕ} (hr : bitDecode r = some row)
    (j : List Bool) : decodeNat (frameAt j r) = row.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hr
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
  simp only [frameAt, hb]
  by_cases hj : decodeNat j < bs.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hj)]
    rfl

/-! ### Induced patterns in an edge list

These helpers are stated for any edge list and any pattern graph, so that membership proofs for
other problems on graphs without a forbidden induced subgraph can share them. -/

/-- The raw pair `e` joins the two raw numbers of the pair `c`, in either order, read on
`delimit c ++ e`. -/
private def joinsRaw (c e : List Bool) : Bool :=
  pairEqRaw c e || pairEqRaw (delimit (afterFrame c) ++ firstFrame c) e

/-- An edge of the raw edge list `E` joins the raw numbers `u` and `v`, in either order. -/
private def adjRaw (E u v : List Bool) : Bool :=
  anyF joinsRaw (delimit u ++ v) E

private theorem adjRaw_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (u v : List Bool) :
    adjRaw E u v = decide ((decodeNat u, decodeNat v) ∈ es ∨ (decodeNat v, decodeNat u) ∈ es) := by
  have h : anyF joinsRaw (delimit u ++ v) E = es.any fun t =>
      decide (t = (decodeNat u, decodeNat v)) || decide (t = (decodeNat v, decodeNat u)) := by
    refine anyF_decode hE fun b t hb => ?_
    obtain ⟨t₁, t₂⟩ := t
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    have h₁' : decodeNat (firstFrame b) = t₁ := Option.some.inj h₁
    have h₂' : decodeNat (afterFrame b) = t₂ := Option.some.inj h₂
    simp only [joinsRaw, pairEqRaw, firstFrame_delimit, afterFrame_delimit, h₁', h₂',
      Prod.mk.injEq, Bool.decide_and]
  rw [adjRaw, h, Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, rfl | rfl⟩
    · exact Or.inl ht
    · exact Or.inr ht
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

private theorem polyJoinsRaw : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hswap := (polyPack (polyPack (hF.comp hA) (hF.comp hF)) hA).comp isPolyTime_pairEqRaw
  refine combine Bool.or isPolyTime_pairEqRaw ?_
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hswap

private theorem polyAdjRaw {E U V : List Bool → List Bool} (hE : IsPolyTime E)
    (hU : IsPolyTime U) (hV : IsPolyTime V) : IsPolyTime fun s => adjRaw (E s) (U s) (V s) :=
  polyAnyF polyJoinsRaw (polyPack hU hV) hE

/-- `Q` holds on every extension of the vertex list `w` by the endpoints of `k` edges of `es`,
each edge taken in either order; the endpoints of the edge chosen last come first. -/
private def allEdgeTuples (es : List (ℕ × ℕ)) (Q : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, w => Q w
  | k + 1, w => es.all fun t =>
      allEdgeTuples es Q k (t.1 :: t.2 :: w) && allEdgeTuples es Q k (t.2 :: t.1 :: w)

/-- `allEdgeTuples` on the raw edge list `E` and the raw vertex list `w`, read on
`delimit E ++ w`. -/
private def allEdgeTuplesRaw (P : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, c => P c
  | k + 1, c => allF (fun c e =>
      allEdgeTuplesRaw P k (delimit (firstFrame c) ++
        (delimit (firstFrame e) ++ (delimit (afterFrame e) ++ afterFrame c))) &&
      allEdgeTuplesRaw P k (delimit (firstFrame c) ++
        (delimit (afterFrame e) ++ (delimit (firstFrame e) ++ afterFrame c)))) c (firstFrame c)

private theorem allEdgeTuplesRaw_eq {P : List Bool → Bool} {Q : List ℕ → Bool} {E : List Bool}
    {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (hPQ : ∀ (r : List Bool) (l : List ℕ), bitDecode r = some l → P (delimit E ++ r) = Q l) :
    ∀ (k : ℕ) (r : List Bool) (l : List ℕ), bitDecode r = some l →
      allEdgeTuplesRaw P k (delimit E ++ r) = allEdgeTuples es Q k l
  | 0, r, l, hr => hPQ r l hr
  | k + 1, r, l, hr => by
    simp only [allEdgeTuplesRaw, allEdgeTuples, firstFrame_delimit]
    refine allF_decode hE fun b t hb => ?_
    obtain ⟨t₁, t₂⟩ := t
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    have hl₁ : bitDecode (α := List ℕ) (delimit (firstFrame b) ++
        (delimit (afterFrame b) ++ r)) = some (t₁ :: t₂ :: l) := by
      rw [decode_list_delimit, h₁, decode_list_delimit, h₂, hr]
      rfl
    have hl₂ : bitDecode (α := List ℕ) (delimit (afterFrame b) ++
        (delimit (firstFrame b) ++ r)) = some (t₂ :: t₁ :: l) := by
      rw [decode_list_delimit, h₂, decode_list_delimit, h₁, hr]
      rfl
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [allEdgeTuplesRaw_eq hE hPQ k _ _ hl₁, allEdgeTuplesRaw_eq hE hPQ k _ _ hl₂]

private theorem polyAllEdgeTuplesRaw {P : List Bool → Bool} (hP : IsPolyTime P) :
    ∀ (k : ℕ) {C : List Bool → List Bool}, IsPolyTime C →
      IsPolyTime fun s => allEdgeTuplesRaw P k (C s)
  | 0, _, hC => hC.comp hP
  | k + 1, C, hC => by
    have hF := polyFirstFrame
    have hA := polyAfterFrame
    have h₁ := polyAllEdgeTuplesRaw hP k (polyPack (hF.comp hF)
      (polyPack (hA.comp hF) (polyPack (hA.comp hA) (hF.comp hA))))
    have h₂ := polyAllEdgeTuplesRaw hP k (polyPack (hF.comp hF)
      (polyPack (hA.comp hA) (polyPack (hA.comp hF) (hF.comp hA))))
    simp only [allEdgeTuplesRaw]
    exact polyAllF (combine Bool.and h₁ h₂) hC (hC.comp hF)

/-- `allEdgeTuples` runs through all lists `ts` of `k` edges of `es`, each in either order. -/
private theorem allEdgeTuples_iff {es : List (ℕ × ℕ)} {Q : List ℕ → Bool} :
    ∀ (k : ℕ) (w : List ℕ), allEdgeTuples es Q k w = true ↔
      ∀ ts : List (ℕ × ℕ), ts.length = k → (∀ t ∈ ts, t ∈ es ∨ t.swap ∈ es) →
        Q ((ts.reverse.flatMap fun t => [t.1, t.2]) ++ w) = true
  | 0, w => by
    simp only [allEdgeTuples]
    constructor
    · intro h ts hts _
      rw [List.length_eq_zero_iff] at hts
      subst hts
      simpa using h
    · intro h
      simpa using h [] rfl (by simp)
  | k + 1, w => by
    simp only [allEdgeTuples, List.all_eq_true, Bool.and_eq_true, allEdgeTuples_iff k]
    constructor
    · rintro h (_ | ⟨t', ts⟩) hts hmem
      · simp at hts
      · have hk : ts.length = k := by simpa using hts
        have hts' : ∀ t ∈ ts, t ∈ es ∨ t.swap ∈ es :=
          fun t ht => hmem t (List.mem_cons_of_mem _ ht)
        rcases hmem t' List.mem_cons_self with ht' | ht'
        · simpa using (h t' ht').1 ts hk hts'
        · simpa using (h t'.swap ht').2 ts hk hts'
    · intro h t ht
      refine ⟨fun ts hts hmem => ?_, fun ts hts hmem => ?_⟩
      · simpa using h (t :: ts) (by simp [hts]) (by
          intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact Or.inl ht
          · exact hmem t' ht')
      · simpa using h (t.swap :: ts) (by simp [hts]) (by
          intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact Or.inr (by simpa using ht)
          · exact hmem t' ht')

/-- The table of a pattern graph `H` on `Fin m`: the entry `(i, j, H.Adj i j)` for all
`i < j < m`. -/
private def patternTable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    List (ℕ × ℕ × Bool) :=
  (List.finRange m).flatMap fun i => (List.finRange m).filterMap fun j =>
    if i < j then some (i.val, j.val, decide (H.Adj i j)) else none

private theorem mem_patternTable {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {t : ℕ × ℕ × Bool} :
    t ∈ patternTable H ↔ ∃ i j : Fin m, i < j ∧ (i.val, j.val, decide (H.Adj i j)) = t := by
  simp only [patternTable, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]

/-- The vertex list `w` follows the table `tbl` in the edge list `es`: for every entry
`(i, j, b)`, the vertices at the positions `i` and `j` are different, and an edge of `es` joins
them exactly when `b`. -/
private def followsTable (tbl : List (ℕ × ℕ × Bool)) (es : List (ℕ × ℕ)) (w : List ℕ) : Bool :=
  tbl.all fun t => !decide (w.getD t.1 0 = w.getD t.2.1 0) &&
    (decide ((w.getD t.1 0, w.getD t.2.1 0) ∈ es ∨ (w.getD t.2.1 0, w.getD t.1 0) ∈ es) ==
      t.2.2)

/-- `followsTable` at the raw entry `t`, read on `delimit (delimit E ++ w) ++ t`. -/
private def entryRaw (c t : List Bool) : Bool :=
  !decide (decodeNat (frameAt (firstFrame t) (afterFrame c)) =
      decodeNat (frameAt (firstFrame (afterFrame t)) (afterFrame c))) &&
    (adjRaw (firstFrame c) (frameAt (firstFrame t) (afterFrame c))
        (frameAt (firstFrame (afterFrame t)) (afterFrame c)) ==
      (afterFrame (afterFrame t)).headD false)

private theorem followsTableRaw_eq (tbl : List (ℕ × ℕ × Bool)) {E w : List Bool}
    {es : List (ℕ × ℕ)} {l : List ℕ} (hE : bitDecode E = some es) (hw : bitDecode w = some l) :
    allF entryRaw (delimit E ++ w) (bitEncode tbl) = followsTable tbl es l := by
  refine allF_decode (bitDecode_bitEncode tbl) fun b t hb => ?_
  obtain ⟨i, j, c⟩ := t
  obtain ⟨hi, hjc⟩ := decode_pair_fields hb
  obtain ⟨hj, hc⟩ := decode_pair_fields hjc
  have hi' : decodeNat (firstFrame b) = i := Option.some.inj hi
  have hj' : decodeNat (firstFrame (afterFrame b)) = j := Option.some.inj hj
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, adjRaw_eq hE,
    decodeNat_frameAt hw, hi', hj', bool_eq_of_decode hc, List.headD_cons]

private theorem polyEntryRaw : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi := polyFrameAt (hA.comp hF) (hF.comp hA)
  have hj := polyFrameAt ((hA.comp hA).comp hF) (hF.comp hA)
  exact combine Bool.and (polyNotB (polyNatEq hi hj))
    (combine (fun a b => a == b) (polyAdjRaw (hF.comp hF) hi hj) (polyHead ((hA.comp hA).comp hA)))

/-- A vertex list follows the table of `H` when, for all positions `i < j`, its vertices at `i`
and `j` differ and are joined by an edge exactly when `i` and `j` are adjacent in `H`. -/
private theorem followsTable_patternTable_iff {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] {es : List (ℕ × ℕ)} {w : List ℕ} :
    followsTable (patternTable H) es w = true ↔ ∀ i j : Fin m, i < j →
      w.getD i 0 ≠ w.getD j 0 ∧
        (((w.getD i 0, w.getD j 0) ∈ es ∨ (w.getD j 0, w.getD i 0) ∈ es) ↔ H.Adj i j) := by
  simp only [followsTable, List.all_eq_true]
  constructor
  · intro h i j hij
    have := h _ (mem_patternTable.mpr ⟨i, j, hij, rfl⟩)
    simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      decide_eq_decide] using this
  · intro h t ht
    obtain ⟨i, j, hij, rfl⟩ := mem_patternTable.mp ht
    obtain ⟨hne, hiff⟩ := h i j hij
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      decide_eq_decide]
    exact ⟨hne, hiff⟩

/-- **Induced copies of a pattern on six vertices.** Let the pattern `H` on six vertices have
the edges `01`, `23` and `45`. On a well-formed instance, `H` is an induced subgraph of the graph
exactly when some three edges of the list, each in either order, give six endpoints that follow
the table of `H`. -/
private theorem isIndContained_iff_not_allEdgeTuples {H : SimpleGraph (Fin 6)}
    [DecidableRel H.Adj] (h01 : H.Adj 0 1) (h23 : H.Adj 2 3) (h45 : H.Adj 4 5) {n K : ℕ}
    {es : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, es, K)) :
    H.IsIndContained (Graph (n, es, K)) ↔
      allEdgeTuples es (fun w => !followsTable (patternTable H) es w) 3 [] = false := by
  have hadj : ∀ u v : Fin n, (Graph (n, es, K)).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := fun u v =>
    SimpleGraph.fromRel_adj _ u v
  rw [← Bool.not_eq_true, allEdgeTuples_iff, SimpleGraph.isIndContained_iff_exists_comap_eq]
  simp only [not_forall, exists_prop, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  constructor
  · rintro ⟨f, hf⟩
    have hf' : ∀ a b, (Graph (n, es, K)).Adj (f a) (f b) ↔ H.Adj a b := fun a b => by
      rw [← hf]
      rfl
    have hedge : ∀ a b, H.Adj a b → ((f a).val, (f b).val) ∈ es ∨
        ((f a).val, (f b).val).swap ∈ es := fun a b hab =>
      ((hadj _ _).mp ((hf' a b).mpr hab)).2
    refine ⟨[((f 4).val, (f 5).val), ((f 2).val, (f 3).val), ((f 0).val, (f 1).val)], rfl,
      ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hedge 4 5 h45
      · exact hedge 2 3 h23
      · exact hedge 0 1 h01
    · have hget : ∀ a : Fin 6, ([(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val,
          (f 5).val] : List ℕ).getD a.val 0 = (f a).val := by
        intro a
        fin_cases a <;> rfl
      change followsTable (patternTable H) es
        [(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val] = true
      rw [followsTable_patternTable_iff]
      intro a b hab
      rw [hget a, hget b]
      have hne : f a ≠ f b := fun h => (ne_of_lt hab) (f.injective h)
      refine ⟨fun h => hne (Fin.ext h), ?_⟩
      rw [← hf' a b, hadj]
      exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩
  · rintro ⟨ts, hts, hmem, hfol⟩
    rw [followsTable_patternTable_iff] at hfol
    obtain ⟨t₃, t₂, t₁, rfl⟩ := List.length_eq_three.mp hts
    have hend : ∀ t, t ∈ es ∨ t.swap ∈ es → t.1 < n ∧ t.2 < n := by
      rintro t (ht | ht)
      · exact ⟨(hw.2 t ht).1, (hw.2 t ht).2.1⟩
      · exact ⟨(hw.2 _ ht).2.1, (hw.2 _ ht).1⟩
    have h₁ := hend t₁ (hmem t₁ (by simp))
    have h₂ := hend t₂ (hmem t₂ (by simp))
    have h₃ := hend t₃ (hmem t₃ (by simp))
    set w : List ℕ := List.flatMap (fun t => [t.1, t.2]) [t₃, t₂, t₁].reverse ++ [] with hw_def
    have hlt : ∀ a : Fin 6, w.getD a 0 < n := by
      intro a
      fin_cases a
      · exact h₁.1
      · exact h₁.2
      · exact h₂.1
      · exact h₂.2
      · exact h₃.1
      · exact h₃.2
    let g : Fin 6 → Fin n := fun a => ⟨w.getD a 0, hlt a⟩
    have hinj : Function.Injective g := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hfol a b h).1 (congrArg Fin.val hab)
      · exact (hfol b a h).1 (congrArg Fin.val hab).symm
    refine ⟨⟨g, hinj⟩, ?_⟩
    ext a b
    simp only [SimpleGraph.comap_adj, Function.Embedding.coeFn_mk]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [hadj]
      exact ⟨fun h' => ((hfol a b h).2).mp h'.2,
        fun h' => ⟨fun he => (hfol a b h).1 (congrArg Fin.val he), ((hfol a b h).2).mpr h'⟩⟩
    · simp only [SimpleGraph.irrefl]
    · rw [SimpleGraph.adj_comm, H.adj_comm, hadj]
      exact ⟨fun h' => ((hfol b a h).2).mp h'.2,
        fun h' => ⟨fun he => (hfol b a h).1 (congrArg Fin.val he), ((hfol b a h).2).mpr h'⟩⟩

/-! ### 3-COLORABILITY OF C6-FREE GRAPHS -/

/-- The conditions that 3-COLORABILITY OF C6-FREE GRAPHS adds to GRAPH COLORING, on the raw
instance `x = delimit n ++ (delimit E ++ K)`: `K = 3`, and no three edges of `E`, each in either
order, give six endpoints that follow the table of the cycle on six vertices. -/
private def sideCheck (x : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame x)) = 3) &&
    allEdgeTuplesRaw
      (fun c => !allF entryRaw c (bitEncode (patternTable (SimpleGraph.cycleGraph 6))))
      3 (delimit (firstFrame (afterFrame x)) ++ [])

private theorem polySideCheck : IsPolyTime sideCheck := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hK : IsPolyTime fun x => decide (decodeNat (afterFrame (afterFrame x)) = 3) := by
    simpa only [decode_encodeNat, Function.comp_apply] using
      polyNatEq (hA.comp hA) (Cslib.Complexity.isPolyTime_const (α := List Bool) (encodeNat 3))
  have hP : IsPolyTime fun c =>
      !allF entryRaw c (bitEncode (patternTable (SimpleGraph.cycleGraph 6))) :=
    polyNotB (polyAllF polyEntryRaw Cslib.Complexity.isPolyTime_id
      (Cslib.Complexity.isPolyTime_const _))
  exact combine Bool.and hK (polyAllEdgeTuplesRaw hP 3
    (polyPack (hA.comp hF) (Cslib.Complexity.isPolyTime_const [])))

/-- On a decoded, well-formed instance, `sideCheck` says that `K = 3` and that the graph has no
induced cycle on six vertices. -/
private theorem sideCheck_iff {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hw : GraphColoring.WellFormed (n, es, K)) :
    sideCheck x = true ↔
      K = 3 ∧ ¬ (SimpleGraph.cycleGraph 6).IsIndContained (Graph (n, es, K)) := by
  obtain ⟨-, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hr
  have hK' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hloop := allEdgeTuplesRaw_eq
    (P := fun c => !allF entryRaw c (bitEncode (patternTable (SimpleGraph.cycleGraph 6))))
    (Q := fun w => !followsTable (patternTable (SimpleGraph.cycleGraph 6)) es w) hE
    (fun r l hr => by
      show (!allF entryRaw (delimit _ ++ r) _) = _
      rw [followsTableRaw_eq _ hE hr]) 3 [] [] rfl
  have hc := isIndContained_iff_not_allEdgeTuples (H := SimpleGraph.cycleGraph 6)
    (by decide) (by decide) (by decide) hw
  rw [sideCheck, hK', hloop]
  cases h : allEdgeTuples es
      (fun w => !followsTable (patternTable (SimpleGraph.cycleGraph 6)) es w) 3 [] with
  | false =>
    simp [hc.mpr h]
  | true =>
    have : ¬ (SimpleGraph.cycleGraph 6).IsIndContained (Graph (n, es, K)) := fun h' => by
      simp [hc.mp h'] at h
    simp [this]

/-- On every bit string, 3-COLORABILITY OF C6-FREE GRAPHS is GRAPH COLORING together with
`sideCheck`. -/
private theorem dec_eq (x : List Bool) :
    threeColorabilityC6FreeDec x = (GraphColoring.graphColoringDec x && sideCheck x) := by
  classical
  unfold threeColorabilityC6FreeDec GraphColoring.graphColoringDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    dsimp only
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
    by_cases hw : GraphColoring.WellFormed (n, es, K)
    · rw [sideCheck_iff hx hw]
      simp only [WellFormed]
      tauto
    · simp only [WellFormed]
      tauto

/-- **3-COLORABILITY OF C6-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityC6Free_mem_NP :
    threeColorabilityC6FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, fun q => R q && sideCheck q.1,
    StreamScan.polyCombinePair hR (Cslib.Complexity.isPolyTime_fst.comp polySideCheck),
    fun x => ?_⟩
  rw [dec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
