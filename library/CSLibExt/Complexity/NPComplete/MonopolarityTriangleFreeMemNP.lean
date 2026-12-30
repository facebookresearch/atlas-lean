/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# MONOPOLARITY OF TRIANGLE-FREE GRAPHS belongs to NP

This module proves `monopolarityTriangleFree_mem_NP`, showing that `monopolarityTriangleFreeDec`
belongs to `Cslib.Complexity.NP` (derived here).

## References

* [R. Churchley and J. Huang, *On the Polarity and Monopolarity of Graphs*][churchley2014polarity]
  (not read; unverified), credited for the problem only.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (gcInst gcCheck_eq length_encode_list_le)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

/-! ### The check on decoded certificates -/

-- The certificate is a pair `(C, S)` of a GRAPH COLORING certificate `C` and a list `S` of
-- vertices.
private abbrev Cert := List (ℕ × ℕ) × List ℕ

private def inS (S : List ℕ) (v : ℕ) : Bool := S.any fun u => decide (v = u)

private def adj (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun f => decide (f.1 = a) && decide (f.2 = b) || decide (f.1 = b) && decide (f.2 = a)

-- For arcs `x → y` and `y' → z`: when they meet (`y = y'`), the three vertices are not all in
-- `S` with `x ≠ z`, and `x` is not adjacent to `z`.
private def pairOk (E : List (ℕ × ℕ)) (S : List ℕ) (x y y' z : ℕ) : Bool :=
  !(decide (y = y') && !decide (x = z) && inS S x && inS S y && inS S z) &&
    !(decide (y = y') && adj E x z)

private def pairAll (E : List (ℕ × ℕ)) (S : List ℕ) (e f : ℕ × ℕ) : Bool :=
  pairOk E S e.1 e.2 f.1 f.2 && pairOk E S e.1 e.2 f.2 f.1 &&
    pairOk E S e.2 e.1 f.1 f.2 && pairOk E S e.2 e.1 f.2 f.1

private def check (i : MonopolarityTriangleFreeInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 c.1 &&
    i.2.all (fun e => inS c.2 e.1 || inS c.2 e.2) &&
    i.2.all fun e => i.2.all (pairAll i.2 c.2 e)

private theorem inS_iff {S : List ℕ} {v : ℕ} : inS S v = true ↔ v ∈ S := by
  simp [inS]

private theorem adj_iff {E : List (ℕ × ℕ)} {a b : ℕ} :
    adj E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hf, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact .inl (by rw [← h₁, ← h₂]; exact hf)
    · exact .inr (by rw [← h₁, ← h₂]; exact hf)
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private theorem pairOk_iff {E : List (ℕ × ℕ)} {S : List ℕ} {x y z : ℕ} :
    pairOk E S x y y z = true ↔
      ¬(x ≠ z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S) ∧ ¬((x, z) ∈ E ∨ (z, x) ∈ E) := by
  unfold pairOk
  rw [← adj_iff, ← inS_iff, ← inS_iff, ← inS_iff]
  generalize adj E x z = a
  generalize inS S x = p
  generalize inS S y = q
  generalize inS S z = r
  cases a <;> cases p <;> cases q <;> cases r <;> by_cases h : x = z <;> simp [h]

-- The graph's adjacency in terms of the edge list.
private theorem graph_adj {i : MonopolarityTriangleFreeInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) :=
  Iff.rfl

-- Two arcs of the graph meeting at `y` pass `pairAll` in one of its four orientations.
private theorem pairOk_of_adj {i : MonopolarityTriangleFreeInstance} {S : List ℕ}
    (h : ∀ e ∈ i.2, ∀ f ∈ i.2, pairAll i.2 S e f = true) {x y z : Fin i.1}
    (hxy : (Graph i).Adj x y) (hyz : (Graph i).Adj y z) :
    pairOk i.2 S x.val y.val y.val z.val = true := by
  rcases hxy.2 with he | he <;> rcases hyz.2 with hf | hf <;>
    have hp := h _ he _ hf <;> simp only [pairAll, Bool.and_eq_true] at hp
  · exact hp.1.1.1
  · exact hp.1.1.2
  · exact hp.1.2
  · exact hp.2

/-! ### Soundness -/

private theorem sound {i : MonopolarityTriangleFreeInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ MonopolarityTriangleFreeFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨C, S⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hC, hcov⟩, hpair⟩ := h
  have hwf := (GraphColoring.Verification.sound hC).1
  have pok := fun {x y z} hxy hyz => pairOk_iff.mp (pairOk_of_adj (i := (n, E)) hpair
    (x := x) (y := y) (z := z) hxy hyz)
  refine ⟨⟨hwf, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact (pok hab hbc).2 hac.2
  · refine ⟨{v | v.val ∉ S}, fun u hu v hv _ huv => ?_, ?_⟩
    · rcases huv.2 with he | he
      · rcases (Bool.or_eq_true _ _).mp (hcov _ he) with h | h
        · exact hu (inS_iff.mp h)
        · exact hv (inS_iff.mp h)
      · rcases (Bool.or_eq_true _ _).mp (hcov _ he) with h | h
        · exact hv (inS_iff.mp h)
        · exact hu (inS_iff.mp h)
    · -- In the induced graph on `S`, a vertex reaches only itself and its neighbours.
      have key : ∀ (u v : ↥({v : Fin n | v.val ∉ S}ᶜ)),
          ((Graph (n, E)).induce {v | v.val ∉ S}ᶜ).Reachable u v →
            u = v ∨ ((Graph (n, E)).induce {v | v.val ∉ S}ᶜ).Adj u v := by
        intro u v ⟨p⟩
        induction p with
        | nil => exact .inl rfl
        | @cons a w b hadj q ih =>
          rcases ih with rfl | hwb
          · exact .inr hadj
          · by_cases hab : a = b
            · exact .inl hab
            · exfalso
              have ha : a.val.val ∈ S := not_not.mp a.2
              have hw : w.val.val ∈ S := not_not.mp w.2
              have hb : b.val.val ∈ S := not_not.mp b.2
              exact (pok hadj hwb).1
                ⟨fun h => hab (Subtype.ext (Fin.ext h)), ha, hw, hb⟩
      intro u v huv hr
      exact (key u v hr).resolve_left huv

/-! ### Completeness -/

private theorem complete {i : MonopolarityTriangleFreeInstance} (hw : WellFormed i)
    (hf : MonopolarityTriangleFreeFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.1.length = i.2.length ∧
      (∀ y ∈ c.1, y.1 < 2 * i.2.length ∧ y.2 < 2 * i.2.length) ∧
      c.2.length ≤ 2 * i.2.length ∧ ∀ v ∈ c.2, v < i.1 := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨hbw, htf⟩ := hw
  obtain ⟨A, hA, hcl⟩ := hf
  have hgc : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨C, hC, hClen, hCb⟩ := GraphColoring.Verification.complete (K := n) hbw hgc
  let out (v : ℕ) : Prop := ∃ h : v < n, (⟨v, h⟩ : Fin n) ∉ A
  let S := (E.flatMap fun e => [e.1, e.2]).filter fun v => decide (out v)
  have memS {v : ℕ} (hv : ∃ e ∈ E, e.1 = v ∨ e.2 = v) : v ∈ S ↔ out v := by
    obtain ⟨e, he, hev⟩ := hv
    simp only [S, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨e, he, hev.imp Eq.symm Eq.symm⟩, h⟩⟩
  -- Membership in `S` for the endpoints of an arc of the graph.
  have memS' {u : Fin n} {w : Fin n} (h : (Graph (n, E)).Adj u w) : u.val ∈ S ↔ u ∉ A := by
    rw [memS]
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.isLt, h⟩⟩
    · rcases h.2 with he | he
      · exact ⟨_, he, .inl rfl⟩
      · exact ⟨_, he, .inr rfl⟩
  refine ⟨(C, S), ?_, hClen, hCb, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hC, fun e he => ?_⟩, fun e he f hf => ?_⟩
    · obtain ⟨hu, hv, hne, -⟩ := hbw.2 e he
      let u : Fin n := ⟨e.1, hu⟩
      let v : Fin n := ⟨e.2, hv⟩
      have hadj : (Graph (n, E)).Adj u v := ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
      rw [Bool.or_eq_true, inS_iff, inS_iff]
      by_contra hno
      simp only [not_or] at hno
      exact hA (not_not.mp fun h => hno.1 ((memS' hadj).mpr h))
        (not_not.mp fun h => hno.2 ((memS' hadj.symm).mpr h)) hadj.ne hadj
    · -- Every arc of `e` and of `f` passes; arcs that do not meet pass trivially.
      have arc : ∀ x y : ℕ, ((x, y) = e ∨ (y, x) = e) → ∃ a b : Fin n,
          a.val = x ∧ b.val = y ∧ (Graph (n, E)).Adj a b := by
        rintro x y (rfl | rfl)
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ he
          exact ⟨⟨x, hu⟩, ⟨y, hv⟩, rfl, rfl, fun h => hne (congrArg Fin.val h), .inl he⟩
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ he
          exact ⟨⟨x, hv⟩, ⟨y, hu⟩, rfl, rfl, fun h => hne (congrArg Fin.val h).symm, .inr he⟩
      have arc' : ∀ x y : ℕ, ((x, y) = f ∨ (y, x) = f) → ∃ a b : Fin n,
          a.val = x ∧ b.val = y ∧ (Graph (n, E)).Adj a b := by
        rintro x y (rfl | rfl)
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ hf
          exact ⟨⟨x, hu⟩, ⟨y, hv⟩, rfl, rfl, fun h => hne (congrArg Fin.val h), .inl hf⟩
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ hf
          exact ⟨⟨x, hv⟩, ⟨y, hu⟩, rfl, rfl, fun h => hne (congrArg Fin.val h).symm, .inr hf⟩
      have good : ∀ x y y' z : ℕ, ((x, y) = e ∨ (y, x) = e) → ((y', z) = f ∨ (z, y') = f) →
          pairOk E S x y y' z = true := by
        intro x y y' z hxy hyz
        by_cases hyy : y = y'
        · rw [← hyy] at hyz ⊢
          obtain ⟨a, b, ha, hb, hab⟩ := arc x y hxy
          obtain ⟨b', c, hb', hc, hbc⟩ := arc' y z hyz
          rw [show b' = b from Fin.ext (hb'.trans hb.symm)] at hbc
          subst ha hb hc
          rw [pairOk_iff]
          have hac : ¬(Graph (n, E)).Adj a c := fun h => htf {a, b, c}
            (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, h, hbc⟩)
          refine ⟨fun ⟨hne, ha, hb, hc⟩ => hac ?_, fun h => hac ⟨?_, h⟩⟩
          · have hr : ((Graph (n, E)).induce Aᶜ).Reachable ⟨a, (memS' hab).mp ha⟩
                ⟨c, (memS' hbc.symm).mp hc⟩ :=
              (SimpleGraph.Adj.reachable (G := (Graph (n, E)).induce Aᶜ)
                (u := ⟨a, (memS' hab).mp ha⟩) (v := ⟨b, (memS' hbc).mp hb⟩) hab).trans
                (SimpleGraph.Adj.reachable (G := (Graph (n, E)).induce Aᶜ)
                  (u := ⟨b, (memS' hbc).mp hb⟩) (v := ⟨c, (memS' hbc.symm).mp hc⟩) hbc)
            exact hcl _ _ (fun h => hne (congrArg (fun w => w.val.val) h)) hr
          · intro hac'
            subst hac'
            rcases h with h | h
            · exact (hbw.2 _ h).2.2.1 rfl
            · exact (hbw.2 _ h).2.2.1 rfl
        · simp [pairOk, hyy]
      simp only [pairAll, Bool.and_eq_true]
      exact ⟨⟨⟨good _ _ _ _ (.inl rfl) (.inl rfl), good _ _ _ _ (.inl rfl) (.inr rfl)⟩,
        good _ _ _ _ (.inr rfl) (.inl rfl)⟩, good _ _ _ _ (.inr rfl) (.inr rfl)⟩
  · calc S.length ≤ (E.flatMap fun e => [e.1, e.2]).length := List.length_filter_le _ _
      _ = 2 * E.length := by
        clear hbw htf hC hClen hCb memS memS'
        induction E with
        | nil => rfl
        | cons e E ih => simp only [List.flatMap_cons, List.length_append]; simp; omega
  · intro v hv
    simp only [S, List.mem_filter, decide_eq_true_eq] at hv
    exact hv.2.1

/-! ### The check on raw bit strings -/

-- Membership of the raw natural `v` in the raw list `S`.
private def inSRaw (S v : List Bool) : Bool :=
  anyF (fun c u => decide (decodeNat c = decodeNat u)) v S

-- The raw edge `f` joins the two raw naturals of the context `delimit x ++ z`.
private def joinsRaw (c f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame f) = decodeNat (afterFrame c)) ||
    decide (decodeNat (firstFrame f) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame f) = decodeNat (firstFrame c))

private def adjRaw (E x z : List Bool) : Bool := anyF joinsRaw (delimit x ++ z) E

private def pairOkRaw (E S x y y' z : List Bool) : Bool :=
  !(decide (decodeNat y = decodeNat y') && !decide (decodeNat x = decodeNat z) &&
      inSRaw S x && inSRaw S y && inSRaw S z) &&
    !(decide (decodeNat y = decodeNat y') && adjRaw E x z)

-- `pairAll`, read on `delimit (delimit E ++ S) ++ e` and a raw edge `f`.
private def pairRaw (d f : List Bool) : Bool :=
  let E := firstFrame (firstFrame d)
  let S := afterFrame (firstFrame d)
  let e := afterFrame d
  pairOkRaw E S (firstFrame e) (afterFrame e) (firstFrame f) (afterFrame f) &&
    pairOkRaw E S (firstFrame e) (afterFrame e) (afterFrame f) (firstFrame f) &&
    pairOkRaw E S (afterFrame e) (firstFrame e) (firstFrame f) (afterFrame f) &&
    pairOkRaw E S (afterFrame e) (firstFrame e) (afterFrame f) (firstFrame f)

-- All pairs for one edge, read on `delimit E ++ S` and a raw edge `e`.
private def rowRaw (c e : List Bool) : Bool := allF pairRaw (delimit c ++ e) (firstFrame c)

private def coverRaw (S e : List Bool) : Bool := inSRaw S (firstFrame e) || inSRaw S (afterFrame e)

private def checkFields (N E C S : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && allF coverRaw S E &&
    allF rowRaw (delimit E ++ S) E

private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (afterFrame x) (firstFrame w) (afterFrame w)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MonopolarityTriangleFreeInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded check -/

private theorem nat_of {p : List Bool} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    decodeNat p = a := Option.some.inj h

private theorem inSRaw_eq {Sw v : List Bool} {S : List ℕ} (hS : bitDecode Sw = some S) :
    inSRaw Sw v = inS S (decodeNat v) := by
  unfold inSRaw inS
  exact anyF_decode hS fun u a hu => by rw [nat_of hu]

private theorem adjRaw_eq {Ew x z : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Ew = some E) :
    adjRaw Ew x z = adj E (decodeNat x) (decodeNat z) := by
  unfold adjRaw adj
  refine anyF_decode hE fun fw f hf => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hf
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, nat_of h₁, nat_of h₂]

private theorem pairOkRaw_eq {Ew Sw x y y' z : List Bool} {E : List (ℕ × ℕ)} {S : List ℕ}
    (hE : bitDecode Ew = some E) (hS : bitDecode Sw = some S) :
    pairOkRaw Ew Sw x y y' z =
      pairOk E S (decodeNat x) (decodeNat y) (decodeNat y') (decodeNat z) := by
  simp only [pairOkRaw, pairOk, inSRaw_eq hS, adjRaw_eq hE]

private theorem checkFields_eq {N Ew Cw Sw : List Bool} {n : ℕ} {E C : List (ℕ × ℕ)}
    {S : List ℕ} (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode Ew = some E)
    (hC : bitDecode Cw = some C) (hS : bitDecode Sw = some S) :
    checkFields N Ew Cw Sw = check (n, E) (C, S) := by
  simp only [checkFields, check, gcCheck_eq hN hE hC]
  congr 1
  · congr 1
    refine allF_decode hE fun ew e he => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    simp only [coverRaw, inSRaw_eq hS, nat_of h₁, nat_of h₂]
  · refine allF_decode hE fun ew e he => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    simp only [rowRaw, firstFrame_delimit]
    refine allF_decode hE fun fw f hf => ?_
    obtain ⟨g₁, g₂⟩ := decode_pair_fields hf
    simp only [pairRaw, pairAll, firstFrame_delimit, afterFrame_delimit, pairOkRaw_eq hE hS,
      nat_of h₁, nat_of h₂, nat_of g₁, nat_of g₂]

private theorem checkRaw_eq {x w : List Bool} {i : MonopolarityTriangleFreeInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨C, S⟩ := c
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hC, hS⟩ := decode_pair_fields hw
  exact checkFields_eq hN hE hC hS

/-! ### The verifier is polynomial-time -/

private theorem polyInS {S v : List Bool → List Bool} (hS : IsPolyTime S) (hv : IsPolyTime v) :
    IsPolyTime fun s => inSRaw (S s) (v s) :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hv hS

private theorem polyAdj {E x z : List Bool → List Bool} (hE : IsPolyTime E) (hx : IsPolyTime x)
    (hz : IsPolyTime z) : IsPolyTime fun s => adjRaw (E s) (x s) (z s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have hj : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (af.comp ff) (ff.comp ff)) (polyNatEq (af.comp af) (ff.comp af)))
      (combine Bool.and (polyNatEq (af.comp ff) (ff.comp af)) (polyNatEq (af.comp af) (ff.comp ff)))
  exact polyAnyF hj (polyPack hx hz) hE

private theorem polyPairOk {E S x y y' z : List Bool → List Bool} (hE : IsPolyTime E)
    (hS : IsPolyTime S) (hx : IsPolyTime x) (hy : IsPolyTime y) (hy' : IsPolyTime y')
    (hz : IsPolyTime z) : IsPolyTime fun s => pairOkRaw (E s) (S s) (x s) (y s) (y' s) (z s) :=
  combine Bool.and
    (polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatEq hy hy') (polyNotB (polyNatEq hx hz))) (polyInS hS hx))
        (polyInS hS hy)) (polyInS hS hz)))
    (polyNotB (combine Bool.and (polyNatEq hy hy') (polyAdj hE hx hz)))

private theorem polyCheckFields {N E C S : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hC : IsPolyTime C) (hS : IsPolyTime S) :
    IsPolyTime fun s => checkFields (N s) (E s) (C s) (S s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have dl := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have app := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  -- In `pairRaw d f` the input is `delimit d ++ f`.
  have dE := (ff.comp ff).comp ff
  have dS := (ff.comp ff).comp af
  have de := ff.comp af
  have hpair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
    simp only [pairRaw]
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyPairOk dE dS (de.comp ff) (de.comp af) (af.comp ff) (af.comp af))
      (polyPairOk dE dS (de.comp ff) (de.comp af) (af.comp af) (af.comp ff)))
      (polyPairOk dE dS (de.comp af) (de.comp ff) (af.comp ff) (af.comp af)))
      (polyPairOk dE dS (de.comp af) (de.comp ff) (af.comp af) (af.comp ff))
  have hrow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hpair (polyPack ff af) (ff.comp ff)
  have hcov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyInS ff (af.comp ff)) (polyInS ff (af.comp af))
  have g := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (app (hN.comp dl) (hE.comp dl)) hN) hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and g (polyAllF hcov hS hE))
    (polyAllF hrow (app (hE.comp dl) hS) hE)

private theorem polyVerify : IsPolyTime verify := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have unf : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have inX := ff.comp unf
  have inW := af.comp unf
  have dpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dinst : PolyDecodable MonopolarityTriangleFreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list dpair)
  have dcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_list polyDecodable_nat)
  have raw := polyCheckFields (inX.comp ff) (inX.comp af) (inW.comp ff) (inW.comp af)
  have h := combine Bool.and (combine Bool.and (dinst _ inX) (dcert _ inW)) raw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  rcases q with ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, checkRaw]

/-! ### Certificate length and the theorem -/

private theorem cert_short {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E)) {c : Cert} (hc₁ : c.1.length = E.length)
    (hcb : ∀ y ∈ c.1, y.1 < 2 * E.length ∧ y.2 < 2 * E.length) (hS : c.2.length ≤ 2 * E.length)
    (hSb : ∀ v ∈ c.2, v < n) :
    (bitEncode c).length ≤ (Polynomial.C 40 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  obtain ⟨p, r, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : n.size ≤ p.length + 1 := by
    rw [← nat_of hp]
    exact size_decodeNat_le p
  have h₁ := GraphColoring.Verification.witness_length_le c.1 (2 * E.length) hcb
  have h₂ : (bitEncode c.2).length ≤ c.2.length * (2 * n.size + 1) :=
    length_encode_list_le c.2 fun v hv => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size (hSb v hv).le
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hE ⊢
  rw [hc₁] at h₁
  have h₃ : c.2.length * (2 * n.size + 1) ≤ 2 * E.length * (2 * (p.length + 1) + 1) :=
    Nat.mul_le_mul hS (by omega)
  nlinarith

/-- **MONOPOLARITY OF TRIANGLE-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem monopolarityTriangleFree_mem_NP :
    monopolarityTriangleFreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MonopolarityTriangleFreeInstance) x with
  | none => simp [monopolarityTriangleFreeDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [monopolarityTriangleFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hc₁, hcb, hS, hSb⟩ := complete hw hf
      refine ⟨bitEncode c, cert_short hx hc₁ hcb hS hSb, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        checkRaw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree
