/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Finset.Sort

/-!
# INDEPENDENT DOMINATING SET on bipartite graphs belongs to NP

This module proves that INDEPENDENT DOMINATING SET on bipartite graphs belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open KAnonymity (bitDecode_pair)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open GraphColoring.Verification (gcCheck ok isPolyTime_gcCheck)

-- A certificate: colours of the edge endpoints, the number of vertices outside the set, those
-- vertices in increasing order, and indices into that list.
private abbrev Witness := List (ℕ × ℕ) × ℕ × List ℕ × List ℕ

-- The certificate condition on decoded data. The listed indices cover the positions of the list
-- of outside vertices, which therefore increases; every outside vertex has a neighbour outside the
-- list, and every edge has an endpoint in the list.
private def Accepts (i : IndependentDominatingSetInstance) (c : Witness) : Prop :=
  ok i.1 2 i.2.1 c.1 = true ∧ 0 < i.2.2 ∧ c.2.2.1.length = c.2.1 ∧ i.1 ≤ i.2.2 + c.2.1 ∧
    (∀ d ∈ c.2.2.1, d < i.1) ∧ (0 < c.2.2.1.length → ∃ j ∈ c.2.2.2, j = 0) ∧
    (∀ j ∈ c.2.2.2, j < c.2.2.1.length ∧ (j + 1 < c.2.2.1.length →
      (∃ k ∈ c.2.2.2, k = j + 1) ∧ c.2.2.1.getD j 0 < c.2.2.1.getD (j + 1) 0)) ∧
    (∀ d ∈ c.2.2.1, ∃ e ∈ i.2.1, (e.1 = d ∧ ¬ ∃ d' ∈ c.2.2.1, d' = e.2) ∨
      (e.2 = d ∧ ¬ ∃ d' ∈ c.2.2.1, d' = e.1)) ∧
    ∀ e ∈ i.2.1, ∃ d ∈ c.2.2.1, d = e.1 ∨ d = e.2

-- The condition `Accepts`, read off an encoding of the instance followed by the certificate.
private def checks (z : List Bool) : Bool :=
  gcCheck (delimit (firstFrame (firstFrame z)) ++
      (delimit (firstFrame (afterFrame (firstFrame z))) ++ bitEncode (2 : ℕ)))
      (firstFrame (afterFrame z)) &&
    (decide (decodeNat (encodeNat 0) < decodeNat (afterFrame (afterFrame (firstFrame z)))) &&
    (frameCountEq (firstFrame (afterFrame (afterFrame z)))
        (firstFrame (afterFrame (afterFrame (afterFrame z)))) &&
    (!decide (decodeNat (encodeNat (decodeNat (afterFrame (afterFrame (firstFrame z))) +
        decodeNat (firstFrame (afterFrame (afterFrame z))))) <
          decodeNat (firstFrame (firstFrame z))) &&
    (allF (fun c d => decide (decodeNat d < decodeNat c)) (firstFrame (firstFrame z))
        (firstFrame (afterFrame (afterFrame (afterFrame z)))) &&
    ((!frameLt (encodeNat 0) (firstFrame (afterFrame (afterFrame (afterFrame z)))) ||
        anyF (fun c j => decide (decodeNat j = decodeNat c)) (encodeNat 0)
          (afterFrame (afterFrame (afterFrame (afterFrame z))))) &&
    (allF (fun c j => frameLt j (firstFrame c) &&
          (!frameLt (encodeNat (decodeNat j + decodeNat (encodeNat 1))) (firstFrame c) ||
            anyF (fun c' k => decide (decodeNat k =
                decodeNat (encodeNat (decodeNat c' + decodeNat (encodeNat 1))))) j (afterFrame c) &&
              decide (decodeNat (frameAt j (firstFrame c)) < decodeNat
                (frameAt (encodeNat (decodeNat j + decodeNat (encodeNat 1))) (firstFrame c)))))
        (delimit (firstFrame (afterFrame (afterFrame (afterFrame z)))) ++
          afterFrame (afterFrame (afterFrame (afterFrame z))))
        (afterFrame (afterFrame (afterFrame (afterFrame z)))) &&
    (allF (fun c d => anyF (fun c' e =>
            decide (decodeNat (firstFrame e) = decodeNat (firstFrame c')) &&
              !anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (afterFrame e)
                (afterFrame c') ||
            decide (decodeNat (afterFrame e) = decodeNat (firstFrame c')) &&
              !anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (firstFrame e)
                (afterFrame c'))
          (delimit d ++ afterFrame c) (firstFrame c))
        (delimit (firstFrame (afterFrame (firstFrame z))) ++
          firstFrame (afterFrame (afterFrame (afterFrame z))))
        (firstFrame (afterFrame (afterFrame (afterFrame z)))) &&
      allF (fun c e => anyF (fun c' d => decide (decodeNat d = decodeNat (firstFrame c')) ||
            decide (decodeNat d = decodeNat (afterFrame c'))) e c)
        (firstFrame (afterFrame (afterFrame (afterFrame z))))
        (firstFrame (afterFrame (firstFrame z))))))))))

private theorem isPolyTime_checks : IsPolyTime checks := by
  have ff := polyFirstFrame.comp polyFirstFrame
  have fa := polyFirstFrame.comp polyAfterFrame
  have af := polyAfterFrame.comp polyFirstFrame
  have aa := polyAfterFrame.comp polyAfterFrame
  have fE := fa.comp polyFirstFrame
  have fK := fa.comp polyAfterFrame
  have fM := aa.comp polyFirstFrame
  have fD := (aa.comp polyAfterFrame).comp polyFirstFrame
  have fJ := (aa.comp polyAfterFrame).comp polyAfterFrame
  have eq := polyNatEq polyAfterFrame polyFirstFrame
  have succ := polyEncodeAdd polyAfterFrame (polyConst (encodeNat 1))
  have hdom : IsPolyTime fun s => anyF (fun c' e =>
      decide (decodeNat (firstFrame e) = decodeNat (firstFrame c')) &&
        !anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (afterFrame e)
          (afterFrame c') ||
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c')) &&
        !anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (firstFrame e)
          (afterFrame c'))
      (delimit (afterFrame s) ++ afterFrame (firstFrame s)) (firstFrame (firstFrame s)) :=
    polyAnyF (combine Bool.or
      (combine Bool.and (polyNatEq af ff) (polyNotB (polyAnyF eq aa fa)))
      (combine Bool.and (polyNatEq aa ff) (polyNotB (polyAnyF eq af fa))))
      (polyPack polyAfterFrame fa) ff
  have hind : IsPolyTime fun s => anyF (fun c' d =>
      decide (decodeNat d = decodeNat (firstFrame c')) ||
        decide (decodeNat d = decodeNat (afterFrame c'))) (afterFrame s) (firstFrame s) :=
    polyAnyF (combine Bool.or (polyNatEq polyAfterFrame ff) (polyNatEq polyAfterFrame fa))
      polyAfterFrame polyFirstFrame
  exact combine Bool.and ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (polyPack ff (polyPack fE (polyConst _))) af).comp isPolyTime_gcCheck)
    (combine Bool.and (polyNatLt (polyConst _) fK)
    (combine Bool.and (polyFrameCountEq fM fD)
    (combine Bool.and (polyNotB (polyNatLt (polyEncodeAdd fK fM) ff))
    (combine Bool.and (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) ff fD)
    (combine Bool.and (combine Bool.or (polyNotB (polyFrameLt (polyConst _) fD))
        (polyAnyF eq (polyConst _) fJ))
    (combine Bool.and (polyAllF (combine Bool.and (polyFrameLt polyAfterFrame ff)
        (combine Bool.or (polyNotB (polyFrameLt succ ff))
          (combine Bool.and (polyAnyF (polyNatEq polyAfterFrame
              (polyEncodeAdd polyFirstFrame (polyConst (encodeNat 1)))) polyAfterFrame fa)
            (polyNatLt (polyFrameAt polyAfterFrame ff) (polyFrameAt succ ff)))))
        (polyPack fD fJ) fJ)
    (combine Bool.and (polyAllF hdom (polyPack fE fD) fD) (polyAllF hind fD fE))))))))

private theorem checks_iff {z : List Bool} {i : IndependentDominatingSetInstance} {c : Witness}
    (h : bitDecode z = some (i, c)) : checks z = true ↔ Accepts i c := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, m, ds, js⟩ := c
  obtain ⟨hx, hw⟩ := decode_pair_fields h
  obtain ⟨hN, hx⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx
  obtain ⟨hC, hw⟩ := decode_pair_fields hw
  obtain ⟨hM, hw⟩ := decode_pair_fields hw
  obtain ⟨hD, hJ⟩ := decode_pair_fields hw
  have nat {b : List Bool} {a : ℕ} (hb : bitDecode b = some a) : decodeNat b = a :=
    Option.some.inj hb
  have e1 : gcCheck (delimit (firstFrame (firstFrame z)) ++
      (delimit (firstFrame (afterFrame (firstFrame z))) ++ bitEncode (2 : ℕ)))
      (firstFrame (afterFrame z)) = ok n 2 es cs := by
    have h2 : bitDecode (α := ℕ) (encodeNat 2) = some 2 := bitDecode_bitEncode (2 : ℕ)
    simp [gcCheck, bitDecode_pair, hN, hE, hC, h2]
  have e5 : allF (fun c d => decide (decodeNat d < decodeNat c)) (firstFrame (firstFrame z))
      (firstFrame (afterFrame (afterFrame (afterFrame z)))) = ds.all fun d => decide (d < n) :=
    allF_decode hD fun b a hb => by rw [nat hb, nat hN]
  have e6 : anyF (fun c j => decide (decodeNat j = decodeNat c)) (encodeNat 0)
      (afterFrame (afterFrame (afterFrame (afterFrame z)))) = js.any fun j => decide (j = 0) :=
    anyF_decode hJ fun b a hb => by rw [nat hb, decode_encodeNat]
  have e7 : allF (fun c j => frameLt j (firstFrame c) &&
        (!frameLt (encodeNat (decodeNat j + decodeNat (encodeNat 1))) (firstFrame c) ||
          anyF (fun c' k => decide (decodeNat k =
              decodeNat (encodeNat (decodeNat c' + decodeNat (encodeNat 1))))) j (afterFrame c) &&
            decide (decodeNat (frameAt j (firstFrame c)) < decodeNat
              (frameAt (encodeNat (decodeNat j + decodeNat (encodeNat 1))) (firstFrame c)))))
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame z)))) ++
        afterFrame (afterFrame (afterFrame (afterFrame z))))
      (afterFrame (afterFrame (afterFrame (afterFrame z)))) =
      js.all fun j => decide (j < ds.length) && (!decide (j + 1 < ds.length) ||
        (js.any fun k => decide (k = j + 1)) && decide (ds.getD j 0 < ds.getD (j + 1) 0)) := by
    refine allF_decode hJ fun b a hb => ?_
    have ek : anyF (fun c' k => decide (decodeNat k = decodeNat c' + 1))
        b (afterFrame (afterFrame (afterFrame (afterFrame z)))) =
        js.any fun k => decide (k = a + 1) :=
      anyF_decode hJ fun b' a' hb' => by simp only [nat hb', nat hb]
    simp only [firstFrame_delimit, afterFrame_delimit, ek, frameLt_decode hD, decode_encodeNat,
      nat hb]
    by_cases hlt : a + 1 < ds.length
    · have hb1 : decodeNat b < ds.length := by rw [nat hb]; omega
      have hb2 : decodeNat (encodeNat (a + 1)) < ds.length := by rw [decode_encodeNat]; exact hlt
      rw [nat (frameAt_decode hD hb1), nat (frameAt_decode hD hb2),
        ← List.getD_eq_getElem ds 0 hb1, ← List.getD_eq_getElem ds 0 hb2, nat hb, decode_encodeNat]
    · simp [hlt]
  have e8 : allF (fun c d => anyF (fun c' e =>
          decide (decodeNat (firstFrame e) = decodeNat (firstFrame c')) &&
            !anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (afterFrame e)
              (afterFrame c') ||
          decide (decodeNat (afterFrame e) = decodeNat (firstFrame c')) &&
            !anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (firstFrame e)
              (afterFrame c'))
        (delimit d ++ afterFrame c) (firstFrame c))
      (delimit (firstFrame (afterFrame (firstFrame z))) ++
        firstFrame (afterFrame (afterFrame (afterFrame z))))
      (firstFrame (afterFrame (afterFrame (afterFrame z)))) =
      ds.all fun d => es.any fun e => decide (e.1 = d) && !ds.any (fun d' => decide (d' = e.2)) ||
        decide (e.2 = d) && !ds.any (fun d' => decide (d' = e.1)) := by
    refine allF_decode hD fun b a hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hE fun b' a' hb' => ?_
    obtain ⟨h1, h2⟩ := decode_pair_fields hb'
    have i1 : anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (firstFrame b')
        (firstFrame (afterFrame (afterFrame (afterFrame z)))) =
        ds.any fun d' => decide (d' = a'.1) :=
      anyF_decode hD fun b'' a'' hb'' => by rw [nat hb'', nat h1]
    have i2 : anyF (fun c'' d' => decide (decodeNat d' = decodeNat c'')) (afterFrame b')
        (firstFrame (afterFrame (afterFrame (afterFrame z)))) =
        ds.any fun d' => decide (d' = a'.2) :=
      anyF_decode hD fun b'' a'' hb'' => by rw [nat hb'', nat h2]
    simp only [firstFrame_delimit, afterFrame_delimit, i1, i2, nat h1, nat h2, nat hb]
  have e9 : allF (fun c e => anyF (fun c' d => decide (decodeNat d = decodeNat (firstFrame c')) ||
        decide (decodeNat d = decodeNat (afterFrame c'))) e c)
      (firstFrame (afterFrame (afterFrame (afterFrame z))))
      (firstFrame (afterFrame (firstFrame z))) =
      es.all fun e => ds.any fun d => decide (d = e.1) || decide (d = e.2) := by
    refine allF_decode hE fun b a hb => ?_
    obtain ⟨h1, h2⟩ := decode_pair_fields hb
    exact anyF_decode hD fun b' a' hb' => by simp only [nat hb', nat h1, nat h2]
  unfold checks
  rw [e1, e5, e6, e7, e8, e9]
  simp only [frameCountEq_decode hD, frameLt_decode hD, decode_encodeNat, nat hK, nat hM, nat hN]
  simp only [Accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.any_eq_false,
    ← imp_iff_not_or, not_exists, not_and]
  simp only [not_lt]

private theorem sound {i : IndependentDominatingSetInstance} {c : Witness} (h : Accepts i c) :
    DominatingSetBipartite.WellFormed i ∧ IndependentDominatingSetFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, m, ds, js⟩ := c
  obtain ⟨hok, hK, hm, hnK, hlt, h0, hstep, hdom, hind⟩ := h
  dsimp only at hok hK hm hnK hlt h0 hstep hdom hind
  obtain ⟨hwf, hcol⟩ := GraphColoring.Verification.sound hok
  -- The listed indices cover the positions of `ds`, so `ds` increases.
  have hcov : ∀ j, j < ds.length → j ∈ js := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨a, ha, rfl⟩ := h0 hj
      exact ha
    | succ j ih =>
      obtain ⟨a, ha, rfl⟩ := ((hstep j (ih (by omega))).2 hj).1
      exact ha
  have hpair : ds.Pairwise (· < ·) := by
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    intro j hj
    have hj' : ds.getD j 0 < ds.getD (j + 1) 0 := ((hstep j (hcov j (by omega))).2 hj).2
    rwa [List.getD_eq_getElem ds 0 (by omega : j < ds.length), List.getD_eq_getElem ds 0 hj] at hj'
  have hnd : ds.Nodup := hpair.imp Nat.ne_of_lt
  have hadj (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
    SimpleGraph.fromRel_adj _ _ _
  refine ⟨⟨hwf, hcol, hK⟩, Finset.univ.filter (fun v : Fin n => (v : ℕ) ∉ ds), ?_, ?_, ?_⟩
  · have hin : (Finset.univ.filter (fun v : Fin n => (v : ℕ) ∈ ds)).card = ds.length := by
      rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, List.mem_toFinset]
      exact ⟨fun ⟨v, hv, hx⟩ => hx ▸ hv, fun hx => ⟨⟨x, hlt x hx⟩, hx, rfl⟩⟩
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v : Fin n => (v : ℕ) ∈ ds)
    rw [Finset.card_univ, Fintype.card_fin, hin] at htot
    change _ ≤ K
    omega
  · intro v
    by_cases hv : (v : ℕ) ∈ ds
    · right
      obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hdom v hv
      · refine ⟨⟨e.2, (hwf.2 e he).2.1⟩, ?_, (hadj _ _).2 ⟨?_, Or.inr ?_⟩⟩
        · simpa using fun h => h2 ⟨_, h, rfl⟩
        · exact fun huv => h2 ⟨e.2, by simpa [← huv] using hv, rfl⟩
        · simpa [← h1] using he
      · refine ⟨⟨e.1, (hwf.2 e he).1⟩, ?_, (hadj _ _).2 ⟨?_, Or.inl ?_⟩⟩
        · simpa using fun h => h2 ⟨_, h, rfl⟩
        · exact fun huv => h2 ⟨e.1, by simpa [← huv] using hv, rfl⟩
        · simpa [← h1] using he
    · left
      simpa using hv
  · intro u hu v hv _ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    obtain ⟨-, he | he⟩ := (hadj u v).1 huv
    · obtain ⟨d, hd, rfl | rfl⟩ := hind _ he
      · exact hu hd
      · exact hv hd
    · obtain ⟨d, hd, rfl | rfl⟩ := hind _ he
      · exact hv hd
      · exact hu hd

private theorem exists_witness {x : List Bool} {i : IndependentDominatingSetInstance}
    (hx : bitDecode x = some i) (hw : DominatingSetBipartite.WellFormed i)
    (hf : IndependentDominatingSetFeasible i) :
    ∃ c : Witness, Accepts i c ∧ (bitEncode c).length ≤ 60 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨⟨hnd, hwf⟩, hbip, hK⟩ := hw
  obtain ⟨S, hS, hdom, hind⟩ := hf
  obtain ⟨cs, hok, hcl, hcb⟩ :=
    GraphColoring.Verification.complete (n := n) (K := 2) (es := es) ⟨hnd, hwf⟩ hbip
  have hadj (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
    SimpleGraph.fromRel_adj _ _ _
  -- The vertices outside the set, in increasing order.
  set ds := Finset.sort ((Finset.univ.filter (fun v : Fin n => v ∉ S)).image
    (fun v : Fin n => (v : ℕ))) with hds
  have hmem (y : ℕ) : y ∈ ds ↔ ∃ v : Fin n, v ∉ S ∧ (v : ℕ) = y := by
    simp [hds, Finset.mem_sort]
  have hout (v : Fin n) : (v : ℕ) ∈ ds ↔ v ∉ S := by
    rw [hmem]
    exact ⟨fun ⟨w, hw, h⟩ => Fin.ext h ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  have hpair : ds.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have hnodup : ds.Nodup := hpair.imp Nat.ne_of_lt
  have hlen : ds.length = (Finset.univ.filter (fun v : Fin n => v ∉ S)).card := by
    rw [hds, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
  have hdom' : ∀ d ∈ ds, ∃ e ∈ es, (e.1 = d ∧ ¬ ∃ d' ∈ ds, d' = e.2) ∨
      (e.2 = d ∧ ¬ ∃ d' ∈ ds, d' = e.1) := by
    intro d hd
    obtain ⟨v, hv, rfl⟩ := (hmem d).1 hd
    obtain hvS | ⟨u, hu, huv⟩ := hdom v
    · exact absurd hvS hv
    obtain ⟨-, he | he⟩ := (hadj u v).1 huv
    · exact ⟨_, he, Or.inr ⟨rfl, fun ⟨d', hd', h⟩ => (hout u).1 (by subst h; exact hd') hu⟩⟩
    · exact ⟨_, he, Or.inl ⟨rfl, fun ⟨d', hd', h⟩ => (hout u).1 (by subst h; exact hd') hu⟩⟩
  refine ⟨(cs, ds.length, ds, List.range ds.length), ⟨hok, hK, rfl, ?_, ?_, ?_, ?_, hdom', ?_⟩, ?_⟩
  · have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v : Fin n => v ∈ S)
    have hsub : (Finset.univ.filter (fun v : Fin n => v ∈ S)).card ≤ S.card :=
      Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
    rw [Finset.card_univ, Fintype.card_fin, ← hlen] at htot
    change n ≤ K + ds.length
    change S.card ≤ K at hS
    omega
  · intro d hd
    obtain ⟨v, -, rfl⟩ := (hmem d).1 hd
    exact v.isLt
  · exact fun h => ⟨0, List.mem_range.2 h, rfl⟩
  · intro j hj
    have hj := List.mem_range.1 hj
    refine ⟨hj, fun hj1 => ⟨⟨j + 1, List.mem_range.2 hj1, rfl⟩, ?_⟩⟩
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj1]
    exact List.pairwise_iff_getElem.mp hpair j (j + 1) hj hj1 (Nat.lt_succ_self j)
  · intro e he
    by_contra hne
    simp only [not_exists, not_and, not_or] at hne
    have hu : (⟨e.1, (hwf e he).1⟩ : Fin n) ∈ S := by
      by_contra h
      exact (hne _ ((hout _).2 h)).1 rfl
    have hv : (⟨e.2, (hwf e he).2.1⟩ : Fin n) ∈ S := by
      by_contra h
      exact (hne _ ((hout _).2 h)).2 rfl
    exact hind _ hu _ hv (fun h => (hwf e he).2.2.1 (congrArg Fin.val h))
      ((hadj _ _).2 ⟨fun h => (hwf e he).2.2.1 (congrArg Fin.val h), Or.inl (by simpa using he)⟩)
  · -- The length of the certificate.
    set y := x.length + 1 with hy
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
    have hes : es.length ≤ y := (decoded_fst_list_length_le hr).trans (by
      simp only [hy, List.length_append, length_delimit]; omega)
    have hn : n.size ≤ y := by
      have := size_decodeNat_le p
      rw [show decodeNat p = n from Option.some.inj hp] at this
      simp only [hy, List.length_append, length_delimit]
      omega
    have hend : ds ⊆ es.map Prod.fst ++ es.map Prod.snd := by
      intro d hd
      obtain ⟨e, he, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hdom' d hd
      · exact List.mem_append_left _ (List.mem_map_of_mem he)
      · exact List.mem_append_right _ (List.mem_map_of_mem he)
    have hL : ds.length ≤ 2 * y := by
      have := (hnodup.subperm hend).length_le
      simp only [List.length_append, List.length_map] at this
      omega
    have e1 := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcb
    have e2 : (bitEncode ds.length).length ≤ 2 * y := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hL
    have e3 := list_nat_encode_length_le ds y fun d hd => by
      obtain ⟨v, -, rfl⟩ := (hmem d).1 hd
      exact (Nat.size_le_size v.isLt.le).trans hn
    have e4 := bounded_nat_list_encode_length_le (List.range ds.length) (2 * y)
      (by simpa using hL) fun v hv => (List.mem_range.1 hv).trans_le hL
    change (delimit (bitEncode cs) ++ (delimit (bitEncode ds.length) ++
      (delimit (bitEncode ds) ++ bitEncode (List.range ds.length)))).length ≤ 60 * y ^ 2
    simp only [List.length_append, length_delimit]
    rw [hcl] at e1
    have h1 := Nat.mul_le_mul hes (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 2 hes))
    have h3 := Nat.mul_le_mul_right (2 * y + 1) hL
    have hy1 : 1 ≤ y := by omega
    nlinarith

-- The verifier of NP membership: an instance and a certificate that decode and pass `checks`.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IndependentDominatingSetInstance × Witness) (delimit q.1 ++ q.2)).isSome &&
    checks (delimit q.1 ++ q.2)

/-- **INDEPENDENT DOMINATING SET on bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetBipartite_mem_NP :
    independentDominatingSetBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hData : PolyDecodable (IndependentDominatingSetInstance × Witness) := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn))
      (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list hn))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hjoin := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verifier,
    polyFromRaw (hjoin.comp (combine Bool.and (hData _ Cslib.Complexity.isPolyTime_id)
      isPolyTime_checks)) fun q => ?_, fun x => ?_⟩
  · obtain ⟨u, w⟩ := q
    have he : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, id_eq, verifier]
  cases hx : bitDecode (α := IndependentDominatingSetInstance) x with
  | none => simp [independentDominatingSetBipartiteDec, verifier, hx, bitDecode_pair]
  | some i =>
    simp only [independentDominatingSetBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := exists_witness hx hw hf
      have hd : bitDecode (α := IndependentDominatingSetInstance × Witness)
          (delimit x ++ bitEncode c) = some (i, c) := by
        simp [bitDecode_pair, hx, bitDecode_bitEncode]
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp only [verifier, hd, Option.isSome_some, Bool.true_and]
      exact (checks_iff hd).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Witness) w with
      | none => simp [verifier, bitDecode_pair, hx, hc] at hv
      | some c =>
        have hd : bitDecode (α := IndependentDominatingSetInstance × Witness)
            (delimit x ++ w) = some (i, c) := by
          simp [bitDecode_pair, hx, hc]
        simp only [verifier, hd, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checks_iff hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
