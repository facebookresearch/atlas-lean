/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotypingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
Internal NP membership proof for `incompletePerfectPhylogenyHaplotypingDec`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open HaplotypeInferencePureParsimony (Explains)
open Cslib.Bioinformatics.Phylogenetics.Splits (IsPerfectPhylogeny FourGametes
  exists_perfectPhylogeny_iff)

-- Certificate: a list of all site indices `0, …, m - 1` and, for each genotype, a list of
-- `m` haplotype-bit pairs `(h₀[k], h₁[k])`.
private abbrev Certificate := List ℕ × List (List (Bool × Bool))

-- A single genotype entry `x` is compatible with the haplotype pair `(b₀, b₁)` and in `{0,1,2,3}`.
private def siteOk (x : ℕ) (p : Bool × Bool) : Bool :=
  (decide (x = 0) && !p.1 && !p.2) ||
  (decide (x = 1) && p.1 && p.2) ||
  (decide (x = 2) && (p.1 != p.2)) ||
  decide (x = 3)

-- One genotype row `g` and its haplotype pair row `r` both have length `m` and agree sitewise.
private def rowOk (m : ℕ) (g : List ℕ) (r : List (Bool × Bool)) : Bool :=
  decide (g.length = m) && decide (g.length = r.length) &&
    (g.zip r).all fun q => siteOk q.1 q.2

-- Whether some haplotype in `H` shows the pair `(a, b)` at sites `(k₁, k₂)`.
private def hasGamete (H : List (List (Bool × Bool))) (k₁ k₂ : ℕ) (a b : Bool) : Bool :=
  H.any fun r =>
    let p₁ := r.getD k₁ (false, false)
    let p₂ := r.getD k₂ (false, false)
    (p₁.1 == a && p₂.1 == b) || (p₁.2 == a && p₂.2 == b)

-- Sites `k₁` and `k₂` do not exhibit all four gametes in `H`.
private def pairOk (H : List (List (Bool × Bool))) (k₁ k₂ : ℕ) : Bool :=
  !(hasGamete H k₁ k₂ false false && hasGamete H k₁ k₂ false true &&
    hasGamete H k₁ k₂ true false && hasGamete H k₁ k₂ true true)

-- Decoded certificate check.
private def check (i : IncompletePerfectPhylogenyHaplotypingInstance) (T : Certificate) : Bool :=
  !i.2.isEmpty &&
  decide T.1.Nodup && decide (T.1.length = i.1) && T.1.all (fun k => decide (k < i.1)) &&
  decide (i.2.length = T.2.length) && (i.2.zip T.2).all (fun q => rowOk i.1 q.1 q.2) &&
  T.1.all fun k₁ => T.1.all fun k₂ => pairOk T.2 k₁ k₂

private theorem siteOk_le_three {x : ℕ} {p : Bool × Bool} (h : siteOk x p = true) : x ≤ 3 := by
  simp only [siteOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, _⟩, _⟩) | ⟨rfl, _⟩) | rfl) <;> omega

private theorem rowOk_get {m : ℕ} {g : List ℕ} {r : List (Bool × Bool)}
    (h : rowOk m g r = true) :
    ∃ (hgm : g.length = m) (hrm : r.length = m),
      ∀ k (hk : k < m), siteOk (g[k]'(by omega)) (r[k]'(by omega)) = true := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hgm, hgr⟩, hall⟩ := h
  refine ⟨hgm, by omega, fun k hk => ?_⟩
  have hmem : (g[k]'(by omega), r[k]'(by omega)) ∈ g.zip r := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [hgm, ← hgr, hk], by simp⟩
  exact List.all_eq_true.mp hall _ hmem

private theorem check_sound {i : IncompletePerfectPhylogenyHaplotypingInstance} {T : Certificate}
    (h : check i T = true) :
    WellFormed i ∧ IncompletePerfectPhylogenyHaplotypingFeasible i := by
  obtain ⟨m, G⟩ := i
  obtain ⟨I, H⟩ := T
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hGne, hInodup, hIlen, hIlt, hGHlen, hrows, hfg⟩ := h
  have hIlt' : ∀ k ∈ I, k < m := fun k hk => by simpa using List.all_eq_true.mp hIlt k hk
  have hIall : ∀ k < m, k ∈ I := fun k hk =>
    ((List.subperm_of_subset hInodup fun a ha => List.mem_range.mpr (hIlt' a ha)).perm_of_length_le
      (by simp [hIlen])).mem_iff.mpr (List.mem_range.mpr hk)
  have hrow : ∀ (j : Fin G.length),
      ∃ (hgm : (G.get j).length = m) (hrm : (H[j.val]'(by omega)).length = m),
        ∀ k (hk : k < m),
          siteOk ((G.get j)[k]'(by omega)) ((H[j.val]'(by omega))[k]'(by omega)) = true := by
    intro j
    have hmem : (G[j.val], H[j.val]'(by omega)) ∈ G.zip H := by
      rw [List.mem_iff_getElem]
      exact ⟨j.val, by simp [← hGHlen], by simp⟩
    obtain ⟨hgm, hrm, hs⟩ := rowOk_get (List.all_eq_true.mp hrows _ hmem)
    exact ⟨by simpa [List.get_eq_getElem] using hgm, hrm, fun k hk => by
      simpa [List.get_eq_getElem] using hs k hk⟩
  have hwf : WellFormed (m, G) := by
    refine ⟨hGne, fun g hg => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨hgm, _, hs⟩ := hrow ⟨j, hj⟩
    have hgm' : G[j].length = m := by simpa [List.get_eq_getElem] using hgm
    refine ⟨hgm', fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hkm : k < m := by rw [← hgm']; exact hk
    exact siteOk_le_three (by simpa [List.get_eq_getElem] using hs k hkm)
  refine ⟨hwf, ?_⟩
  let c : Fin G.length → List ℕ := fun j =>
    (H[j.val]'(by omega)).map fun p => if p.1 != p.2 then 2 else if p.1 then 1 else 0
  let hMat : Fin G.length × Bool → Fin m → Bool := fun x k =>
    let p := (H[x.1.val]'(by omega))[k.val]'(by obtain ⟨_, hrm, _⟩ := hrow x.1; omega)
    if x.2 then p.2 else p.1
  refine ⟨c, hMat, fun j => ?_, ?_⟩
  · have hjH : j.val < H.length := by rw [← hGHlen]; exact j.isLt
    obtain ⟨hgm, hrm, hsall⟩ := hrow j
    constructor
    · refine ⟨by simp only [c, List.length_map, hrm, hgm], ?_, ?_⟩
      · intro x hx
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        split_ifs <;> omega
      · intro k hk hne3
        have hkm : k < m := by rw [← hgm]; exact hk
        have hs := hsall k hkm
        have hgetG : (G.get j).getD k 0 = (G.get j)[k]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        have hgetc : (c j).getD k 0 =
            (let p := (H[j.val]'hjH)[k]'(by omega)
             if p.1 != p.2 then 2 else if p.1 then 1 else 0) := by
          have hk' : k < (c j).length := by simp only [c, List.length_map, hrm]; exact hkm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          simp only [c, List.getElem_map]
        rw [hgetG] at hne3 ⊢
        rw [hgetc]
        simp only [siteOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', bne_iff_ne] at hs
        rcases hs with (((⟨⟨hx, hb₀⟩, hb₁⟩ | ⟨⟨hx, hb₀⟩, hb₁⟩) | ⟨hx, hne⟩) | hx)
        · simp [hb₀, hb₁, ← hx]
        · simp [hb₀, hb₁, ← hx]
        · simp [hne, ← hx]
        · exact absurd hx hne3
    · intro k
      have hkm : k.val < m := k.isLt
      have hk' : k.val < (c j).length := by simp only [c, List.length_map, hrm]; exact hkm
      have hgetc : (c j).getD k.val 0 =
          (let p := (H[j.val]'hjH)[k.val]'(by omega)
           if p.1 != p.2 then 2 else if p.1 then 1 else 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
        simp only [c, List.getElem_map]
      dsimp only [hMat]
      rw [hgetc]
      generalize (H[j.val]'hjH)[k.val]'(by omega) = p
      rcases p with ⟨b₀, b₁⟩
      cases b₀ <;> cases b₁ <;> simp
  · have hpos : 0 < G.length := List.length_pos_iff.mpr hGne
    have hcard : 1 < Fintype.card (Fin G.length × Bool) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    refine (exists_perfectPhylogeny_iff hcard hMat).2 fun k₁ k₂ hfour => ?_
    have hpair := List.all_eq_true.mp (List.all_eq_true.mp hfg k₁.val (hIall k₁.val k₁.isLt))
      k₂.val (hIall k₂.val k₂.isLt)
    have hhas : ∀ a b : Bool, hasGamete H k₁.val k₂.val a b = true := by
      intro a b
      obtain ⟨⟨j, side⟩, h1, h2⟩ := hfour a b
      rw [hasGamete, List.any_eq_true]
      refine ⟨H[j.val]'(by omega), List.getElem_mem _, ?_⟩
      obtain ⟨_, hjlen, _⟩ := hrow j
      have hd1 : (H[j.val]'(by omega)).getD k₁.val (false, false) =
          (H[j.val]'(by omega))[k₁.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hd2 : (H[j.val]'(by omega)).getD k₂.val (false, false) =
          (H[j.val]'(by omega))[k₂.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [hd1, hd2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      cases side
      · exact Or.inl ⟨by simpa [hMat] using h1, by simpa [hMat] using h2⟩
      · exact Or.inr ⟨by simpa [hMat] using h1, by simpa [hMat] using h2⟩
    simp [pairOk, hhas] at hpair

private theorem check_complete {i : IncompletePerfectPhylogenyHaplotypingInstance}
    (hw : WellFormed i) (hf : IncompletePerfectPhylogenyHaplotypingFeasible i) :
    let ⟨m, G⟩ := i
    ∃ H : List (List (Bool × Bool)),
      H.length = G.length ∧ (∀ r ∈ H, r.length = m) ∧ check (m, G) (List.range m, H) = true := by
  obtain ⟨m, G⟩ := i
  obtain ⟨hGne, hGwf⟩ := hw
  obtain ⟨c, hMat, hce, T, hT⟩ := hf
  let H : List (List (Bool × Bool)) :=
    List.ofFn fun j : Fin G.length =>
      List.ofFn fun k : Fin m => (hMat (j, false) k, hMat (j, true) k)
  have hHlen : H.length = G.length := by simp [H]
  have hHrow : ∀ r ∈ H, r.length = m := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simp
  refine ⟨H, hHlen, hHrow, ?_⟩
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, and_assoc]
  refine ⟨hGne, List.nodup_range, List.length_range, ?_, hHlen.symm, ?_, ?_⟩
  · exact List.all_eq_true.mpr fun k hk => decide_eq_true (List.mem_range.mp hk)
  · rw [List.all_eq_true]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hjG : j < G.length := by simp at hj; omega
    have hgj : (G.zip H)[j] = (G[j], H[j]'(by omega)) := List.getElem_zip
    rw [hgj]
    have hgm : G[j].length = m := (hGwf G[j] (List.getElem_mem hjG)).1
    have hrm : (H[j]'(by omega)).length = m := hHrow _ (List.getElem_mem _)
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, hgm, hrm, true_and]
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hkm : k < m := by simp [hgm, hrm] at hk; omega
    have hpk : (G[j].zip (H[j]'(by omega)))[k] =
        (G[j][k]'(by omega), (H[j]'(by omega))[k]'(by omega)) := List.getElem_zip
    rw [hpk]
    have hHjk : (H[j]'(by omega))[k]'(by omega) =
        (hMat (⟨j, hjG⟩, false) ⟨k, hkm⟩, hMat (⟨j, hjG⟩, true) ⟨k, hkm⟩) := by
      simp [H]
    rw [hHjk]
    obtain ⟨⟨_, _, hagree⟩, hexp⟩ := hce ⟨j, hjG⟩
    have hgetG : (G.get ⟨j, hjG⟩).getD k 0 = G[j][k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hgm, hkm]
    have hle3 : G[j][k]'(by omega) ≤ 3 :=
      (hGwf G[j] (List.getElem_mem hjG)).2 _ (List.getElem_mem _)
    obtain ⟨h0, h1, h2⟩ := hexp ⟨k, hkm⟩
    by_cases h3 : G[j][k]'(by omega) = 3
    · simp [siteOk, h3]
    · have hceq : (c ⟨j, hjG⟩).getD k 0 = G[j][k]'(by omega) := by
        rw [← hgetG]
        exact hagree k (by simpa [List.get_eq_getElem, hgm] using hkm) (by rwa [hgetG])
      rw [hceq] at h0 h1 h2
      have hcases : G[j][k]'(by omega) = 0 ∨ G[j][k]'(by omega) = 1 ∨
          G[j][k]'(by omega) = 2 := by omega
      rcases hcases with hx | hx | hx
      · obtain ⟨hf0, ht0⟩ := h0 hx; simp [siteOk, hx, hf0, ht0]
      · obtain ⟨hf1, ht1⟩ := h1 hx; simp [siteOk, hx, hf1, ht1]
      · have hne := h2 hx; simp [siteOk, hx, hne]
  · have hpos : 0 < G.length := List.length_pos_iff.mpr hGne
    have hcard : 1 < Fintype.card (Fin G.length × Bool) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    have hnofg := (exists_perfectPhylogeny_iff hcard hMat).1 ⟨T, hT⟩
    refine List.all_eq_true.mpr fun k₁ hk₁ => List.all_eq_true.mpr fun k₂ hk₂ => ?_
    have hk₁' : k₁ < m := List.mem_range.mp hk₁
    have hk₂' : k₂ < m := List.mem_range.mp hk₂
    by_contra hbad
    rw [Bool.not_eq_true] at hbad
    simp only [pairOk, Bool.not_eq_false', Bool.and_eq_true] at hbad
    obtain ⟨⟨⟨hff, hft⟩, htf⟩, htt⟩ := hbad
    apply hnofg ⟨k₁, hk₁'⟩ ⟨k₂, hk₂'⟩
    intro a b
    have hgab : hasGamete H k₁ k₂ a b = true := by
      cases a <;> cases b <;> assumption
    obtain ⟨r, hr, hmatch⟩ := List.any_eq_true.mp hgab
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hd1 : (List.ofFn fun k : Fin m => (hMat (j, false) k, hMat (j, true) k)).getD k₁
        (false, false) = (hMat (j, false) ⟨k₁, hk₁'⟩, hMat (j, true) ⟨k₁, hk₁'⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk₁']), Option.getD_some]
      simp
    have hd2 : (List.ofFn fun k : Fin m => (hMat (j, false) k, hMat (j, true) k)).getD k₂
        (false, false) = (hMat (j, false) ⟨k₂, hk₂'⟩, hMat (j, true) ⟨k₂, hk₂'⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk₂']), Option.getD_some]
      simp
    simp only [hd1, hd2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(j, false), h1, h2⟩
    · exact ⟨(j, true), h1, h2⟩

-- Size bound for the certificate.
private theorem length_bitEncode_bool_pair (p : Bool × Bool) :
    (bitEncode p).length = 4 := by
  obtain ⟨b₀, b₁⟩ := p
  rfl

private theorem length_bitEncode_bool_pair_list (r : List (Bool × Bool)) :
    (bitEncode r).length = 9 * r.length := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change (delimit (bitEncode p) ++ bitEncode r).length = _
    rw [List.length_append, length_delimit, length_bitEncode_bool_pair, ih, List.length_cons]
    omega

private theorem length_bitEncode_matrix (m : ℕ) (H : List (List (Bool × Bool)))
    (hH : ∀ r ∈ H, r.length = m) :
    (bitEncode H).length = H.length * (18 * m + 1) := by
  induction H with
  | nil => change ([] : List Bool).length = _; simp
  | cons r H ih =>
    have hr := hH r (List.mem_cons_self ..)
    have htl := ih fun s hs => hH s (List.mem_cons_of_mem _ hs)
    change (delimit (bitEncode r) ++ bitEncode H).length = _
    rw [List.length_append, length_delimit, length_bitEncode_bool_pair_list, hr, htl,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_certificate_le {x : List Bool}
    {i : IncompletePerfectPhylogenyHaplotypingInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {H : List (List (Bool × Bool))} (hHlen : H.length = i.2.length)
    (hHrow : ∀ r ∈ H, r.length = i.1) :
    (bitEncode ((List.range i.1, H) : Certificate)).length ≤ 30 * (x.length + 1) ^ 2 := by
  obtain ⟨m, G⟩ := i
  obtain ⟨hGne, hGwf⟩ := hw
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  have hGsum : (G.map List.length).sum ≤ r.length :=
    sum_le_of_decode List.length (fun b g hg => decoded_list_length_le hg) hr
  have hGlen : G.length ≤ r.length := decoded_list_length_le hr
  have hsumEq : (G.map List.length).sum = G.length * m := by
    have hall : ∀ g ∈ G, g.length = m := fun g hg => (hGwf g hg).1
    clear hGne hGwf hGsum hGlen hHlen hHrow hx hr
    induction G with
    | nil => simp
    | cons g G ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
        hall g (List.mem_cons_self ..), ih (fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))]
      omega
  have hGpos : 1 ≤ G.length := List.length_pos_iff.mpr hGne
  have hGm : G.length * m ≤ (delimit p ++ r).length := by
    rw [List.length_append]; omega
  have hm : m ≤ (delimit p ++ r).length := by
    calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ G.length * m := Nat.mul_le_mul_right m hGpos
      _ ≤ (delimit p ++ r).length := hGm
  have hG' : G.length ≤ (delimit p ++ r).length := by
    rw [List.length_append]; omega
  have hI := bounded_nat_list_encode_length_le (List.range m) m (by simp)
    (fun k hk => List.mem_range.mp hk)
  have hH := length_bitEncode_matrix m H hHrow
  change (delimit (bitEncode (List.range m)) ++ bitEncode H).length ≤ _
  rw [List.length_append, length_delimit, hH, hHlen]
  have hsq : m * (2 * m + 1) ≤ (delimit p ++ r).length * (2 * (delimit p ++ r).length + 1) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

-- Canonicalizing a raw `List ℕ` so `FrameCount.countCheck` decides `Nodup`.
private def natCodes : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun l => if l = some false then [true, true, false] else [false])

private theorem natCodes_frame (p r : List Bool) :
    natCodes (delimit p ++ r) =
      delimit (Cslib.Complexity.FramedCNF.normalizeNat p) ++ natCodes r := by
  unfold natCodes
  rw [blocks_frame]
  simp only [List.nil_append, Cslib.Complexity.FramedCNF.normalizeNat]
  split_ifs with h
  · rw [delimit_append, List.append_assoc]; simp [delimit]
  · rw [show p.flatMap (fun b => [true, b]) ++ [false] = delimit p from by
      have := (delimit_append p []).symm
      simpa [delimit] using this]

private theorem natCodes_decode {r : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) r = some as) :
    natCodes r = bitEncode as := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hbs, encode_decoded_nat_blocks]
  clear h hbs
  induction bs with
  | nil => simp [natCodes]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [natCodes_frame, ih]

private theorem countCheck_natCodes {r : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) r = some as) :
    FrameCount.countCheck false (natCodes r) [true, true] = decide as.Nodup := by
  rw [natCodes_decode h]
  have hinj : Function.Injective (bitEncode (α := ℕ)) := fun a b hab => by
    have := congrArg (bitDecode (α := ℕ)) hab
    rw [bitDecode_bitEncode, bitDecode_bitEncode] at this
    exact Option.some.inj this
  change FrameCount.countCheck false ((as.map bitEncode).map delimit).flatten [true, true] = _
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro hall s
    by_cases hs : s ∈ as.map bitEncode
    · have := hall s hs; omega
    · rw [List.count_eq_zero_of_not_mem hs]; omega
  · intro hc s _
    have := hc s; omega

-- Raw verifier checks on bitstrings.
private def natLtRaw (N a : List Bool) : Bool := decide (decodeNat a < decodeNat N)

private def siteOkRaw (_ x p : List Bool) : Bool :=
  let b₀ := (firstFrame p).headD false
  let b₁ := (afterFrame p).headD false
  (decide (decodeNat x = decodeNat []) && !b₀ && !b₁) ||
  (decide (decodeNat x = decodeNat [true]) && b₀ && b₁) ||
  (decide (decodeNat x = decodeNat [false, true]) && (b₀ != b₁)) ||
  decide (decodeNat x = decodeNat [true, true])

private def rowOkRaw (mBits gBits rBits : List Bool) : Bool :=
  frameCountEq mBits gBits && all2 siteOkRaw [] gBits rBits

private def gameteAtRowRaw (a b : Bool) (c r : List Bool) : Bool :=
  let p₁ := frameAt (firstFrame c) r
  let p₂ := frameAt (afterFrame c) r
  ((firstFrame p₁).headD false == a && (firstFrame p₂).headD false == b) ||
  ((afterFrame p₁).headD false == a && (afterFrame p₂).headD false == b)

private def hasGameteRaw (a b : Bool) (Hr k₁ k₂ : List Bool) : Bool :=
  anyF (gameteAtRowRaw a b) (delimit k₁ ++ k₂) Hr

private def pairOk2Raw (c k₂ : List Bool) : Bool :=
  let Hr := firstFrame c
  let k₁ := afterFrame c
  !(hasGameteRaw false false Hr k₁ k₂ && hasGameteRaw false true Hr k₁ k₂ &&
    hasGameteRaw true false Hr k₁ k₂ && hasGameteRaw true true Hr k₁ k₂)

private def pairOk1Raw (c k₁ : List Bool) : Bool :=
  allF pairOk2Raw (delimit (firstFrame c) ++ k₁) (afterFrame c)

private def checkRaw (x w : List Bool) : Bool :=
  let mBits := firstFrame x
  let gBits := afterFrame x
  let iBits := firstFrame w
  let hBits := afterFrame w
  !gBits.isEmpty &&
  FrameCount.countCheck false (natCodes iBits) [true, true] &&
  frameCountEq mBits iBits &&
  allF natLtRaw mBits iBits &&
  all2 rowOkRaw mBits gBits hBits &&
  allF pairOk1Raw (delimit hBits ++ iBits) iBits

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IncompletePerfectPhylogenyHaplotypingInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem siteOkRaw_eq {x p : List Bool} {n : ℕ} {q : Bool × Bool}
    (hx : bitDecode (α := ℕ) x = some n) (hp : bitDecode (α := Bool × Bool) p = some q) :
    siteOkRaw [] x p = siteOk n q := by
  obtain ⟨b₀, b₁⟩ := q
  obtain ⟨h₀, h₁⟩ := decode_pair_fields hp
  rw [siteOkRaw, siteOk, bool_eq_of_decode h₀, bool_eq_of_decode h₁, Option.some.inj hx]
  have d0 : decodeNat [] = 0 := rfl
  have d1 : decodeNat [true] = 1 := rfl
  have d2 : decodeNat [false, true] = 2 := rfl
  have d3 : decodeNat [true, true] = 3 := rfl
  simp [d0, d1, d2, d3]

private theorem rowOkRaw_eq (mBits : List Bool) {gBits rBits : List Bool}
    {g : List ℕ} {r : List (Bool × Bool)}
    (hg : bitDecode (α := List ℕ) gBits = some g)
    (hr : bitDecode (α := List (Bool × Bool)) rBits = some r) :
    rowOkRaw mBits gBits rBits = rowOk (decodeNat mBits) g r := by
  rw [rowOkRaw, rowOk, frameCountEq_decode hg, all2_decode hg hr (fun _ _ _ _ hx hp =>
    siteOkRaw_eq hx hp), Bool.and_assoc]

private theorem hasGameteRaw_eq (a b : Bool) {Hr : List Bool} {H : List (List (Bool × Bool))}
    (hH : bitDecode (α := List (List (Bool × Bool))) Hr = some H)
    {k₁ k₂ : List Bool} (hk₁ : ∀ r ∈ H, decodeNat k₁ < r.length)
    (hk₂ : ∀ r ∈ H, decodeNat k₂ < r.length) :
    hasGameteRaw a b Hr k₁ k₂ = hasGamete H (decodeNat k₁) (decodeNat k₂) a b := by
  rw [hasGameteRaw, hasGamete]
  have hex : ∃ bs, undelimitBlocks Hr = some bs ∧
      List.Forall₂ (fun x r => bitDecode (α := List (Bool × Bool)) x = some r) bs H := by
    change (undelimitBlocks Hr).bind (List.mapM bitDecode) = some H at hH
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hH
    exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩
  obtain ⟨bs, hbs, hfa⟩ := hex
  simp only [anyF, hbs]
  clear hH hbs
  induction hfa with
  | nil => rfl
  | cons hr _ ih =>
    rename_i rb r bs' H' _
    have hr1 : decodeNat k₁ < r.length := hk₁ r (List.mem_cons_self ..)
    have hr2 : decodeNat k₂ < r.length := hk₂ r (List.mem_cons_self ..)
    have hf1 := frameAt_decode hr hr1
    have hf2 := frameAt_decode hr hr2
    obtain ⟨h1a, h1b⟩ := decode_pair_fields hf1
    obtain ⟨h2a, h2b⟩ := decode_pair_fields hf2
    have hstep : gameteAtRowRaw a b (delimit k₁ ++ k₂) rb =
        (let p₁ := r.getD (decodeNat k₁) (false, false)
         let p₂ := r.getD (decodeNat k₂) (false, false)
         (p₁.1 == a && p₂.1 == b) || (p₁.2 == a && p₂.2 == b)) := by
      simp only [gameteAtRowRaw, firstFrame_delimit, afterFrame_delimit,
        bool_eq_of_decode h1a, bool_eq_of_decode h1b,
        bool_eq_of_decode h2a, bool_eq_of_decode h2b, List.headD_cons]
      have hd1 : r.getD (decodeNat k₁) (false, false) = r[decodeNat k₁] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1, Option.getD_some]
      have hd2 : r.getD (decodeNat k₂) (false, false) = r[decodeNat k₂] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some]
      rw [hd1, hd2]
      rfl
    simp only [List.any_cons, hstep,
      ih (fun s hs => hk₁ s (List.mem_cons_of_mem _ hs))
         (fun s hs => hk₂ s (List.mem_cons_of_mem _ hs))]

private theorem allF_decode_mem {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Bool} {c x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, a ∈ as → bitDecode (α := α) b = some a → P c b = Q a) :
    allF P c x = as.all Q := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp only [List.all_cons, hPQ _ _ (List.mem_cons_self ..) hba,
      ih (fun b a ha => hPQ b a (List.mem_cons_of_mem _ ha))]

private theorem checkRaw_eq_true_iff {x w : List Bool}
    {i : IncompletePerfectPhylogenyHaplotypingInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = true ↔ check i T = true := by
  obtain ⟨m, G⟩ := i
  obtain ⟨I, H⟩ := T
  obtain ⟨hm, hG⟩ := decode_pair_fields hx
  obtain ⟨hI, hH⟩ := decode_pair_fields hw
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have h1 : (!(afterFrame x).isEmpty) = !G.isEmpty := by
    cases G with
    | nil =>
      obtain ⟨bs, hbs, hm'⟩ := Option.bind_eq_some_iff.mp hG
      have hlen := length_eq_of_mapM_eq_some bitDecode hm'
      have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      rw [blocks_decode_sound hbs, hbs0]
      rfl
    | cons g Gs =>
      have hne : afterFrame x ≠ [] := by
        intro hnil
        rw [hnil] at hG
        have h0 : bitDecode (α := List (List ℕ)) [] = some [] := rfl
        rw [h0] at hG
        cases hG
      simp [List.isEmpty_eq_false_iff.mpr hne]
  have h2 : FrameCount.countCheck false (natCodes (firstFrame w)) [true, true] =
      decide I.Nodup := countCheck_natCodes hI
  have h3 : frameCountEq (firstFrame x) (firstFrame w) = decide (I.length = m) := by
    rw [frameCountEq_decode hI, em]
  have h4 : allF natLtRaw (firstFrame x) (firstFrame w) = I.all (fun k => decide (k < m)) := by
    rw [allF_decode hI]
    intro b a hb
    rw [natLtRaw, Option.some.inj hb, em]
  have h5 : all2 rowOkRaw (firstFrame x) (afterFrame x) (afterFrame w) =
      (decide (G.length = H.length) && (G.zip H).all (fun q => rowOk m q.1 q.2)) := by
    rw [all2_decode hG hH]
    intro gB rB g r hg hr
    rw [rowOkRaw_eq _ hg hr, em]
  have hfgEq : (I.all fun k => decide (k < m)) = true → decide (G.length = H.length) = true →
      ((G.zip H).all fun q => rowOk m q.1 q.2) = true →
      allF pairOk1Raw (delimit (afterFrame w) ++ firstFrame w) (firstFrame w) =
        I.all fun k₁ => I.all fun k₂ => pairOk H k₁ k₂ := by
    intro a4 a5 a6
    have hIlt : ∀ k ∈ I, k < m := fun k hk => by simpa using List.all_eq_true.mp a4 k hk
    have hHrow : ∀ r ∈ H, r.length = m := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have hlen : G.length = H.length := of_decide_eq_true a5
      have hmem : (G[j]'(by omega), H[j]) ∈ G.zip H := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hlen, hj], by simp⟩
      exact (rowOk_get (List.all_eq_true.mp a6 _ hmem)).2.1
    rw [allF_decode_mem hI]
    intro kb₁ k₁ hk₁mem hkb₁
    simp only [pairOk1Raw, firstFrame_delimit, afterFrame_delimit]
    rw [allF_decode_mem hI]
    intro kb₂ k₂ hk₂mem hkb₂
    have hk₁ : ∀ r ∈ H, decodeNat kb₁ < r.length := fun r hr => by
      rw [Option.some.inj hkb₁, hHrow r hr]; exact hIlt k₁ hk₁mem
    have hk₂ : ∀ r ∈ H, decodeNat kb₂ < r.length := fun r hr => by
      rw [Option.some.inj hkb₂, hHrow r hr]; exact hIlt k₂ hk₂mem
    simp only [pairOk2Raw, pairOk, firstFrame_delimit, afterFrame_delimit,
      hasGameteRaw_eq _ _ hH hk₁ hk₂, Option.some.inj hkb₁, Option.some.inj hkb₂]
  simp only [checkRaw, check, h1, h2, h3, h4, h5, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rw [hfgEq a4 a5 a6] at a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rw [hfgEq a4 a5 a6]
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩

private theorem verify_of_decode {x w : List Bool}
    {i : IncompletePerfectPhylogenyHaplotypingInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = true ↔ check i T = true := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact checkRaw_eq_true_iff hx hw

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := IncompletePerfectPhylogenyHaplotypingInstance) x = none)
    (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) :
    verify (x, w) = false := by
  simp [verify, hw]

-- Polynomial-time proof for `verify`.
private theorem polyBoolEqConst (a : Bool) {f : List Bool → Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => f s == a := by
  cases a
  · convert polyNotB hf using 1; funext s; cases f s <;> rfl
  · convert hf using 1; funext s; cases f s <;> rfl

private theorem polyGameteAtRowRaw (a b : Bool) :
    IsPolyTime fun s => gameteAtRowRaw a b (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp1 : IsPolyTime fun s => frameAt (firstFrame (firstFrame s)) (afterFrame s) :=
    polyFrameAt (hF.comp hF) hA
  have hp2 : IsPolyTime fun s => frameAt (afterFrame (firstFrame s)) (afterFrame s) :=
    polyFrameAt (hF.comp hA) hA
  have h1a := polyBoolEqConst a (polyHead (hp1.comp hF))
  have h2a := polyBoolEqConst b (polyHead (hp2.comp hF))
  have h1b := polyBoolEqConst a (polyHead (hp1.comp hA))
  have h2b := polyBoolEqConst b (polyHead (hp2.comp hA))
  exact combine Bool.or (combine Bool.and h1a h2a) (combine Bool.and h1b h2b)

private theorem polyHasGameteRaw (a b : Bool) {hr k1 k2 : List Bool → List Bool}
    (hhr : IsPolyTime hr) (hk1 : IsPolyTime k1) (hk2 : IsPolyTime k2) :
    IsPolyTime fun s => hasGameteRaw a b (hr s) (k1 s) (k2 s) :=
  polyAnyF (polyGameteAtRowRaw a b) (polyPack hk1 hk2) hhr

private theorem polySiteOkRaw :
    IsPolyTime fun s => siteOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hA.comp hF
  have hp := hA.comp hA
  have hb0 : IsPolyTime fun s => (firstFrame (afterFrame (afterFrame s))).headD false :=
    polyHead (hp.comp hF)
  have hb1 : IsPolyTime fun s => (afterFrame (afterFrame (afterFrame s))).headD false :=
    polyHead (hp.comp hA)
  have heq0 := polyNatEq hx (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
  have heq1 := polyNatEq hx (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  have heq2 :=
    polyNatEq hx (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, true])
  have heq3 :=
    polyNatEq hx (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])
  have h0 := combine Bool.and (combine Bool.and heq0 (polyNotB hb0)) (polyNotB hb1)
  have h1 := combine Bool.and (combine Bool.and heq1 hb0) hb1
  have h2 := combine Bool.and heq2 (combine Bool.xor hb0 hb1)
  have h := combine Bool.or (combine Bool.or (combine Bool.or h0 h1) h2) heq3
  convert h using 2 with s
  simp [siteOkRaw, Bool.bne_eq_xor]

private theorem polyRowOkRaw :
    IsPolyTime fun s => rowOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyFrameCountEq hF (hA.comp hF))
    (polyAll2 polySiteOkRaw (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
      (hA.comp hF) (hA.comp hA))

private theorem polyCountCheck {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => FrameCount.countCheck false (f s) [true, true] :=
  (polyPair hf (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNatLt : IsPolyTime fun s => natLtRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hPairOk2 : IsPolyTime fun s => pairOk2Raw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (polyHasGameteRaw false false (hF.comp hF) (hF.comp hA) hA)
          (polyHasGameteRaw false true (hF.comp hF) (hF.comp hA) hA))
        (polyHasGameteRaw true false (hF.comp hF) (hF.comp hA) hA))
      (polyHasGameteRaw true true (hF.comp hF) (hF.comp hA) hA))
  have hPairOk1 : IsPolyTime fun s => pairOk1Raw (firstFrame s) (afterFrame s) :=
    polyAllF hPairOk2 (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hM := hX.comp hF
  have hG := hX.comp hA
  have hI := hW.comp hF
  have hH := hW.comp hA
  have hnc : IsPolyTime natCodes := polyBlocks _ _ _
  have h1 := polyNotB (hG.comp polyIsEmpty)
  have h2 := polyCountCheck (hI.comp hnc)
  have h3 := polyFrameCountEq hM hI
  have h4 := polyAllF hNatLt hM hI
  have h5 := polyAll2 polyRowOkRaw hM hG hH
  have h6 := polyAllF hPairOk1 (polyPack hH hI) hI
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h1 h2) h3) h4) h5) h6

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable IncompletePerfectPhylogenyHaplotypingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_bool
        polyDecodable_bool)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

-- INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING belongs to NP.
public theorem incompletePerfectPhylogenyHaplotyping_mem_NP :
    incompletePerfectPhylogenyHaplotypingDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IncompletePerfectPhylogenyHaplotypingInstance) x with
  | none =>
    simp [incompletePerfectPhylogenyHaplotypingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [incompletePerfectPhylogenyHaplotypingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨H, hHlen, hHrow, hchk⟩ := check_complete hw hf
      refine ⟨bitEncode ((List.range i.1, H) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hw hHlen hHrow
      · exact (verify_of_decode hx (bitDecode_bitEncode _)).mpr hchk
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        exact check_sound ((verify_of_decode hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal
