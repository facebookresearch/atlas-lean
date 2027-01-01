/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotypingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
Internal NP membership proof for `incompletePerfectPhylogenyHaplotypingDec`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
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

-- Bound the witness from `check_complete` using the dimensions of a well-formed instance.
private theorem length_certificate_le {i : IncompletePerfectPhylogenyHaplotypingInstance}
    (hw : WellFormed i) {H : List (List (Bool × Bool))} (hHlen : H.length = i.2.length)
    (hHrow : ∀ r ∈ H, r.length = i.1) :
    (bitEncode (List.range i.1, H)).length ≤ 30 * ((bitEncode i).length + 1) ^ 2 := by
  let n := (bitEncode i).length
  have hG : (bitEncode i.2).length ≤ n := PolyRaw.length_encode_snd_le i
  have hm : i.1 ≤ n := by
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hw.1
    rw [← (hw.2 g hg).1]
    exact (PolyRaw.length_le_encode_list g).trans ((PolyRaw.length_encode_mem_le hg).trans hG)
  have hlen : H.length ≤ n := hHlen.le.trans ((PolyRaw.length_le_encode_list i.2).trans hG)
  have hI := bounded_nat_list_encode_length_le (List.range i.1) n (by simpa using hm)
    (fun k hk => (List.mem_range.mp hk).trans_le hm)
  have hH := PolyRaw.length_encode_list_le H (n * 9) fun r hr =>
    (PolyRaw.length_encode_list_le r 4 (fun _ _ => le_rfl)).trans
      (Nat.mul_le_mul_right 9 ((hHrow r hr).le.trans hm))
  rw [PolyRaw.length_encode_prod]
  dsimp only
  nlinarith [Nat.mul_le_mul_right (2 * (n * 9) + 1) hlen]

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : IncompletePerfectPhylogenyHaplotypingInstance × Certificate =>
      check z.1 z.2) := by
  have nodup (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.dedup_eq_self]
  simp only [check, rowOk, siteOk, pairOk, hasGamete, nodup, bne_eq, Bool.beq_eq_decide_eq]
  fun_prop

-- INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING belongs to NP.
public theorem incompletePerfectPhylogenyHaplotyping_mem_NP :
    incompletePerfectPhylogenyHaplotypingDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  have hNat := polyCanonical_list polyCanonical_nat
  have dNat := polyDecodable_list polyDecodable_nat
  have hPair := polyCanonical_prod polyCanonical_bool polyCanonical_bool
  have dPair := polyDecodable_prod polyDecodable_bool polyDecodable_bool
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ IncompletePerfectPhylogenyHaplotypingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hNat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list dNat))
    (polyCanonical_prod hNat (polyCanonical_list (polyCanonical_list hPair)))
    (polyDecodable_prod dNat (polyDecodable_list (polyDecodable_list dPair)))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 30 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := IncompletePerfectPhylogenyHaplotypingInstance) x <;>
      simp [incompletePerfectPhylogenyHaplotypingDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨H, hHlen, hHrow, hchk⟩ := check_complete hw hf
    refine ⟨(List.range i.1, H), hchk, ?_⟩
    simpa using length_certificate_le hw hHlen hHrow

end MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal
