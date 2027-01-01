/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWVRDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.NPComplete.OddCycleTransversalHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Hardness of minimum weighted vertex removal on compass graphs

Use one column for each vertex incident to an edge, one row with opposite calls per edge,
and unit costs. The retained columns have a phasing exactly when the remaining graph is
bipartite. Omitting isolated vertices keeps the matrix polynomial in the binary input length.
-/

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
open Cslib.Complexity.PolynomialEncoding
open Finset SimpleGraph

-- A column embedding may omit vertices, but only isolated ones.
private theorem transfer {m n r : ℕ} (G : SimpleGraph (Fin n)) (M : Fin r → Fin m → Option Bool)
    (f : Fin m ↪ Fin n) (adj : ∀ k l, (compassGraph M).Adj k l ↔ G.Adj (f k) (f l))
    (covers : ∀ ⦃u v⦄, G.Adj u v → ∃ k, f k = u)
    (phase : ∀ ⦃k l⦄, (compassGraph M).Adj k l → majorityPhase M k l = some false) (K : ℕ) :
    IsMWVRFeasible M (fun _ ↦ 1) K ↔
      ∃ D : Finset (Fin n), D.card ≤ K ∧ (G.induce (↑Dᶜ : Set (Fin n))).IsBipartite := by
  classical
  let e : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  constructor
  · rintro ⟨L, hL, h, hh⟩
    let c := Function.extend f h (fun _ ↦ false)
    have ok (u v : Fin n) (hu : u ∉ L.map f) (hv : v ∉ L.map f) (ha : G.Adj u v) :
        c u ≠ c v := by
      obtain ⟨k, rfl⟩ := covers ha
      obtain ⟨l, rfl⟩ := covers ha.symm
      have hk : k ∉ L := fun h ↦ hu (mem_map.mpr ⟨k, h, rfl⟩)
      have hl : l ∉ L := fun h ↦ hv (mem_map.mpr ⟨l, h, rfl⟩)
      have hadj := (adj k l).mpr ha
      have hp := hh hk hl hadj
      rw [phase hadj] at hp
      simp only [c, f.injective.extend_apply]
      intro he
      simp [he] at hp
    refine ⟨L.map f, by simpa using hL, ⟨Coloring.mk (fun u ↦ e (c u.1)) ?_⟩⟩
    intro u v huv
    exact e.injective.ne (ok u v (by simpa using u.2) (by simpa using v.2) huv)
  · rintro ⟨D, hD, ⟨c⟩⟩
    let L := univ.filter fun k ↦ f k ∈ D
    let h := fun k ↦ if hk : f k ∈ (↑Dᶜ : Set (Fin n)) then e.symm (c ⟨f k, hk⟩) else false
    have hsub : L.map f ⊆ D := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hu
      exact (mem_filter.mp hk).2
    refine ⟨L, by simpa using (card_le_card hsub).trans hD, h, ?_⟩
    intro k l hk hl hkl
    have hk' : f k ∈ (↑Dᶜ : Set (Fin n)) := by simpa [L] using hk
    have hl' : f l ∈ (↑Dᶜ : Set (Fin n)) := by simpa [L] using hl
    have he : h k ≠ h l := by
      simp only [h, dite_eq_left hk', dite_eq_left hl']
      exact e.symm.injective.ne (c.valid ((adj k l).mp hkl))
    simp [phase hkl, he]

private abbrev Edges := List (ℕ × ℕ)

private def labels (E : Edges) := (E.map Prod.fst ++ E.map Prod.snd).dedup

private def call (a : ℕ × ℕ) (v : ℕ) : ℕ :=
  if v = a.1 then 0 else if v = a.2 then 1 else 2

private def target (E : Edges) (K : ℕ) : MWVRInstance :=
  (((labels E).length, E.map fun a ↦ (labels E).map (call a), K), (labels E).map fun _ ↦ 1)

private theorem target_valid (E : Edges) (K : ℕ) :
    MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed (target E K).1 ∧
    (target E K).2.length = (target E K).1.1 := by
  refine ⟨?_, by simp [target]⟩
  intro row hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨List.length_map _, ?_⟩
  intro v hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  unfold call
  split_ifs <;> decide

private theorem row_iff (E : Edges) (K : ℕ) (P : (Fin (labels E).length → Option Bool) → Prop) :
    (∃ i, P (matrixOf (target E K).1 i)) ↔
      ∃ a ∈ E, P fun k ↦ entryOfCode (call a ((labels E).get k)) := by
  let rows := E.map fun a ↦ (labels E).map (call a)
  have hex : (∃ i, P (matrixOf (target E K).1 i)) ↔
      ∃ row ∈ rows, P fun k ↦ entryOfCode (row.getD k 2) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨rows.get i, rows.get_mem i, hi⟩
    · rintro ⟨row, hr, hp⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact ⟨i, hp⟩
  have hrow (a : ℕ × ℕ) :
      (fun k : Fin (labels E).length ↦ entryOfCode (((labels E).map (call a)).getD k 2)) =
        fun k ↦ entryOfCode (call a ((labels E).get k)) := by
    funext k
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  rw [hex]
  constructor
  · rintro ⟨row, hr, hp⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact ⟨a, ha, (hrow a) ▸ hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, (hrow a).symm ▸ hp⟩

private theorem opposite {m r : ℕ} {M : Fin r → Fin m → Option Bool} {k l : Fin m}
    (ha : (compassGraph M).Adj k l) (ho : ∀ i, M i k ≠ none → M i l ≠ none → M i k ≠ M i l) :
    majorityPhase M k l = some false := by
  have hzero (a : Bool) : pairCount M k l a a = 0 := by
    rw [pairCount, card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨hk, hl⟩
    exact ho i (by simp [hk]) (by simp [hl]) (hk.trans hl.symm)
  obtain ⟨i, hi, hj⟩ := ha.2
  have hd := ho i hi hj
  have hpos : 0 < pairCount M k l false true ∨ 0 < pairCount M k l true false := by
    simp only [pairCount, card_pos, Finset.Nonempty, mem_filter, mem_univ, true_and]
    cases hk : M i k <;> cases hl : M i l <;> simp [hk, hl] at hi hj hd
    rename_i a b
    cases a <;> cases b <;> simp_all only [ne_eq, not_true_eq_false] <;> grind
  unfold majorityPhase weight
  rw [hzero false, hzero true]
  split_ifs <;> first | rfl | omega

private lemma covered_iff (a : ℕ × ℕ) (v : ℕ) :
    entryOfCode (call a v) ≠ none ↔ v = a.1 ∨ v = a.2 := by
  unfold call
  split_ifs <;> simp_all [entryOfCode]

private theorem target_iff {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K)) :
    IsMWVRFeasible (matrixOf (target E K).1) (fun j ↦ (target E K).2.getD j 0) K ↔
      OddCycleTransversalFeasible (n, E, K) := by
  let M := matrixOf (target E K).1
  have bound (v : ℕ) (hv : v ∈ labels E) : v < n := by
    simp only [labels, List.mem_dedup, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact (hw.2 a ha).1
    · exact (hw.2 a ha).2.1
  let f : Fin (labels E).length ↪ Fin n :=
    ⟨fun k ↦ ⟨(labels E).get k, bound _ ((labels E).get_mem k)⟩,
      fun _ _ he ↦ (List.nodup_dedup _).get_inj_iff.mp (congrArg Fin.val he)⟩
  have hwgt : (fun j : Fin (target E K).1.1 ↦ (target E K).2.getD j 0) = fun _ ↦ 1 := by
    funext j
    change ((labels E).map fun _ ↦ (1 : ℕ)).getD j 0 = 1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact j.isLt), List.getElem_map]
  rw [hwgt]
  apply transfer (m := (labels E).length) (Graph (n, E, K)) M f
  · intro k l
    change (k ≠ l ∧ ∃ i, M i k ≠ none ∧ M i l ≠ none) ↔
      (f k ≠ f l ∧ (((f k).val, (f l).val) ∈ E ∨ ((f l).val, (f k).val) ∈ E))
    rw [row_iff E K (fun row ↦ row k ≠ none ∧ row l ≠ none), f.injective.ne_iff]
    simp only [covered_iff]
    change (_ ∧ ∃ a ∈ E, ((f k).val = a.1 ∨ (f k).val = a.2) ∧
      ((f l).val = a.1 ∨ (f l).val = a.2)) ↔ _
    constructor
    · rintro ⟨hkl, ⟨u, v⟩, he, h₁, h₂⟩
      have hne : (f k).val ≠ (f l).val := fun h ↦ hkl (f.injective (Fin.ext h))
      exact ⟨hkl, by dsimp at h₁ h₂; grind⟩
    · rintro ⟨hkl, he | he⟩
      · exact ⟨hkl, _, he, .inl rfl, .inr rfl⟩
      · exact ⟨hkl, _, he, .inr rfl, .inl rfl⟩
  · intro u v huv
    change _ ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) at huv
    have hu : u.val ∈ labels E := by
      rw [labels, List.mem_dedup, List.mem_append]
      rcases huv.2 with h | h
      · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
      · exact .inr (List.mem_map.mpr ⟨_, h, rfl⟩)
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hu
    exact ⟨k, Fin.ext hk⟩
  · intro k l hkl
    apply opposite hkl
    intro i hk hl he
    obtain ⟨a, _, ha⟩ := (row_iff E K (fun row ↦ row k ≠ none ∧ row l ≠ none ∧
      row k = row l)).mp ⟨i, hk, hl, he⟩
    have hne : (labels E).get k ≠ (labels E).get l := fun h ↦
      hkl.1 ((List.nodup_dedup _).get_inj_iff.mp h)
    simp only [covered_iff] at ha
    obtain ⟨h₁, h₂, eq⟩ := ha
    unfold call at eq
    split_ifs at eq <;> simp only [entryOfCode] at eq <;> grind

private def valid (i : OddCycleTransversalInstance) : Bool :=
  decide (i.2.1.dedup = i.2.1) && i.2.1.all fun a ↦
    decide (a.1 < i.1) && decide (a.2 < i.1) && !decide (a.1 = a.2) &&
      !decide ((a.2, a.1) ∈ i.2.1)

private theorem valid_iff (i : OddCycleTransversalInstance) : valid i = true ↔ WellFormed i := by
  simp [valid, WellFormed, List.dedup_eq_self, and_assoc]

private def bad : MWVRInstance := ((1, [], 0), [])

private def convertGraph (i : OddCycleTransversalInstance) : MWVRInstance :=
  if valid i then target i.2.1 i.2.2 else bad

private theorem polyConvert : PolyRaw convertGraph := by
  unfold convertGraph valid target labels call
  fun_prop

private theorem bad_rejected : mwvrDec (bitEncode bad) = false := by
  simp [mwvrDec, bitDecode_bitEncode, bad]

/-- **SAT reduces to MWVR.** The reduction is polynomial-time and preserves the decision on every
bitstring.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 1. -/
public theorem satDec_polyManyOneRed_mwvr :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwvrDec := by
  apply satDec_polyManyOneRed_oddCycleTransversal.trans
  have hp := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)) (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      FrameLoop.polyDecodable_nat)) polyConvert bad
  refine ⟨fun x ↦ bitEncode
      ((bitDecode (α := OddCycleTransversalInstance) x).elim bad convertGraph),
    hp.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  dsimp only [oddCycleTransversalDec]
  rcases h : bitDecode (α := OddCycleTransversalInstance) x with _ | ⟨n, E, K⟩
  · exact bad_rejected.symm
  · by_cases hw : WellFormed (n, E, K)
    · obtain ⟨hwf, hl⟩ := target_valid E K
      simp only [Option.elim_some, convertGraph, (valid_iff _).mpr hw, ↓reduceIte]
      rw [Bool.eq_iff_iff, mwvrDec, bitDecode_bitEncode]
      simp only [decide_eq_true_eq, hw, hwf, hl, true_and]
      exact (target_iff hw).symm
    · simp [convertGraph, valid_iff, hw, bad_rejected]

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
