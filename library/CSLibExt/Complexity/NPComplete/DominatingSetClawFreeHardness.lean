/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetClawFreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs
import CSLibExt.Complexity.NPComplete.EdgeDominatingSetHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# SAT reduces to DOMINATING SET for claw-free graphs

This module proves `satDec_polyManyOneRed_dominatingSetClawFree`: SAT reduces to DOMINATING SET
for claw-free graphs.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetClawFree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open EdgeDominatingSet (EdgeDominatingSetInstance EdgeDominatingSetFeasible)

/-! ### From an edge list to its line graph -/

-- Two listed edges touch when they share an endpoint.
private def touch (e f : ℕ × ℕ) : Bool :=
  decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2)

-- Two listed edges clash when they are the same edge, in either orientation.
private def clash (e f : ℕ × ℕ) : Bool :=
  decide (e.1 = f.1) && decide (e.2 = f.2) || decide (e.1 = f.2) && decide (e.2 = f.1)

-- The pairs `(i, j)` of positions `i < j` of `E` whose entries satisfy `p`.
private def pairsWith (p : ℕ × ℕ → ℕ × ℕ → Bool) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.zipIdx.flatMap fun a => E.zipIdx.flatMap fun b =>
    if decide (a.2 < b.2) && p a.1 b.1 then [(a.2, b.2)] else []

-- An entry that names a vertex outside `{0, …, n - 1}`, or a loop.
private def stray (n : ℕ) (e : ℕ × ℕ) : Bool :=
  !(decide (e.1 < n) && decide (e.2 < n)) || decide (e.1 = e.2)

-- The well-formedness test of an EDGE DOMINATING SET instance.
private def sound (i : EdgeDominatingSetInstance) : Bool :=
  decide ((i.2.1.flatMap fun e => if stray i.1 e then [e] else []).length = 0) &&
    decide ((pairsWith clash i.2.1).length = 0)

-- The DOMINATING SET instance on the line graph, with a fixed no-instance for a malformed input
-- and a fixed yes-instance for the empty edge list.
private def lineInstance (i : EdgeDominatingSetInstance) : DominatingSetInstance :=
  if sound i then
    if decide (i.2.1.length = 0) then (1, [], 1)
    else (i.2.1.length, pairsWith touch i.2.1,
      if decide (i.2.2 < i.2.1.length) then i.2.2 else i.2.1.length)
  else (0, [], 0)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := EdgeDominatingSetInstance) x).elim (0, [], 0) lineInstance)

/-! ### Pairs of positions -/

private theorem touch_iff {e f : ℕ × ℕ} :
    touch e f = true ↔ e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 := by
  simp only [touch, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem touch_comm (e f : ℕ × ℕ) : touch e f = touch f e := by
  rw [Bool.eq_iff_iff, touch_iff, touch_iff]
  omega

private theorem clash_iff {e f : ℕ × ℕ} : clash e f = true ↔ e = f ∨ e = (f.2, f.1) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := f
  simp [clash]

private theorem mem_pairsWith {p : ℕ × ℕ → ℕ × ℕ → Bool} {E : List (ℕ × ℕ)} {i j : ℕ} :
    (i, j) ∈ pairsWith p E ↔
      ∃ (hi : i < E.length) (hj : j < E.length), i < j ∧ p E[i] E[j] = true := by
  simp only [pairsWith, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨e, a⟩, ha, ⟨f, b⟩, hb, h⟩
    dsimp only at ha hb h
    split_ifs at h with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      exact ⟨hi, hj, hc.1, hc.2⟩
    · simp at h
  · rintro ⟨hi, hj, hij, hp⟩
    refine ⟨⟨E[i], i⟩, by simp [hi], ⟨E[j], j⟩, by simp [hj], ?_⟩
    simp [hij, hp]

private theorem nodup_pairsWith (p : ℕ × ℕ → ℕ × ℕ → Bool) (E : List (ℕ × ℕ)) :
    (pairsWith p E).Nodup := by
  have hz : E.zipIdx.Pairwise fun a b => a.2 < b.2 := by
    have h := List.pairwise_lt_range' (s := 0) (n := E.length)
    rw [← List.zipIdx_map_snd 0 E] at h
    exact List.pairwise_map.1 h
  refine List.nodup_flatMap.2 ⟨fun a _ => List.nodup_flatMap.2 ⟨fun b _ => ?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
  · refine hz.imp fun {b c} hbc x hx hy => ?_
    dsimp only at hx hy
    split_ifs at hx hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hx hy
    rw [hx, Prod.mk.injEq] at hy
    omega
  · refine hz.imp fun {a c} hac x hx hy => ?_
    simp only [List.mem_flatMap] at hx hy
    obtain ⟨b, -, hb⟩ := hx
    obtain ⟨d, -, hd⟩ := hy
    split_ifs at hb hd <;> simp only [List.mem_singleton, List.not_mem_nil] at hb hd
    rw [hb, Prod.mk.injEq] at hd
    omega

/-! ### The line graph -/

-- Distinct positions are adjacent in the line graph exactly when their edges touch.
private theorem adj_line {E : List (ℕ × ℕ)} {K : ℕ} {u v : Fin E.length} :
    (Graph (E.length, pairsWith touch E, K)).Adj u v ↔
      u ≠ v ∧ touch (E[u.1]'u.2) (E[v.1]'v.2) = true := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun huv => ?_
  rw [mem_pairsWith, mem_pairsWith]
  constructor
  · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩)
    · exact h
    · rwa [touch_comm]
  · intro h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hlt
    · exact Or.inl ⟨u.2, v.2, hlt, h⟩
    · exact Or.inr ⟨v.2, u.2, hlt, by rwa [touch_comm]⟩

-- The line graph is claw-free: two of any three neighbours of an edge share one of its endpoints.
private theorem isClawFree_line (E : List (ℕ × ℕ)) (K : ℕ) :
    (Graph (E.length, pairsWith touch E, K)).IsClawFree := by
  rintro ⟨c, l₁, l₂, l₃, -, -, -, h₁₂, h₁₃, h₂₃, a₁, a₂, a₃, n₁₂, n₁₃, n₂₃⟩
  rw [adj_line, touch_iff] at a₁ a₂ a₃
  rw [adj_line, touch_iff, not_and] at n₁₂ n₁₃ n₂₃
  have n₁₂ := n₁₂ h₁₂
  have n₁₃ := n₁₃ h₁₃
  have n₂₃ := n₂₃ h₂₃
  obtain ⟨-, a₁⟩ := a₁
  obtain ⟨-, a₂⟩ := a₂
  obtain ⟨-, a₃⟩ := a₃
  omega

private theorem wellFormed_line {E : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K) (hKm : K ≤ E.length) :
    WellFormed (E.length, pairsWith touch E, K) := by
  refine ⟨⟨nodup_pairsWith _ _, fun e he => ?_⟩, isClawFree_line E K, hK, hKm⟩
  obtain ⟨i, j⟩ := e
  obtain ⟨hi, hj, hij, _⟩ := mem_pairsWith.mp he
  refine ⟨hi, hj, hij.ne, fun hji => ?_⟩
  obtain ⟨_, _, hji', _⟩ := mem_pairsWith.mp hji
  omega

/-! ### Well-formed instances -/

private theorem sound_iff {n K : ℕ} {E : List (ℕ × ℕ)} :
    sound (n, E, K) = true ↔ EdgeDominatingSet.WellFormed (n, E, K) := by
  have hstray : (E.flatMap fun e => if stray n e then [e] else []).length = 0 ↔
      ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    refine forall₂_congr fun e _ => ?_
    simp [stray, and_assoc]
  have hclash : (pairsWith clash E).length = 0 ↔
      ∀ (i j : ℕ) (hi : i < E.length) (hj : j < E.length), i < j → clash E[i] E[j] = false := by
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h i j hi hj hij
      by_contra hc
      exact h (i, j) (mem_pairsWith.mpr ⟨hi, hj, hij, by simpa using hc⟩)
    · rintro h ⟨i, j⟩ hm
      obtain ⟨hi, hj, hij, hc⟩ := mem_pairsWith.mp hm
      rw [h i j hi hj hij] at hc
      exact absurd hc (by decide)
  simp only [sound, Bool.and_eq_true, decide_eq_true_eq, hstray, hclash,
    EdgeDominatingSet.WellFormed]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij heq => ?_, fun e he =>
      ⟨(hs e he).1, (hs e he).2.1, (hs e he).2.2, fun hmem => ?_⟩⟩
    · have h := hc i j hi hj hij
      rw [heq] at h
      simp [clash] at h
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem he
      obtain ⟨b, hb, hbe⟩ := List.getElem_of_mem hmem
      rcases lt_trichotomy a b with hab | rfl | hab
      · have h := hc a b ha hb hab
        rw [hbe] at h
        simp [clash] at h
      · exact (hs _ he).2.2 (Prod.ext_iff.mp hbe).2.symm
      · have h := hc b a hb ha hab
        rw [hbe] at h
        simp [clash] at h
  · rintro ⟨hnd, hw⟩
    refine ⟨fun e he => ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩, fun i j hi hj hij => ?_⟩
    rw [Bool.eq_false_iff, ne_eq, clash_iff]
    rintro (h | h)
    · exact List.pairwise_iff_getElem.mp hnd i j hi hj hij h
    · exact (hw E[j] (List.getElem_mem _)).2.2.2 (h ▸ List.getElem_mem hi)

/-! ### Edge dominating sets and dominating sets of the line graph -/

-- An edge dominating set gives a dominating set of the line graph of no larger size.
private theorem feasible_line_of_feasible {n K K' : ℕ} {E : List (ℕ × ℕ)} (hnd : E.Nodup)
    (hK : ∀ c, c ≤ K → c ≤ E.length → c ≤ K') (h : EdgeDominatingSetFeasible (n, E, K)) :
    DominatingSetFeasible (E.length, pairsWith touch E, K') := by
  classical
  obtain ⟨D, hsub, hlen, hdom⟩ := h
  refine ⟨Finset.univ.filter fun v : Fin E.length => E[v.1]'v.2 ∈ D, hK _ ?_ ?_, fun v => ?_⟩
  · calc _ ≤ D.toFinset.card :=
          Finset.card_le_card_of_injOn (fun v : Fin E.length => E[v.1]'v.2)
            (fun v hv => by simpa using hv) (fun u _ v _ huv =>
              Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp huv))
      _ ≤ D.length := List.toFinset_card_le D
      _ ≤ K := hlen
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · obtain ⟨d, hd, hshare⟩ := hdom (E[v.1]'v.2) (List.getElem_mem _)
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (hsub.subset hd)
    by_cases huv : u = v.1
    · subst huv
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    · refine Or.inr ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, ?_⟩
      rw [adj_line]
      exact ⟨fun h => huv (congrArg Fin.val h), touch_iff.mpr hshare⟩

-- A dominating set of the line graph gives an edge dominating set of the same size.
private theorem feasible_of_feasible_line {n K K' : ℕ} {E : List (ℕ × ℕ)} (hK : K' ≤ K)
    (h : DominatingSetFeasible (E.length, pairsWith touch E, K')) :
    EdgeDominatingSetFeasible (n, E, K) := by
  classical
  obtain ⟨S, hcard, hdom⟩ := h
  have hE : (List.finRange E.length).map (fun v : Fin E.length => E[v.1]'v.2) = E := by
    rw [← List.ofFn_eq_map, List.ofFn_getElem]
  have hnd : ((List.finRange E.length).filter (· ∈ S)).Nodup :=
    (List.nodup_finRange _).filter _
  have hset : ((List.finRange E.length).filter (· ∈ S)).toFinset = S := by
    ext v
    simp
  refine ⟨((List.finRange E.length).filter (· ∈ S)).map fun v => E[v.1]'v.2, ?_, ?_,
    fun e he => ?_⟩
  · have h := List.Sublist.map (fun v : Fin E.length => E[v.1]'v.2)
      (List.filter_sublist (p := (· ∈ S)) (l := List.finRange E.length))
    rwa [hE] at h
  · rw [List.length_map, ← List.toFinset_card_of_nodup hnd, hset]
    exact hcard.trans hK
  · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem he
    rcases hdom ⟨v, hv⟩ with hS | ⟨u, hu, hadj⟩
    · exact ⟨E[v], List.mem_map.mpr ⟨⟨v, hv⟩, by simp [hS], rfl⟩, Or.inl rfl⟩
    · rw [adj_line] at hadj
      exact ⟨E[u.1]'u.2, List.mem_map.mpr ⟨u, by simp [hu], rfl⟩, touch_iff.mp hadj.2⟩

/-! ### The reduction preserves the decision -/

private theorem edsDec_eq_dsDec (x : List Bool) :
    EdgeDominatingSet.edgeDominatingSetDec x = dominatingSetClawFreeDec (reduce x) := by
  have hds : ∀ T : DominatingSetInstance,
      dominatingSetClawFreeDec (bitEncode T) = true ↔ WellFormed T ∧ DominatingSetFeasible T :=
    fun T => by simp [dominatingSetClawFreeDec]
  rw [Bool.eq_iff_iff, reduce, hds]
  unfold EdgeDominatingSet.edgeDominatingSetDec
  cases hx : bitDecode (α := EdgeDominatingSetInstance) x with
  | none => simp [WellFormed]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hs : sound (n, E, K) = true
    · have hw := sound_iff.mp hs
      by_cases hE : E.length = 0
      · -- The empty edge list: both instances are yes-instances.
        have hl : lineInstance (n, E, K) = (1, [], 1) := by
          simp [lineInstance, hs, hE]
        rw [hl]
        rw [List.length_eq_zero_iff] at hE
        subst hE
        refine iff_of_true ⟨hw, [], List.Sublist.slnil, Nat.zero_le _,
          fun e he => absurd he List.not_mem_nil⟩ ⟨⟨⟨List.nodup_nil, fun e he =>
            absurd he List.not_mem_nil⟩, ?_, Nat.one_pos, le_rfl⟩, ⟨Finset.univ, by simp,
              fun v => Or.inl (Finset.mem_univ v)⟩⟩
        rintro ⟨c, l₁, -, -, h, -⟩
        exact h (Subsingleton.elim _ _)
      · -- The line graph of a nonempty edge list, with the bound capped at the number of edges.
        have hl : lineInstance (n, E, K) =
            (E.length, pairsWith touch E, if K < E.length then K else E.length) := by
          simp [lineInstance, hs, hE]
        rw [hl]
        have hcapK : (if K < E.length then K else E.length) ≤ K := by split_ifs <;> omega
        have hcapE : (if K < E.length then K else E.length) ≤ E.length := by
          split_ifs <;> omega
        constructor
        · rintro ⟨-, hf⟩
          have hK : 0 < K := by
            obtain ⟨D, -, hlen, hdom⟩ := hf
            obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hE)
            obtain ⟨d, hd, -⟩ := hdom e he
            exact lt_of_lt_of_le (List.length_pos_of_mem hd) hlen
          refine ⟨wellFormed_line (by split_ifs <;> omega) hcapE,
            feasible_line_of_feasible hw.1 (fun c hcK hcm => ?_) hf⟩
          split_ifs <;> omega
        · rintro ⟨-, hf⟩
          exact ⟨hw, feasible_of_feasible_line hcapK hf⟩
    · -- A malformed instance: both are no-instances.
      have hl : lineInstance (n, E, K) = (0, [], 0) := by
        simp [lineInstance, hs]
      rw [hl]
      refine iff_of_false (fun h => hs (sound_iff.mpr h.1)) ?_
      rintro ⟨⟨-, -, h, -⟩, -⟩
      exact absurd h (lt_irrefl 0)

/-! ### The reduction is polynomial-time -/

private theorem polyLineInstance : PolyRaw lineInstance := by
  -- Tests on two natural numbers computed from the same input.
  have eqN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b = g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have ltN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b < g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  -- The four coordinates of a pair of entries.
  have q₁₁ : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have q₁₂ : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2 := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have q₂₁ : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have q₂₂ : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2 := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have htouch : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ) => touch q.1 q.2 :=
    PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
      (eqN q₁₁ q₂₁) (eqN q₁₁ q₂₂)) (eqN q₁₂ q₂₁)) (eqN q₁₂ q₂₂)
  have hclash : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ) => clash q.1 q.2 :=
    PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· && ·) (eqN q₁₁ q₂₁) (eqN q₁₂ q₂₂))
      (PolyRaw.boolOp (· && ·) (eqN q₁₁ q₂₂) (eqN q₁₂ q₂₁))
  -- The loop over pairs of positions, for a test read from a pair of entries.
  have pairs : ∀ {p : ℕ × ℕ → ℕ × ℕ → Bool},
      PolyRaw (fun q : (ℕ × ℕ) × (ℕ × ℕ) => p q.1 q.2) → PolyRaw (pairsWith p) := by
    intro p hp
    have hi : PolyRaw fun r : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => r.1.2.2 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
    have hj : PolyRaw fun r : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => r.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have he : PolyRaw fun r : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => r.1.2.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
    have hf : PolyRaw fun r : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => r.2.1 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hbody : PolyRaw fun r : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        if decide (r.1.2.2 < r.2.2) && p r.1.2.1 r.2.1 then [(r.1.2.2, r.2.2)] else [] :=
      PolyRaw.ite (PolyRaw.boolOp (· && ·) (ltN hi hj)
          (PolyRaw.comp (g := fun q : (ℕ × ℕ) × (ℕ × ℕ) => p q.1 q.2) (PolyRaw.pair he hf) hp))
        (PolyRaw.singleton (PolyRaw.pair hi hj)) PolyRaw.nil
    have hinner : PolyRaw fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.zipIdx.flatMap fun b =>
        if decide (q.2.2 < b.2) && p q.2.1 b.1 then [(q.2.2, b.2)] else [] :=
      PolyRaw.listFlatMap (h := fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.zipIdx)
        (f := fun q b => if decide (q.2.2 < b.2) && p q.2.1 b.1 then [(q.2.2, b.2)] else [])
        (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.zipIdx) PolyRaw.fst PolyRaw.zipIdx) hbody
    exact PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E.zipIdx)
      (f := fun E a => E.zipIdx.flatMap fun b =>
        if decide (a.2 < b.2) && p a.1 b.1 then [(a.2, b.2)] else [])
      PolyRaw.zipIdx hinner
  -- The pieces of an instance.
  have hn : PolyRaw fun i : EdgeDominatingSetInstance => i.1 := PolyRaw.fst
  have hE : PolyRaw fun i : EdgeDominatingSetInstance => i.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hK : PolyRaw fun i : EdgeDominatingSetInstance => i.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hm : PolyRaw fun i : EdgeDominatingSetInstance => i.2.1.length :=
    PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.length) hE PolyRaw.length
  -- The well-formedness test.
  have hstray : PolyRaw fun r : EdgeDominatingSetInstance × (ℕ × ℕ) => stray r.1.1 r.2 := by
    have r₁ : PolyRaw fun r : EdgeDominatingSetInstance × (ℕ × ℕ) => r.1.1 :=
      PolyRaw.comp PolyRaw.fst PolyRaw.fst
    have r₂₁ : PolyRaw fun r : EdgeDominatingSetInstance × (ℕ × ℕ) => r.2.1 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have r₂₂ : PolyRaw fun r : EdgeDominatingSetInstance × (ℕ × ℕ) => r.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    exact PolyRaw.boolOp (fun x y => !x || y)
      (PolyRaw.boolOp (· && ·) (ltN r₂₁ r₁) (ltN r₂₂ r₁)) (eqN r₂₁ r₂₂)
  have hstrays : PolyRaw fun i : EdgeDominatingSetInstance =>
      (i.2.1.flatMap fun e => if stray i.1 e then [e] else []).length :=
    PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.length)
      (PolyRaw.listFlatMap (h := fun i : EdgeDominatingSetInstance => i.2.1)
        (f := fun i e => if stray i.1 e then [e] else []) hE
        (PolyRaw.ite hstray (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)) PolyRaw.length
  have hclashes : PolyRaw fun i : EdgeDominatingSetInstance => (pairsWith clash i.2.1).length :=
    PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.length)
      (PolyRaw.comp (g := pairsWith clash) hE (pairs hclash)) PolyRaw.length
  have hsound : PolyRaw sound :=
    PolyRaw.boolOp (· && ·) (eqN hstrays (PolyRaw.const 0)) (eqN hclashes (PolyRaw.const 0))
  exact PolyRaw.ite hsound
    (PolyRaw.ite (eqN hm (PolyRaw.const 0)) (PolyRaw.const ((1, [], 1) : DominatingSetInstance))
      (PolyRaw.pair hm (PolyRaw.pair (PolyRaw.comp (g := pairsWith touch) hE (pairs htouch))
        (PolyRaw.ite (ltN hK hm) hK hm))))
    (PolyRaw.const ((0, [], 0) : DominatingSetInstance))

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical EdgeDominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable EdgeDominatingSetInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd polyLineInstance _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to DOMINATING SET for claw-free graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2]; Yannakakis and Gavril
(1980). -/
public theorem satDec_polyManyOneRed_dominatingSetClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetClawFreeDec :=
  EdgeDominatingSet.satDec_polyManyOneRed_edgeDominatingSet.trans
    ⟨reduce, polyReduce, edsDec_eq_dsDec⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetClawFree
