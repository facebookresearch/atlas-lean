/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# PARTITION INTO CLIQUES belongs to NP

A certificate for an instance `(n, es, K)` is a list `T : List (ℕ × ℕ)` of pairs `(v, r)` assigning
each non-leader vertex `v` to the leader vertex `r` of its clique. Every vertex not appearing as a
first coordinate in `T` leads its own clique (singleton if no vertex is assigned to it). Because
isolated vertices must lie in singleton cliques, every pair `(v, r)` corresponds to an edge of `G`,
so `T` has at most `2 |es|` entries and stays polynomially bounded even when `n` and `K` are large
in binary.

The verifier checks well-formedness (`0 < K ≤ n`, edges in range with distinct endpoints and no
duplicate or reversed edges) together with the certificate conditions: each `(v, r) ∈ T` has
`v < n`, `r < n`, `v ≠ r`, and an edge between `v` and `r`; first coordinates of `T` are pairwise
distinct; no first coordinate is a second coordinate; distinct first coordinates sharing a second
coordinate are adjacent; and `n - |T| ≤ K`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  a well-formed feasible instance has a passing certificate of bit length at most `18 (|x| + 1)²`
  on an encoding `x` (`length_certificate_le_of_decode`).
* `verify`: the check on bit strings, implemented on raw frames with the loops and comparisons of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans of
  `Cslib.Complexity.PolynomialEncoding.StreamScan`, normalization from
  `Cslib.Complexity.FramedCNF.NormalizeMachine`, and binary decrement from
  `Cslib.Complexity.Karp.CspVerify.decBits` (`polyVerify`); `checkRaw_eq` relates it to `check`.
  The three-state scan proving polynomial time for `decBits` adapts the private `decStep` scan of
  `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, and the `FrameLoop`-based
  verifier structure follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
* `partitionIntoCliques_mem_NP`: PARTITION INTO CLIQUES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: pairs `(v, r)` merging vertex `v` into the clique led by vertex `r`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- Whether `(u, v)` or `(v, u)` occurs in the edge list `es`. -/
private def hasEdge (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- Every pair of elements in list order satisfies `P`. -/
private def allPairsBool {α : Type} (P : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (P a) && allPairsBool P as

/-- An edge has distinct endpoints below `n`. -/
private def edgeOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- Two edges are neither equal nor reversed. -/
private def edgePairOk (e₁ e₂ : ℕ × ℕ) : Bool :=
  !(decide (e₁.1 = e₂.1) && decide (e₁.2 = e₂.2)) &&
    !(decide (e₁.2 = e₂.1) && decide (e₁.1 = e₂.2))

/-- A certificate entry `(v, r)` merges `v < n` into the clique of an adjacent leader `r < n`. -/
private def entryOk (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < n) && decide (p.2 < n) && !decide (p.1 = p.2) && hasEdge es p.1 p.2

/-- Two certificate entries have no member-leader clash and connect vertices sharing a leader. -/
private def pairConsistent (es : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  !decide (p.1 = q.2) &&
    (!decide (p.2 = q.2) || decide (p.1 = q.1) || hasEdge es p.1 q.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : PartitionIntoCliquesInstance) (T : Certificate) : Bool :=
  decide (0 < i.2.2) && decide (i.2.2 ≤ i.1) &&
    i.2.1.all (edgeOk i.1) && allPairsBool edgePairOk i.2.1 &&
    T.all (entryOk i.1 i.2.1) &&
    allPairsBool (fun p q => !decide (p.1 = q.1)) T &&
    T.all (fun p => T.all (pairConsistent i.2.1 p)) &&
    decide (i.1 - T.length ≤ i.2.2)

private theorem hasEdge_eq_true (es : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem allPairsBool_eq_true {α : Type} (P : α → α → Bool) (as : List α) :
    allPairsBool P as = true ↔ as.Pairwise fun a b => P a b = true := by
  induction as with
  | nil => simp [allPairsBool]
  | cons a as ih => simp [allPairsBool, ih, List.all_eq_true]

private theorem edgePairOk_eq_true (e₁ e₂ : ℕ × ℕ) :
    edgePairOk e₁ e₂ = true ↔ e₁ ≠ e₂ ∧ (e₁.2, e₁.1) ≠ e₂ := by
  obtain ⟨a, b⟩ := e₁
  obtain ⟨c, d⟩ := e₂
  simp only [edgePairOk, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, ne_eq, Prod.mk.injEq]
  tauto

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : PartitionIntoCliquesInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allPairsBool_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, heOk⟩, hePair⟩, hTOk⟩, hTFst⟩, hTCons⟩, hCard⟩ := h
  have heValid : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have := heOk e he
    simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have heSymm : Std.Symm fun e₁ e₂ : ℕ × ℕ => edgePairOk e₁ e₂ = true := ⟨fun e₁ e₂ hab => by
    rw [edgePairOk_eq_true] at hab ⊢
    exact ⟨hab.1.symm, fun h => hab.2 (by cases e₁; cases e₂; simp_all)⟩⟩
  have hnd : es.Nodup := hePair.imp fun h => ((edgePairOk_eq_true _ _).mp h).1
  have hwf : WellFormed (n, es, K) := by
    refine ⟨⟨hnd, fun e he => ?_⟩, hKpos, hKn⟩
    obtain ⟨h1, h2, hne⟩ := heValid e he
    refine ⟨h1, h2, hne, fun hrev => ?_⟩
    have hneq : e ≠ (e.2, e.1) := fun heq => hne (congrArg Prod.fst heq)
    exact ((edgePairOk_eq_true e (e.2, e.1)).mp (hePair.forall he hrev hneq)).2 rfl
  have hTValid : ∀ p ∈ T, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ ((p.1, p.2) ∈ es ∨ (p.2, p.1) ∈ es) := by
    intro p hp
    have := hTOk p hp
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, hasEdge_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hTCons' : ∀ p ∈ T, ∀ q ∈ T,
      p.1 ≠ q.2 ∧ (p.2 = q.2 → p.1 ≠ q.1 → (p.1, q.1) ∈ es ∨ (q.1, p.1) ∈ es) := by
    intro p hp q hq
    have := hTCons p hp q hq
    simp only [pairConsistent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, hasEdge_eq_true] at this
    refine ⟨this.1, fun heq hne => ?_⟩
    rcases this.2 with (h | h) | h
    · exact absurd heq h
    · exact absurd h hne
    · exact h
  have hFstNodup : (T.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hTFst.imp fun h => by
      simpa [Bool.not_eq_true', decide_eq_false_iff_not] using h
  let mlist : List (Fin n) := T.attach.map fun p => ⟨p.1.1, (hTValid p.1 p.2).1⟩
  have hmlen : mlist.length = T.length := by simp [mlist]
  have hmMap : mlist.map Fin.val = T.map Prod.fst := by
    simp only [mlist, List.map_map, Function.comp_def, List.attach_map_val]
  have hmnd : mlist.Nodup := List.Nodup.of_map Fin.val (hmMap ▸ hFstNodup)
  let M : Finset (Fin n) := mlist.toFinset
  have hMcard : M.card = T.length := by rw [List.toFinset_card_of_nodup hmnd, hmlen]
  have hMmem : ∀ v : Fin n, v ∈ M ↔ ∃ p ∈ T, p.1 = v.val := by
    intro v
    simp [M, mlist, Fin.ext_iff]
  let L : Finset (Fin n) := Mᶜ
  have hLcard : L.card = n - T.length := by rw [Finset.card_compl, Fintype.card_fin, hMcard]
  let leader : Fin n → L := fun v =>
    if hv : v ∈ M then
      let p := Classical.choose ((hMmem v).mp hv)
      let hp := Classical.choose_spec ((hMmem v).mp hv)
      ⟨⟨p.2, (hTValid p hp.1).2.1⟩, Finset.mem_compl.mpr fun hm => by
        obtain ⟨q, hq, hqv⟩ := (hMmem _).mp hm
        exact (hTCons' q hq p hp.1).1 hqv⟩
    else
      ⟨v, Finset.mem_compl.mpr hv⟩
  let c : Fin n → Fin L.card := fun v => L.equivFin (leader v)
  refine ⟨hwf, L.card, hLcard ▸ hCard, c, fun j u hu v hv huv => ?_⟩
  change c u = j at hu
  change c v = j at hv
  have hlead : (leader u).val = (leader v).val :=
    congrArg Subtype.val (L.equivFin.injective (hu.trans hv.symm))
  have hadj : (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es := by
    by_cases hMu : u ∈ M <;> by_cases hMv : v ∈ M
    · simp only [leader, hMu, hMv, dite_true] at hlead
      set pu := Classical.choose ((hMmem u).mp hMu)
      have hpu := Classical.choose_spec ((hMmem u).mp hMu)
      set pv := Classical.choose ((hMmem v).mp hMv)
      have hpv := Classical.choose_spec ((hMmem v).mp hMv)
      have h2 : pu.2 = pv.2 := congrArg Fin.val hlead
      have h1 : pu.1 ≠ pv.1 := fun h => huv (Fin.ext (hpu.2 ▸ hpv.2 ▸ h))
      have hres := (hTCons' pu hpu.1 pv hpv.1).2 h2 h1
      rwa [hpu.2, hpv.2] at hres
    · simp only [leader, hMu, hMv, dite_true, dite_false] at hlead
      set pu := Classical.choose ((hMmem u).mp hMu)
      have hpu := Classical.choose_spec ((hMmem u).mp hMu)
      have h2 : pu.2 = v.val := congrArg Fin.val hlead
      have hres := (hTValid pu hpu.1).2.2.2
      rwa [hpu.2, h2] at hres
    · simp only [leader, hMu, hMv, dite_true, dite_false] at hlead
      set pv := Classical.choose ((hMmem v).mp hMv)
      have hpv := Classical.choose_spec ((hMmem v).mp hMv)
      have h2 : pv.2 = u.val := (congrArg Fin.val hlead).symm
      have hres := (hTValid pv hpv.1).2.2.2
      rw [hpv.2, h2] at hres
      exact hres.symm
    · simp only [leader, hMu, hMv, dite_false] at hlead
      exact absurd hlead huv
  exact ⟨huv, hadj⟩

private theorem filterMap_fst_sublist (l : List ℕ) (f : ℕ → Option ℕ) :
    ((l.filterMap fun u => (f u).map (u, ·)).map Prod.fst).Sublist l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    cases hf : f u with
    | none => simpa [List.filterMap_cons, hf] using ih.cons u
    | some r => simpa [List.filterMap_cons, hf] using ih.cons_cons u

/-- **Completeness.** A well-formed feasible instance has a passing certificate of length at most
`2 |es|` whose entries are below `n`. -/
private theorem check_complete {i : PartitionIntoCliquesInstance} (hw : WellFormed i)
    (hf : PartitionIntoCliquesFeasible i) :
    ∃ T : Certificate, T.length ≤ 2 * i.2.1.length ∧ (∀ p ∈ T, p.1 < i.1 ∧ p.2 < i.1) ∧
      check i T = true := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨⟨hnd, he⟩, hKpos, hKn⟩ := hw
  obtain ⟨k, hk, c, hc⟩ := hf
  dsimp only at hnd he hKpos hKn hk c hc ⊢
  let repOf : (j : Fin k) → (∃ u : Fin n, c u = j) → Fin n := fun _ h => Classical.choose h
  let rep : Fin n → Fin n := fun v => repOf (c v) ⟨v, rfl⟩
  have hrep_c : ∀ v : Fin n, c (rep v) = c v := fun v =>
    Classical.choose_spec (⟨v, rfl⟩ : ∃ u : Fin n, c u = c v)
  have hrep_eq : ∀ {u v : Fin n}, c u = c v → rep u = rep v := by
    intro u v h
    simp only [rep, h]
  have hrep_idem : ∀ v : Fin n, rep (rep v) = rep v := fun v => hrep_eq (hrep_c v)
  let verts : List ℕ := (es.flatMap fun e => [e.1, e.2]).dedup
  let f : ℕ → Option ℕ := fun u =>
    if h : u < n then
      let v : Fin n := ⟨u, h⟩
      if v = rep v then none else some (rep v).val
    else none
  let T : Certificate := verts.filterMap fun u => (f u).map (u, ·)
  have hsub : (T.map Prod.fst).Sublist verts := filterMap_fst_sublist verts f
  have hTlen : T.length ≤ 2 * es.length := by
    have h1 : T.length ≤ verts.length := by
      simpa [List.length_map] using hsub.length_le
    have h2 : verts.length ≤ (es.flatMap fun e => [e.1, e.2]).length :=
      (List.dedup_sublist _).length_le
    have h3 : ∀ l : List (ℕ × ℕ), (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    have := h3 es
    omega
  have hFstNodup : (T.map Prod.fst).Nodup := (List.nodup_dedup _).sublist hsub
  have hmemT : ∀ p : ℕ × ℕ, p ∈ T ↔ ∃ v : Fin n, v ≠ rep v ∧ p = (v.val, (rep v).val) := by
    intro p
    constructor
    · intro hp
      simp only [T, List.mem_filterMap, Option.map_eq_some_iff] at hp
      obtain ⟨u, -, r, hfu, rfl⟩ := hp
      simp only [f] at hfu
      split_ifs at hfu with hlt heq
      cases hfu
      exact ⟨⟨u, hlt⟩, heq, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hadj : (Graph (n, es, K)).Adj v (rep v) :=
        hc (c v) rfl (hrep_c v) hv
      have hedge : (v.val, (rep v).val) ∈ es ∨ ((rep v).val, v.val) ∈ es := hadj.2
      have hvVerts : v.val ∈ verts := by
        rw [List.mem_dedup, List.mem_flatMap]
        rcases hedge with h | h
        · exact ⟨(v.val, (rep v).val), h, by simp⟩
        · exact ⟨((rep v).val, v.val), h, by simp⟩
      simp only [T, List.mem_filterMap, Option.map_eq_some_iff]
      refine ⟨v.val, hvVerts, (rep v).val, ?_, rfl⟩
      simp only [f, v.isLt, dite_true, Fin.eta, hv, ite_false]
  have hTbounds : ∀ p ∈ T, p.1 < n ∧ p.2 < n := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := (hmemT p).mp hp
    exact ⟨v.isLt, (rep v).isLt⟩
  let mlist : List (Fin n) := T.attach.map fun p => ⟨p.1.1, (hTbounds p.1 p.2).1⟩
  have hmnd : mlist.Nodup := by
    have hmMap : mlist.map Fin.val = T.map Prod.fst := by
      simp only [mlist, List.map_map, Function.comp_def, List.attach_map_val]
    exact List.Nodup.of_map Fin.val (hmMap ▸ hFstNodup)
  let M : Finset (Fin n) := Finset.univ.filter fun v => v ≠ rep v
  have hMeq : mlist.toFinset = M := by
    ext v
    simp only [mlist, M, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, Finset.mem_filter, Finset.mem_univ, Fin.ext_iff, hmemT]
    constructor
    · rintro ⟨p, ⟨u, hu, rfl⟩, huv⟩
      have heq : u = v := Fin.ext huv
      exact heq ▸ hu
    · intro hv
      exact ⟨(v.val, (rep v).val), ⟨v, hv, rfl⟩, rfl⟩
  have hMcard : M.card = T.length := by
    rw [← hMeq, List.toFinset_card_of_nodup hmnd]
    simp [mlist]
  have hLle : Mᶜ.card ≤ k := by
    have hinj : Set.InjOn c (Mᶜ : Finset (Fin n)) := by
      intro u hu v hv hcu
      simp only [Finset.mem_coe, Finset.mem_compl, M, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] at hu hv
      rw [hu, hv, hrep_eq hcu]
    calc
      Mᶜ.card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _) hinj
      _ = k := Fintype.card_fin k
  have hCard : n - T.length ≤ K := by
    have hLcard : Mᶜ.card = n - T.length := by
      rw [Finset.card_compl, Fintype.card_fin, hMcard]
    omega
  refine ⟨T, hTlen, hTbounds, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allPairsBool_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, fun e hmem => ?_⟩, ?_⟩, fun p hp => ?_⟩, ?_⟩, fun p hp q hq => ?_⟩,
    hCard⟩
  · obtain ⟨h1, h2, hne, -⟩ := he e hmem
    simp [edgeOk, h1, h2, hne]
  · refine hnd.imp_of_mem fun {e₁ e₂} h₁ h₂ hne => ?_
    rw [edgePairOk_eq_true]
    exact ⟨hne, fun hrev => (he e₁ h₁).2.2.2 (hrev ▸ h₂)⟩
  · obtain ⟨v, hv, rfl⟩ := (hmemT p).mp hp
    have hadj : (Graph (n, es, K)).Adj v (rep v) := hc (c v) rfl (hrep_c v) hv
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, hasEdge_eq_true]
    exact ⟨⟨⟨v.isLt, (rep v).isLt⟩, fun h => hv (Fin.ext h)⟩, hadj.2⟩
  · rw [List.Nodup, List.pairwise_map] at hFstNodup
    exact hFstNodup.imp fun h => by simp [h]
  · obtain ⟨u, hu, rfl⟩ := (hmemT p).mp hp
    obtain ⟨v, hv, rfl⟩ := (hmemT q).mp hq
    simp only [pairConsistent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, hasEdge_eq_true]
    refine ⟨fun h => hu ?_, ?_⟩
    · have hueq : u = rep v := Fin.ext h
      rw [hueq, hrep_idem]
    · by_cases hrep : (rep u).val = (rep v).val
      · by_cases huv : u.val = v.val
        · exact Or.inl (Or.inr huv)
        · right
          have hru : rep u = rep v := Fin.ext hrep
          have hcu : c u = c v := by rw [← hrep_c u, hru, hrep_c v]
          have hadj : (Graph (n, es, K)).Adj u v :=
            hc (c v) hcu rfl fun h => huv (congrArg Fin.val h)
          exact hadj.2
      · exact Or.inl (Or.inl hrep)

/-! ### Pairwise checks and frame-count subtraction on raw bit strings -/

/-- Pairwise check over the frames of a raw bit string. -/
private def allPairsF (P : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => allPairsBool P bs
  | none => false

private def stepP (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let xs := afterFrame s
  delimit [v && (xs.isEmpty || allF P (firstFrame xs) (afterFrame xs))] ++ afterFrame xs

private theorem stepP_iterate (P : List Bool → List Bool → Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool), bs.length ≤ k →
      (stepP P)^[k] (delimit [v] ++ (bs.map delimit).flatten) =
        delimit [v && allPairsBool P bs] ++ [] := by
  intro k
  induction k with
  | zero =>
    intro bs v h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [allPairsBool]
  | succ k ih =>
    intro bs v h
    cases bs with
    | nil =>
      have hfix : stepP P (delimit [v] ++ []) = delimit [v] ++ [] := by
        simp only [stepP, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
          List.isEmpty_nil, Bool.true_or, Bool.and_true, afterFrame_nil]
      simpa [allPairsBool] using Function.iterate_fixed hfix (k + 1)
    | cons b bs =>
      rw [Function.iterate_succ_apply]
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hall : allF P b (bs.map delimit).flatten = bs.all (P b) := by
        simp [allF, undelimitBlocks_flatten_delimit]
      have hs : stepP P (delimit [v] ++ ((b :: bs).map delimit).flatten) =
          delimit [v && bs.all (P b)] ++ (bs.map delimit).flatten := by
        simp [stepP, hne, hall]
      rw [hs, ih bs (v && bs.all (P b)) (by simp at h; omega)]
      simp [allPairsBool, Bool.and_assoc]

private theorem polyAllPairsF {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => allPairsF P (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime (stepP P) := by
    have hv : IsPolyTime fun s => (firstFrame s).headD false := polyHead hF
    have hok := combine Bool.and hv
      (combine Bool.or (hA.comp polyIsEmpty) (polyAllF hP (hA.comp hF) (hA.comp hA)))
    exact polyPack (hok.comp isPolyTime_singleton) (hA.comp hA)
  have hiter := IsPolyTime.iterate hstep 9 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_afterFrame_le t
    have h₂ := length_afterFrame_le (afterFrame t)
    simp only [stepP, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega)
  have hinit : IsPolyTime fun s => delimit [true] ++ xs s := polyPack (polyConst [true]) hxs
  have h := combine Bool.and
    (hxs.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyUndelimitBlocksIsSome)
    ((hinit.comp hiter).comp (polyHead hF))
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (xs s) with
  | none => simp [allPairsF, hx]
  | some bs =>
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen : bs.length ≤ (bitEncode (delimit [true] ++ xs s)).length + 1 := by
      have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    simp only [allPairsF, hx, Option.isSome_some, Bool.true_and]
    rw [ex, stepP_iterate P _ bs true (by rw [← ex]; exact hlen)]
    simp only [firstFrame_delimit, Bool.true_and, List.headD_cons]

private theorem allPairsF_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → α → Bool} {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b₁ b₂ a₁ a₂, bitDecode (α := α) b₁ = some a₁ → bitDecode (α := α) b₂ = some a₂ →
      P b₁ b₂ = Q a₁ a₂) :
    allPairsF P x = allPairsBool Q as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allPairsF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | @cons b a bs as hba hrest ih =>
    simp only [allPairsBool, ih]
    congr 1
    clear ih
    induction hrest with
    | nil => rfl
    | cons hba' _ ih' => simp [hPQ _ _ _ _ hba hba', ih']

/-- Subtract the number of frames in `xs` from the binary natural decoded from `d`. -/
private def subFrames (d xs : List Bool) : List Bool :=
  match undelimitBlocks xs with
  | some bs => encodeNat (decodeNat d - bs.length)
  | none => []

private def stepSub (s : List Bool) : List Bool :=
  let d := firstFrame s
  let xs := afterFrame s
  delimit (if xs.isEmpty then d else Cslib.Complexity.Karp.CspVerify.decBits d) ++ afterFrame xs

private theorem stepSub_iterate : ∀ (k n : ℕ) (bs : List (List Bool)), bs.length ≤ k →
    stepSub^[k] (delimit (encodeNat n) ++ (bs.map delimit).flatten) =
      delimit (encodeNat (n - bs.length)) ++ [] := by
  intro k
  induction k with
  | zero =>
    intro n bs h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp
  | succ k ih =>
    intro n bs h
    cases bs with
    | nil =>
      have hfix : stepSub (delimit (encodeNat n) ++ []) = delimit (encodeNat n) ++ [] := by
        simp only [stepSub, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true,
          afterFrame_nil]
      simpa using Function.iterate_fixed hfix (k + 1)
    | cons b bs =>
      rw [Function.iterate_succ_apply]
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hdec : Cslib.Complexity.Karp.CspVerify.decBits (encodeNat n) = encodeNat (n - 1) := by
        cases n with
        | zero => rfl
        | succ m => exact Cslib.Complexity.Karp.CspVerify.decBits_encodeNat m
      have hs : stepSub (delimit (encodeNat n) ++ ((b :: bs).map delimit).flatten) =
          delimit (encodeNat (n - 1)) ++ (bs.map delimit).flatten := by
        simp [stepSub, hne, hdec]
      rw [hs, ih (n - 1) bs (by simp at h; omega)]
      simp [Nat.sub_sub, Nat.add_comm]

private theorem polySubFrames {d xs : List Bool → List Bool} (hd : IsPolyTime d)
    (hxs : IsPolyTime xs) : IsPolyTime fun s => subFrames (d s) (xs s) := by
  have hdecPoly : IsPolyTime Cslib.Complexity.Karp.CspVerify.decBits := by
    let decStep : Fin 3 → Bool → Fin 3 × List Bool
      | 0, false => (0, [true])
      | 0, true => (1, [])
      | 1, b => (2, [false, b])
      | 2, b => (2, [b])
    have hscan : Cslib.Complexity.PolynomialEncoding.StreamScan.scan decStep (fun _ => []) 0 =
        Cslib.Complexity.Karp.CspVerify.decBits := by
      have h₂ (l : List Bool) :
          Cslib.Complexity.PolynomialEncoding.StreamScan.scan decStep (fun _ => []) 2 l = l := by
        induction l with
        | nil => rfl
        | cons b l ih => simp [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, decStep, ih]
      have h₁ (l : List Bool) :
          Cslib.Complexity.PolynomialEncoding.StreamScan.scan decStep (fun _ => []) 1 l =
            if l = [] then [] else false :: l := by
        cases l with
        | nil => rfl
        | cons b l => simp [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, decStep, h₂]
      funext l
      induction l with
      | nil => rfl
      | cons b l ih =>
        cases b <;>
          simp [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, decStep,
            Cslib.Complexity.Karp.CspVerify.decBits, ih, h₁]
    have h := Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan decStep (fun _ => []) 0
    rwa [hscan] at h
  have hdecLen :
      ∀ l : List Bool, (Cslib.Complexity.Karp.CspVerify.decBits l).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp [Cslib.Complexity.Karp.CspVerify.decBits]
    | cons b l ih =>
      cases b
      · simp [Cslib.Complexity.Karp.CspVerify.decBits]; omega
      · by_cases h : l = [] <;> simp [Cslib.Complexity.Karp.CspVerify.decBits, h]
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime stepSub :=
    polyPack (polyIte (hA.comp polyIsEmpty) hF (hF.comp hdecPoly)) (hA.comp hA)
  have hiter := IsPolyTime.iterate hstep 3 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames t
    have h₂ := hdecLen (firstFrame t)
    have h₃ := length_afterFrame_le (afterFrame t)
    simp only [stepSub, List.length_append, length_delimit]
    split <;> omega)
  have hinit := polyPack
    (hd.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) hxs
  have h := polyIte
    (hxs.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyUndelimitBlocksIsSome)
    ((hinit.comp hiter).comp hF) (polyConst [])
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (xs s) with
  | none => simp [subFrames, hx]
  | some bs =>
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen : bs.length ≤
        (bitEncode
          (delimit (Cslib.Complexity.FramedCNF.normalizeNat (d s)) ++ xs s)).length + 1 := by
      have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit]
      omega
    simp only [subFrames, hx, Option.isSome_some, ite_true]
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ex,
      stepSub_iterate _ _ bs (by
        rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ← ex]; exact hlen)]
    simp only [firstFrame_delimit]

private theorem subFrames_decode {α : Type} [BitstringEncoding α] {d x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    decodeNat (subFrames d x) = decodeNat d - as.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [subFrames, hb, decode_encodeNat,
    Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm]

/-! ### The check on raw bit strings -/

/-- Whether raw pair `e` matches raw pair `uv` in either direction. -/
private def edgeMatchesRaw (uv e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

/-- Whether raw edge list `E` contains an undirected edge between `u` and `v`. -/
private def hasEdgeRaw (E u v : List Bool) : Bool :=
  anyF edgeMatchesRaw (delimit u ++ v) E

/-- Raw check of `edgeOk` on `delimit N ++ e`. -/
private def edgeOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (afterFrame e) < decodeNat N) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

/-- Raw check of `edgePairOk` on two raw edge payloads `e₁` and `e₂`. -/
private def edgePairOkRaw (e₁ e₂ : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame e₁) = decodeNat (firstFrame e₂)) &&
      decide (decodeNat (afterFrame e₁) = decodeNat (afterFrame e₂))) &&
    !(decide (decodeNat (afterFrame e₁) = decodeNat (firstFrame e₂)) &&
      decide (decodeNat (firstFrame e₁) = decodeNat (afterFrame e₂)))

/-- Raw check of `entryOk` on `delimit (delimit N ++ E) ++ p`. -/
private def entryOkRaw (c p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame p) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    hasEdgeRaw (afterFrame c) (firstFrame p) (afterFrame p)

/-- Raw check of `pairConsistent` on `delimit (delimit E ++ p) ++ q`. -/
private def pairConsistentRaw (c q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame q)) &&
    (!decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame q)) ||
      decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame q)) ||
      hasEdgeRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame q))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  !K.isEmpty && !decide (decodeNat N < decodeNat K) &&
    allF edgeOkRaw N E && allPairsF edgePairOkRaw E &&
    allF entryOkRaw (delimit N ++ E) w &&
    allPairsF (fun p q => !decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))) w &&
    allF (fun c p => allF pairConsistentRaw (delimit (firstFrame c) ++ p) (afterFrame c))
      (delimit E ++ w) w &&
    !decide (decodeNat K < decodeNat (subFrames N w))

/-- **The verifier.** The instance and certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem hasEdgeRaw_eq (E u v : List Bool) {es : List (ℕ × ℕ)}
    (hE : bitDecode E = some es) :
    hasEdgeRaw E u v = hasEdge es (decodeNat u) (decodeNat v) := by
  simp only [hasEdgeRaw, hasEdge]
  refine anyF_decode hE fun e p he => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [edgeMatchesRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂]

private theorem edgeOkRaw_eq (N e : List Bool) {p : ℕ × ℕ} (he : bitDecode e = some p) :
    edgeOkRaw N e = edgeOk (decodeNat N) p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [edgeOkRaw, edgeOk, Option.some.inj h₁, Option.some.inj h₂]

private theorem edgePairOkRaw_eq {e₁ e₂ : List Bool} {p₁ p₂ : ℕ × ℕ}
    (h₁ : bitDecode e₁ = some p₁) (h₂ : bitDecode e₂ = some p₂) :
    edgePairOkRaw e₁ e₂ = edgePairOk p₁ p₂ := by
  obtain ⟨h₁a, h₁b⟩ := decode_pair_fields h₁
  obtain ⟨h₂a, h₂b⟩ := decode_pair_fields h₂
  simp only [edgePairOkRaw, edgePairOk, Option.some.inj h₁a, Option.some.inj h₁b,
    Option.some.inj h₂a, Option.some.inj h₂b]

private theorem entryOkRaw_eq (N E p : List Bool) {es : List (ℕ × ℕ)} {q : ℕ × ℕ}
    (hE : bitDecode E = some es) (hp : bitDecode p = some q) :
    entryOkRaw (delimit N ++ E) p = entryOk (decodeNat N) es q := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  simp only [entryOkRaw, firstFrame_delimit, afterFrame_delimit, entryOk, hasEdgeRaw_eq E _ _ hE,
    Option.some.inj h₁, Option.some.inj h₂]

private theorem pairConsistentRaw_eq (E p q : List Bool) {es : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hE : bitDecode E = some es) (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    pairConsistentRaw (delimit E ++ p) q = pairConsistent es a b := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [pairConsistentRaw, firstFrame_delimit, afterFrame_delimit, pairConsistent,
    hasEdgeRaw_eq E _ _ hE, Option.some.inj hp₁, Option.some.inj hp₂, Option.some.inj hq₁,
    Option.some.inj hq₂]

/-- On a decoded instance and certificate, the raw check equals `check`. -/
private theorem checkRaw_eq {x w : List Bool} {i : PartitionIntoCliquesInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [allF_decode hE (fun e p he => edgeOkRaw_eq _ e he),
    allPairsF_decode hE (fun _ _ _ _ h₁ h₂ => edgePairOkRaw_eq h₁ h₂),
    allF_decode hw (fun p q hp => entryOkRaw_eq _ _ p hE hp),
    allPairsF_decode (Q := fun p q => !decide (p.1 = q.1)) hw (fun b₁ b₂ a₁ a₂ h₁ h₂ => by
      obtain ⟨h₁a, -⟩ := decode_pair_fields h₁
      obtain ⟨h₂a, -⟩ := decode_pair_fields h₂
      simp only [Option.some.inj h₁a, Option.some.inj h₂a]),
    allF_decode hw (fun p a hp => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      exact allF_decode hw (fun q b hq => pairConsistentRaw_eq _ p q hE hp hq)),
    subFrames_decode hw, en, eK]
  have hKpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [← eK, Bool.eq_iff_iff]
    cases h : afterFrame (afterFrame x) with
    | nil => simp [decodeNat_eq_zero_iff]
    | cons b bs =>
      have hne : decodeNat (b :: bs) ≠ 0 := by simp [decodeNat_eq_zero_iff]
      simp [Nat.pos_iff_ne_zero, hne]
  have hKle : (!decide (n < K)) = decide (K ≤ n) := by
    rw [Bool.eq_iff_iff]; simp
  have hSub : (!decide (K < n - T.length)) = decide (n - T.length ≤ K) := by
    rw [Bool.eq_iff_iff]; simp
  rw [hKpos, hKle, hSub]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdgeMatch : IsPolyTime fun s => edgeMatchesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hEdgeOk : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hEdgePair : IsPolyTime fun s => edgePairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNotB (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
        (polyNatEq (hF.comp hA) (hA.comp hA))))
      (polyNotB (combine Bool.and (polyNatEq (hF.comp hA) (hA.comp hF))
        (polyNatEq (hF.comp hF) (hA.comp hA))))
  have hEntryOk : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF))
          (polyNatLt (hA.comp hA) (hF.comp hF)))
        (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyAnyF hEdgeMatch (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hA))
  have hPairCons : IsPolyTime fun s => pairConsistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNotB (polyNatEq ((hF.comp hA).comp hF) (hA.comp hA)))
      (combine Bool.or
        (combine Bool.or
          (polyNotB (polyNatEq ((hF.comp hA).comp hA) (hA.comp hA)))
          (polyNatEq ((hF.comp hA).comp hF) (hA.comp hF)))
        (polyAnyF hEdgeMatch (polyPack ((hF.comp hA).comp hF) (hA.comp hF)) (hF.comp hF)))
  have hPairRow : IsPolyTime fun s =>
      allF pairConsistentRaw (delimit (firstFrame (firstFrame s)) ++ afterFrame s)
        (afterFrame (firstFrame s)) :=
    polyAllF hPairCons (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hFstNe : IsPolyTime fun s =>
      !decide (decodeNat (firstFrame (firstFrame s)) = decodeNat (firstFrame (afterFrame s))) :=
    polyNotB (polyNatEq (hF.comp hF) (hA.comp hF))
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (polyNotB (hK.comp polyIsEmpty)) (polyNotB (polyNatLt hN hK)))
              (polyAllF hEdgeOk hN hE))
            (polyAllPairsF hEdgePair hE))
          (polyAllF hEntryOk (polyPack hN hE) hW))
        (polyAllPairsF hFstNe hW))
      (polyAllF (P := fun c p => allF pairConsistentRaw (delimit (firstFrame c) ++ p)
        (afterFrame c)) hPairRow (polyPack hE hW) hW))
    (polyNotB (polyNatLt hK (polySubFrames hN hW)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_pairs_le (T : Certificate) (m : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ m ∧ p.2.size ≤ m) :
    (bitEncode T).length ≤ T.length * (6 * m + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** A certificate of length at most `2 |es|` with entries below `n`
has bit length at most `18 (|x| + 1)²` on an encoding `x` of `(n, es, K)`. -/
private theorem length_certificate_le_of_decode {x : List Bool}
    {i : PartitionIntoCliquesInstance} (hx : bitDecode x = some i) {T : Certificate}
    (hlen : T.length ≤ 2 * i.2.1.length) (hbounds : ∀ p ∈ T, p.1 < i.1 ∧ p.2 < i.1) :
    (bitEncode T).length ≤ 18 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, K⟩ := i
  dsimp only at hlen hbounds
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  have hElen : es.length ≤ Ep.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hTlen : T.length ≤ 2 * Ep.length := by omega
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hsize : ∀ p ∈ T, p.1.size ≤ n.size ∧ p.2.size ≤ n.size := fun p hp =>
    ⟨Nat.size_le_size (hbounds p hp).1.le, Nat.size_le_size (hbounds p hp).2.le⟩
  have hl := length_encode_pairs_le T n.size hsize
  have h₁ : T.length * (6 * n.size + 3) ≤ 2 * Ep.length * (6 * (Np.length + 1) + 3) :=
    Nat.mul_le_mul hTlen (by omega)
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length)
  have h₂ : 2 * Ep.length * (6 * (Np.length + 1) + 3) ≤ X * (9 * (X + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **PARTITION INTO CLIQUES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoCliques_mem_NP :
    partitionIntoCliquesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 18 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none =>
    simp [partitionIntoCliquesDec, hx, verify]
  | some i =>
    simp only [partitionIntoCliquesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hlen, hbounds, hok⟩ := check_complete hw hf
      refine ⟨bitEncode T, ?_, ?_⟩
      · simpa using length_certificate_le_of_decode hx hlen hbounds
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode T), hok]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
