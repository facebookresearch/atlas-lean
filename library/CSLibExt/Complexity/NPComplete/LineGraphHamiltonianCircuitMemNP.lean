/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import Mathlib.Order.Sym2

/-!
# HAMILTONIAN CIRCUIT on line graphs belongs to NP

This module proves `lineGraphHamiltonianCircuit_mem_NP`: HAMILTONIAN CIRCUIT restricted to line
graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (natEqRaw arcEqRaw nodupRaw nodupRaw_pair polyNodupRaw)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

private abbrev Inst := HamiltonianCycleUndirectedInstance

/-! ### Labels exhibiting a line graph -/

-- A vertex is labelled `(a, b)` with `a < b`: the endpoints of the edge of a root graph that it
-- stands for. Two vertices are adjacent exactly when their labels share an entry.

-- The labels `l` and `m` share an entry.
private abbrev Meet (l m : ℕ × ℕ) : Prop := l.1 = m.1 ∨ l.1 = m.2 ∨ l.2 = m.1 ∨ l.2 = m.2

-- The labels `L` of the vertices exhibit the graph of `i` as a line graph.
private def Rooted (i : Inst) (L : List (ℕ × ℕ)) : Prop :=
  L.length = i.1 ∧ (∀ l ∈ L, l.1 < l.2) ∧ L.Nodup ∧
    (∀ e ∈ i.2, Meet (L.getD e.1 (0, 0)) (L.getD e.2 (0, 0))) ∧
    ∀ l ∈ L, ∀ m ∈ L, l ≠ m → Meet l m →
      ∃ e ∈ i.2, (L.getD e.1 (0, 0) = l ∧ L.getD e.2 (0, 0) = m) ∨
        (L.getD e.1 (0, 0) = m ∧ L.getD e.2 (0, 0) = l)

private theorem isLineGraph_of_rooted {i : Inst} {L : List (ℕ × ℕ)}
    (hw : HamiltonianCycleUndirected.WellFormed i) (h : Rooted i L) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i) := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hlen, hord, hnd, hedge, hlink⟩ := h
  change L.length = n at hlen
  -- The label of a vertex.
  let lab : Fin n → ℕ × ℕ := fun v => L[v.1]'(by rw [hlen]; exact v.2)
  have hget (v : ℕ) (hv : v < n) : L.getD v (0, 0) = lab ⟨v, hv⟩ := List.getD_eq_getElem _ _ _
  have hmem (v : Fin n) : lab v ∈ L := List.getElem_mem _
  have hinj : Function.Injective lab := fun u v huv => Fin.ext ((hnd.getElem_inj_iff).mp huv)
  have hadj (u v : Fin n) : (Graph (n, es)).Adj u v ↔ u ≠ v ∧ Meet (lab u) (lab v) := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨huv, he | he⟩
      · exact ⟨huv, by simpa only [hget _ u.2, hget _ v.2] using hedge _ he⟩
      · have hm := hedge _ he
        simp only [hget _ u.2, hget _ v.2] at hm
        refine ⟨huv, ?_⟩
        rcases hm with h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inr h.symm))
    · rintro ⟨huv, hm⟩
      obtain ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hlink _ (hmem u) _ (hmem v) (hinj.ne huv) hm <;>
        obtain ⟨b₁, b₂, -, -⟩ := hw.2.2 e he <;>
        rw [hget _ b₁] at h₁ <;> rw [hget _ b₂] at h₂ <;>
        refine ⟨huv, ?_⟩
      · left
        rw [← congrArg Fin.val (hinj h₁), ← congrArg Fin.val (hinj h₂)]
        exact he
      · right
        rw [← congrArg Fin.val (hinj h₁), ← congrArg Fin.val (hinj h₂)]
        exact he
  -- The root graph has the labels as its edges.
  set k := (L.map Prod.snd).sum + 1 with hk
  have hlt (l : ℕ × ℕ) (hl : l ∈ L) : l.1 < k ∧ l.2 < k := by
    have : l.2 ≤ (L.map Prod.snd).sum := List.le_sum_of_mem (List.mem_map_of_mem hl)
    have := hord l hl
    omega
  let H : SimpleGraph (Fin k) := SimpleGraph.fromRel fun a b => ((a : ℕ), (b : ℕ)) ∈ L
  let φ : Fin n → H.edgeSet := fun v =>
    ⟨s(⟨(lab v).1, (hlt _ (hmem v)).1⟩, ⟨(lab v).2, (hlt _ (hmem v)).2⟩), by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      exact ⟨fun e => (hord _ (hmem v)).ne (congrArg Fin.val e), Or.inl (hmem v)⟩⟩
  have hφ : Function.Injective φ := by
    intro u v huv
    have h := congrArg Subtype.val huv
    simp only [φ, Sym2.eq_iff, Fin.mk.injEq] at h
    apply hinj
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · have := hord _ (hmem u)
      have := hord _ (hmem v)
      omega
  have hsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      obtain ⟨-, hab | hba⟩ := he
      · obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hab
        exact ⟨⟨j, hlen ▸ hj⟩, Subtype.ext (Sym2.eq_iff.mpr
          (Or.inl ⟨Fin.ext (congrArg Prod.fst hjl), Fin.ext (congrArg Prod.snd hjl)⟩))⟩
      · obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hba
        exact ⟨⟨j, hlen ▸ hj⟩, Subtype.ext (Sym2.eq_iff.mpr
          (Or.inr ⟨Fin.ext (congrArg Prod.fst hjl), Fin.ext (congrArg Prod.snd hjl)⟩))⟩
  have hline (u v : Fin n) : H.lineGraph.Adj (φ u) (φ v) ↔ u ≠ v ∧ Meet (lab u) (lab v) := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine and_congr hφ.ne_iff ?_
    simp only [φ, Sym2.mem_iff]
    constructor
    · rintro ⟨x, hx | hx, hy | hy⟩ <;> rw [hx] at hy <;> simp only [Fin.mk.injEq] at hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr hy))
    · rintro (h | h | h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (Fin.ext h)⟩
      · exact ⟨_, Or.inl rfl, Or.inr (Fin.ext h)⟩
      · exact ⟨_, Or.inr rfl, Or.inl (Fin.ext h)⟩
      · exact ⟨_, Or.inr rfl, Or.inr (Fin.ext h)⟩
  refine ⟨k, H, ⟨{ toEquiv := Equiv.ofBijective φ ⟨hφ, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
  intro u v
  rw [hadj]
  exact hline u v

private theorem rooted_of_isLineGraph {i : Inst} (hw : HamiltonianCycleUndirected.WellFormed i)
    (h : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i)) :
    ∃ L : List (ℕ × ℕ), Rooted i L ∧ ∀ l ∈ L, l.2 < 2 * i.1 := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨k, H, ⟨φ⟩⟩ := h
  -- The root edge of a vertex has a smaller and a larger endpoint, and no other member.
  have hd (v : Fin n) :
      (φ v).1.inf < (φ v).1.sup ∧ ∀ x, x ∈ (φ v).1 ↔ x = (φ v).1.inf ∨ x = (φ v).1.sup := by
    have he : s((φ v).1.inf, (φ v).1.sup) = (φ v).1 := Sym2.sortEquiv.symm_apply_apply _
    refine ⟨(Sym2.inf_le_sup _).lt_of_ne fun h => H.not_isDiag_of_mem_edgeSet (φ v).2
      (he ▸ Sym2.mk_isDiag_iff.mpr h), fun x => ?_⟩
    have hx := Sym2.mem_iff (a := x) (b := (φ v).1.inf) (c := (φ v).1.sup)
    rwa [he] at hx
  -- Rank the endpoints in use among themselves, so that the labels stay below `2 n`.
  set S : Finset (Fin k) := Finset.univ.biUnion fun v : Fin n => {(φ v).1.inf, (φ v).1.sup}
    with hS
  have hinf (v : Fin n) : (φ v).1.inf ∈ S :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simp⟩
  have hsup (v : Fin n) : (φ v).1.sup ∈ S :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simp⟩
  have hcard : S.card ≤ 2 * n := by
    calc S.card ≤ ∑ v : Fin n, ({(φ v).1.inf, (φ v).1.sup} : Finset (Fin k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin n, 2 :=
          Finset.sum_le_sum fun v _ => (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * n := by simp [mul_comm]
  set rank : Fin k → ℕ := fun x => (S.filter (· < x)).card with hrank
  have hmono {x y : Fin k} (hx : x ∈ S) (hxy : x < y) : rank x < rank y := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨x, by simp [hx, hxy], by simp⟩)
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  have hrinj {x y : Fin k} (hx : x ∈ S) (hy : y ∈ S) (h : rank x = rank y) : x = y := by
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd h (hmono hx hxy).ne
    · exact hxy
    · exact absurd h (hmono hy hxy).ne'
  have hrlt {x : Fin k} (hx : x ∈ S) : rank x < 2 * n :=
    (Finset.card_lt_card (Finset.filter_ssubset (p := (· < x)).mpr ⟨x, hx, lt_irrefl x⟩)).trans_le
      hcard
  let lab : Fin n → ℕ × ℕ := fun v => (rank (φ v).1.inf, rank (φ v).1.sup)
  -- Labels meet exactly when the root edges share an endpoint.
  have hmeet (u v : Fin n) :
      Meet (lab u) (lab v) ↔ ∃ x, x ∈ (φ u : Sym2 (Fin k)) ∧ x ∈ (φ v : Sym2 (Fin k)) := by
    simp only [(hd u).2, (hd v).2, lab]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (hrinj (hinf u) (hinf v) h)⟩
      · exact ⟨_, Or.inl rfl, Or.inr (hrinj (hinf u) (hsup v) h)⟩
      · exact ⟨_, Or.inr rfl, Or.inl (hrinj (hsup u) (hinf v) h)⟩
      · exact ⟨_, Or.inr rfl, Or.inr (hrinj (hsup u) (hsup v) h)⟩
    · rintro ⟨x, hx | hx, hy | hy⟩ <;> rw [hx] at hy <;> rw [hy]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hinj : Function.Injective lab := by
    intro u v huv
    simp only [lab, Prod.mk.injEq] at huv
    exact φ.injective (Subtype.ext (Sym2.inf_eq_inf_and_sup_eq_sup.mp
      ⟨hrinj (hinf u) (hinf v) huv.1, hrinj (hsup u) (hsup v) huv.2⟩))
  have hadj (u v : Fin n) : (Graph (n, es)).Adj u v ↔ u ≠ v ∧ Meet (lab u) (lab v) := by
    rw [← φ.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, φ.injective.ne_iff, hmeet]
  have hget (j : ℕ) (hj : j < n) : (List.ofFn lab).getD j (0, 0) = lab ⟨j, hj⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  refine ⟨List.ofFn lab, ⟨by simp, ?_, (List.nodup_ofFn).mpr hinj, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro _ v rfl
    exact hmono (hinf v) (hd v).1
  · intro e he
    obtain ⟨b₁, b₂, hne, -⟩ := hw.2.2 e he
    rw [hget _ b₁, hget _ b₂]
    refine ((hadj ⟨e.1, b₁⟩ ⟨e.2, b₂⟩).mp ?_).2
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro _ u rfl _ v rfl hne hm
    obtain ⟨-, he | he⟩ := (hadj u v).mpr ⟨fun h => hne (h ▸ rfl), hm⟩ <;>
      refine ⟨_, he, ?_⟩ <;> dsimp only <;> rw [hget _ u.2, hget _ v.2]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro _ v rfl
    exact hrlt (hsup v)

-- A Hamiltonian graph has no isolated vertex, so every vertex is an endpoint of a listed edge.
private theorem le_of_feasible {i : Inst} (hf : HamiltonianCycleUndirectedFeasible i) :
    i.1 ≤ 2 * i.2.length := by
  obtain ⟨n, es⟩ := i
  obtain ⟨h₃, hH⟩ := hf
  change 3 ≤ n at h₃
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, p, hp⟩ := hH (by simp only [Fintype.card_fin]; omega)
  have hcov : Finset.range n ⊆ (es.map Prod.fst ++ es.map Prod.snd).toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨u, hu⟩ := hp.connected.preconnected.exists_adj_of_nontrivial (⟨v, hv⟩ : Fin n)
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
    simp only [List.mem_toFinset, List.mem_append, List.mem_map]
    rcases hu.2 with h | h
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  have h := (Finset.card_le_card hcov).trans (List.toFinset_card_le _)
  simp only [Finset.card_range, List.length_append, List.length_map] at h
  change n ≤ 2 * es.length
  omega

/-! ### The check on raw bit strings -/

-- A raw instance is `δ(n) E` with the raw edges `E`; raw labels and raw edges are raw pairs.

-- The raw pair `l` is increasing.
private def increasingRaw (_ l : List Bool) : Bool :=
  decide (decodeNat (firstFrame l) < decodeNat (afterFrame l))

-- The raw labels `l` and `m` share an entry, compared by value.
private def meetRaw (l m : List Bool) : Bool :=
  natEqRaw (firstFrame m) (firstFrame l) || natEqRaw (afterFrame m) (firstFrame l) ||
    natEqRaw (firstFrame m) (afterFrame l) || natEqRaw (afterFrame m) (afterFrame l)

-- The labels, in the raw labels `c`, of the two endpoints of the raw edge `e` meet.
private def edgeMeetsRaw (c e : List Bool) : Bool :=
  meetRaw (frameAt (firstFrame e) c) (frameAt (afterFrame e) c)

-- In the context `δ(c) δ(l) m`, the raw edge `e` joins the vertices labelled `l` and `m` in the raw
-- labels `c`.
private def joinsRaw (k e : List Bool) : Bool :=
  let c := firstFrame k
  let l := firstFrame (afterFrame k)
  let m := afterFrame (afterFrame k)
  arcEqRaw l (frameAt (firstFrame e) c) && arcEqRaw m (frameAt (afterFrame e) c) ||
    arcEqRaw m (frameAt (firstFrame e) c) && arcEqRaw l (frameAt (afterFrame e) c)

-- In the context `δ(c) δ(E) l`, the raw label `m` equals `l`, does not meet it, or labels a vertex
-- joined by an edge of the raw edges `E` to the vertex labelled `l`.
private def pairOkRaw (k m : List Bool) : Bool :=
  let c := firstFrame k
  let l := afterFrame (afterFrame k)
  arcEqRaw l m || !meetRaw l m ||
    anyF joinsRaw (delimit c ++ (delimit l ++ m)) (firstFrame (afterFrame k))

-- In the context `δ(c) E`, every raw label of `c` passes `pairOkRaw` with the raw label `l`.
private def labelOkRaw (k l : List Bool) : Bool :=
  allF pairOkRaw (delimit (firstFrame k) ++ (delimit (afterFrame k) ++ l)) (firstFrame k)

-- The raw labels `c` exhibit the graph of the raw instance `x` as a line graph.
private def rootedRaw (x c : List Bool) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) c).isSome && frameCountEq (firstFrame x) c &&
    allF increasingRaw [] c && nodupRaw false c && allF edgeMeetsRaw c (afterFrame x) &&
    allF labelOkRaw (delimit c ++ afterFrame x) c

private theorem rootedRaw_iff {x c : List Bool} {i : Inst} {L : List (ℕ × ℕ)}
    (hx : bitDecode x = some i) (hc : bitDecode c = some L) :
    rootedRaw x c = true ↔ Rooted i L := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  -- The two entries of a raw pair.
  have pair_fields {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 := by
    obtain ⟨a₁, a₂⟩ := a
    exact ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩
  -- A lookup in the raw labels reads the decoded label at that index, `(0, 0)` past the end.
  have lookup_fields (j : List Bool) :
      decodeNat (firstFrame (frameAt j c)) = (L.getD (decodeNat j) (0, 0)).1 ∧
        decodeNat (afterFrame (frameAt j c)) = (L.getD (decodeNat j) (0, 0)).2 := by
    by_cases hj : decodeNat j < L.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact pair_fields (frameAt_decode hc hj)
    · obtain ⟨bs, hb, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hc
      have hnil : frameAt j c = [] := by
        simp only [frameAt, hb, undelimitBlocks_flatten_delimit]
        exact List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)
      rw [hnil, List.getD_eq_default _ _ (by omega)]
      exact ⟨(decodeNat_eq_zero_iff _).mpr rfl, (decodeNat_eq_zero_iff _).mpr rfl⟩
  have arcEqRaw_eq {p q : List Bool} {a b : ℕ × ℕ}
      (hp : decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2)
      (hq : decodeNat (firstFrame q) = b.1 ∧ decodeNat (afterFrame q) = b.2) :
      arcEqRaw p q = decide (b = a) := by
    rw [arcEqRaw, hp.1, hp.2, hq.1, hq.2, Bool.eq_iff_iff, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, Prod.ext_iff]
  have meetRaw_eq {p q : List Bool} {a b : ℕ × ℕ}
      (hp : decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2)
      (hq : decodeNat (firstFrame q) = b.1 ∧ decodeNat (afterFrame q) = b.2) :
      meetRaw p q = decide (Meet a b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [meetRaw, natEqRaw, hp.1, hp.2, hq.1, hq.2, Bool.or_eq_true, decide_eq_true_eq,
      or_assoc]
  have hA : allF edgeMeetsRaw c (afterFrame x) =
      es.all fun e => decide (Meet (L.getD e.1 (0, 0)) (L.getD e.2 (0, 0))) :=
    allF_decode hE fun f e hf => by
      rw [edgeMeetsRaw, meetRaw_eq (lookup_fields _) (lookup_fields _), (pair_fields hf).1,
        (pair_fields hf).2]
  have hB : allF labelOkRaw (delimit c ++ afterFrame x) c = L.all fun l => L.all fun m =>
      decide (m = l) || !decide (Meet l m) || es.any fun e =>
        decide (L.getD e.1 (0, 0) = l) && decide (L.getD e.2 (0, 0) = m) ||
          decide (L.getD e.1 (0, 0) = m) && decide (L.getD e.2 (0, 0) = l) :=
    allF_decode hc fun b l hb => by
      simp only [labelOkRaw, firstFrame_delimit, afterFrame_delimit]
      exact allF_decode hc fun b' m hb' => by
        simp only [pairOkRaw, firstFrame_delimit, afterFrame_delimit]
        rw [arcEqRaw_eq (pair_fields hb) (pair_fields hb'),
          meetRaw_eq (pair_fields hb) (pair_fields hb'), anyF_decode hE fun f e hf => by
            simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit]
            rw [arcEqRaw_eq (pair_fields hb) (lookup_fields _),
              arcEqRaw_eq (pair_fields hb') (lookup_fields _),
              arcEqRaw_eq (pair_fields hb') (lookup_fields _),
              arcEqRaw_eq (pair_fields hb) (lookup_fields _), (pair_fields hf).1,
              (pair_fields hf).2]]
  unfold rootedRaw Rooted
  rw [hc, Option.isSome_some, Bool.true_and, frameCountEq_decode hc, Option.some.inj hn,
    allF_decode (Q := fun l => decide (l.1 < l.2)) hc fun b l hb => by
      rw [increasingRaw, (pair_fields hb).1, (pair_fields hb).2],
    nodupRaw_pair hc, hA, hB]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun l _ => forall₂_congr fun m _ => ?_
  constructor
  · rintro ((h | h) | h) hne hm
    · exact absurd h.symm hne
    · exact absurd hm h
    · exact h
  · intro h
    by_cases hlm : l = m
    · exact Or.inl (Or.inl hlm.symm)
    · by_cases hmt : Meet l m
      · exact Or.inr (h hlm hmt)
      · exact Or.inl (Or.inr hmt)

/-! ### The raw check is polynomial-time -/

private theorem polyRootedRaw {X C : List Bool → List Bool} (hX : IsPolyTime X)
    (hC : IsPolyTime C) : IsPolyTime fun s => rootedRaw (X s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have pArc {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => arcEqRaw (u s) (v s) :=
    combine Bool.and (polyNatEq (hv.comp hF) (hu.comp hF)) (polyNatEq (hv.comp hA) (hu.comp hA))
  have pMeet {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => meetRaw (u s) (v s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq (hu.comp hF) (hv.comp hF))
      (polyNatEq (hu.comp hF) (hv.comp hA))) (polyNatEq (hu.comp hA) (hv.comp hF)))
      (polyNatEq (hu.comp hA) (hv.comp hA))
  have hinc : IsPolyTime fun s => increasingRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hedge : IsPolyTime fun s => edgeMeetsRaw (firstFrame s) (afterFrame s) :=
    pMeet (polyFrameAt (hA.comp hF) hF) (polyFrameAt (hA.comp hA) hF)
  have hjoin : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) := by
    have hc := hF.comp hF
    have hl := (hF.comp hA).comp hF
    have hm := (hF.comp hA).comp hA
    have h₁ := polyFrameAt (hA.comp hF) hc
    have h₂ := polyFrameAt (hA.comp hA) hc
    exact combine Bool.or (combine Bool.and (pArc hl h₁) (pArc hm h₂))
      (combine Bool.and (pArc hm h₁) (pArc hl h₂))
  have hpair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) := by
    have hl := (hF.comp hA).comp hA
    exact combine Bool.or (combine Bool.or (pArc hl hA) (polyNotB (pMeet hl hA)))
      (polyAnyF hjoin (polyPack (hF.comp hF) (polyPack hl hA)) ((hF.comp hA).comp hF))
  have hlabel : IsPolyTime fun s => labelOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hpair (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)) (hF.comp hF)
  have hdec : IsPolyTime fun s => (bitDecode (α := List (ℕ × ℕ)) (C s)).isSome :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat) C hC
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hdec (polyFrameCountEq (hX.comp hF) hC))
    (polyAllF hinc (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hC))
    (polyNodupRaw false hC)) (polyAllF hedge hC (hX.comp hA)))
    (polyAllF hlabel (polyPack hC (hX.comp hA)) hC)

/-! ### Membership in NP -/

-- A certificate `δ(w) c` pairs a certificate `w` of HAMILTONIAN CIRCUIT on claw-free graphs,
-- checked by its verifier `V` within its length bound `p`, with raw labels `c` exhibiting a line
-- graph.
private def accepts (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (x w : List Bool) :
    Bool :=
  decide ((firstFrame w).length ≤ (List.replicate (p.eval x.length) false).length) &&
    V (x, firstFrame w) && rootedRaw x (afterFrame w)

private theorem polyAccepts (p : Polynomial ℕ) {V : List Bool × List Bool → Bool}
    (hV : IsPolyTime V) {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => accepts p V (X s) (W s) :=
  combine Bool.and (combine Bool.and
    ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (hX.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize p))
      (hW.comp polyFirstFrame)).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyLengthLe)
    ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hX (hW.comp polyFirstFrame)).comp hV))
    (polyRootedRaw hX (hW.comp polyAfterFrame))

/-- **HAMILTONIAN CIRCUIT on line graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem lineGraphHamiltonianCircuit_mem_NP :
    lineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, hv⟩ := HamiltonianCircuitClawFree.hamiltonianCircuitClawFree_mem_NP
  have hacc : IsPolyTime fun q : List Bool × List Bool => accepts p V q.1 q.2 := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyAccepts p hV (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  refine ⟨Polynomial.C 2 * p + Polynomial.C 60 * (Polynomial.X + 1) ^ 2 + 1,
    fun q => accepts p V q.1 q.2, hacc, fun x => ?_⟩
  constructor
  · intro hx
    unfold lineGraphHamiltonianCircuitDec at hx
    cases hd : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
    | none => simp [hd] at hx
    | some i =>
      simp only [hd, decide_eq_true_eq] at hx
      obtain ⟨⟨hw, hl⟩, hf⟩ := hx
      -- The instance is a yes-instance of HAMILTONIAN CIRCUIT on claw-free graphs.
      obtain ⟨w, hwl, hwV⟩ := (hv x).mp (by
        simp only [HamiltonianCircuitClawFree.hamiltonianCircuitClawFreeDec, hd, decide_eq_true_eq]
        -- A line graph embeds into a claw-free line graph, so it is claw-free.
        obtain ⟨k, H, ⟨φ⟩⟩ := hl
        exact ⟨⟨hw, (SimpleGraph.isClawFree_lineGraph H).of_isIndContained ⟨φ.toEmbedding⟩⟩, hf⟩)
      obtain ⟨L, hL, hlt⟩ := rooted_of_isLineGraph hw hl
      refine ⟨delimit w ++ bitEncode L, ?_, ?_⟩
      · -- Every label is below `2 n ≤ 4 |x|`, and there are `n ≤ 2 |x|` labels.
        obtain ⟨n, es⟩ := i
        have hn : n ≤ 2 * x.length :=
          (le_of_feasible hf).trans (Nat.mul_le_mul_left 2
            (Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hd))
        have hsize (m : ℕ) : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
        have hL' := MinimumEquivalentDigraph.length_encode_list_le L (12 * x.length + 1)
          fun l hl => by
            have h₁ := hL.2.1 l hl
            have h₂ := hlt l hl
            change (delimit (bitEncode l.1) ++ bitEncode l.2).length ≤ _
            simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
            have := hsize l.1
            have := hsize l.2
            change l.2 < 2 * n at h₂
            omega
        rw [hL.1] at hL'
        change n * _ ≥ _ at hL'
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hb : n * (2 * (12 * x.length + 1) + 1) ≤ 60 * (x.length + 1) ^ 2 := by
          calc n * (2 * (12 * x.length + 1) + 1) ≤ 2 * x.length * (2 * (12 * x.length + 1) + 1) :=
                Nat.mul_le_mul_right _ hn
            _ ≤ 60 * (x.length + 1) ^ 2 := by nlinarith
        omega
      · simp only [accepts, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
          decide_eq_true_eq, List.length_replicate]
        exact ⟨⟨hwl, hwV⟩, (rootedRaw_iff hd (bitDecode_bitEncode L)).mpr hL⟩
  · rintro ⟨w, -, hw⟩
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at hw
    obtain ⟨⟨hwl, hwV⟩, hr⟩ := hw
    have hcf := (hv x).mpr ⟨firstFrame w, hwl, hwV⟩
    unfold HamiltonianCircuitClawFree.hamiltonianCircuitClawFreeDec at hcf
    cases hd : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
    | none => simp [hd] at hcf
    | some i =>
      simp only [hd, decide_eq_true_eq] at hcf
      obtain ⟨⟨hwf, -⟩, hf⟩ := hcf
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp
        (by simp only [rootedRaw, Bool.and_eq_true] at hr; exact hr.1.1.1.1.1)
      simp only [lineGraphHamiltonianCircuitDec, hd, decide_eq_true_eq]
      exact ⟨⟨hwf, isLineGraph_of_rooted hwf ((rootedRaw_iff hd hL).mp hr)⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit
