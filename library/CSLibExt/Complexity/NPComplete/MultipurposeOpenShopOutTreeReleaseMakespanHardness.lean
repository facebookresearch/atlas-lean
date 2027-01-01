/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespanDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring

/-!
# SAT reduces to `OMPM|outtree; r_i; p_ij = 1|C_max`

This module proves `satDec_polyManyOneRed_multipurposeOpenShopOutTreeReleaseMakespan`: SAT
(`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to
`multipurposeOpenShopOutTreeReleaseMakespanDec`, the MPM open shop with unit operations, release
dates, an out-tree precedence relation and a bound on the makespan.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec PrecedenceWellFormed
  completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule IsMPMOpenShopPrecedenceSchedule)
open MultipurposeFlowShopInTreeReleaseMakespan
  (MultipurposeFlowShopInTreeReleaseMakespanInstance Job Stage releaseDate ImmediateSuccessor)
open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding

private abbrev Shop := MultipurposeFlowShopInTreeReleaseMakespanInstance

/-! ### Unit operations -/

private theorem unit_disjoint {x y : ℕ} (h : x ≠ y) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  simp only [Finset.mem_Ico] at hx hy
  omega

private theorem unit_overlap {x y : ℕ}
    (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) : x ≠ y := by
  rintro rfl
  exact Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, x.lt_succ_self⟩)
    (Finset.mem_Ico.mpr ⟨le_rfl, x.lt_succ_self⟩)


/-! ### Independent sets of an edge list -/

private def Independent (n k : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧ ∀ e ∈ es, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

private theorem independent_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔ Independent n k (edgesOfBits n bits) := by
  simp_rw [← SimpleGraph.isNClique_compl, ← toGraph_map_not hb, exists_natClique_iff]
  constructor
  · rintro ⟨S, hS, hk, hadj⟩
    refine ⟨S, fun v hv => Finset.mem_range.mpr (hS v hv), hk, fun e he hboth => ?_⟩
    obtain ⟨huv, hv⟩ := edge_increasing he
    have h := hadj _ hboth.1 _ hboth.2 huv
    rw [adjBits_map_not hb huv.ne (hS _ hboth.1) hv, (mem_edges hb huv hv).mp he] at h
    exact absurd h (by decide)
  · rintro ⟨S, hS, hk, hfree⟩
    have hlt (v : ℕ) (hv : v ∈ S) : v < n := Finset.mem_range.mp (hS hv)
    refine ⟨S, hlt, hk, fun u hu v hv huv => ?_⟩
    rw [adjBits_map_not hb huv.ne (hlt u hu) (hlt v hv)]
    cases h : adjBits n bits u v
    · rfl
    · exact (hfree _ ((mem_edges hb huv (hlt v hv)).mpr h) ⟨hu, hv⟩).elim

/-! ### The construction, and its polynomial-time glue -/

-- The input carries the bitstring itself, which bounds every number in unary.
private abbrev Input := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

-- A polynomial-time map from graphs to shops that have a schedule exactly when the graph has an
-- independent set of the requested size.
private def Construction : Prop :=
  ∃ build : Input → Shop, PolyRaw build ∧ ∀ k n (bits : List Bool),
    bits.length = (pairs n).length →
      ((WellFormed (build (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2)) ∧
        MultipurposeOpenShopOutTreeReleaseMakespanFeasible
          (build (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2))) ↔
        Independent n k (edgesOfBits n bits))

/-! ### An arbitrary number of disjoint machine pools -/

namespace DisjointPools

private def pools (sizes : List ℕ) : List (List ℕ) :=
  sizes.zipIdx.map fun p => List.range' (sizes.take p.2).sum p.1

private def shop (sizes rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) : Shop :=
  (sizes.sum, pools sizes, rel, arcs, K)

private def Timetable (sizes rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) : Prop :=
  ∃ t : Fin rel.length → Fin sizes.length → ℕ, (∀ j, Function.Injective (t j)) ∧
    (∀ j s, rel.get j ≤ t j s) ∧ (∀ j s, t j s < K) ∧
    (∀ i j, Prec arcs i j → ∀ s s', t i s < t j s') ∧
    ∀ s u, (Finset.univ.filter fun j => t j s = u).card ≤ sizes.get s

private def stage (sizes : List ℕ) : Fin sizes.length ≃ Fin (pools sizes).length :=
  finCongr (by simp [pools])

private def base {sizes : List ℕ} (s : Fin sizes.length) := (sizes.take s.val).sum

private theorem mem_pool {sizes : List ℕ} (s : Fin sizes.length) (k : ℕ) :
    k ∈ (pools sizes).get (stage sizes s) ↔ base s ≤ k ∧ k < base s + sizes.get s := by
  simp [pools, stage, base, List.mem_range'_1]
  rfl

private theorem prefix_le (l : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have e := congrArg List.sum (List.take_append_drop i (l.take j))
  rw [List.sum_append, List.take_take, Nat.min_eq_left h] at e
  omega

private theorem end_eq {sizes : List ℕ} (s : Fin sizes.length) :
    base s + sizes.get s = (sizes.take (s.val + 1)).sum := by
  rw [List.take_succ_eq_append_getElem s.isLt, List.sum_append]
  simp [base]

private theorem end_le {sizes : List ℕ} (s : Fin sizes.length) :
    base s + sizes.get s ≤ sizes.sum := by
  rw [end_eq]
  simpa using prefix_le sizes (i := s.val + 1) (j := sizes.length) s.isLt

private theorem same_pool {sizes : List ℕ} {s v : Fin sizes.length} {k : ℕ}
    (hs : base s ≤ k ∧ k < base s + sizes.get s)
    (hv : base v ≤ k ∧ k < base v + sizes.get v) : s = v := by
  rw [end_eq] at hs hv
  rcases lt_trichotomy s.val v.val with h | h | h
  · exact ((hs.2.trans_le (prefix_le sizes (i := s.val + 1) (j := v.val) h)).not_ge hv.1).elim
  · exact Fin.ext h
  · exact ((hv.2.trans_le (prefix_le sizes (i := v.val + 1) (j := s.val) h)).not_ge hs.1).elim

private theorem wellFormed {sizes rel : List ℕ} {arcs : List (ℕ × ℕ)} {K : ℕ}
    (hs : sizes ≠ []) (hpos : ∀ n ∈ sizes, 0 < n) (hr : rel ≠ [])
    (hp : PrecedenceWellFormed rel.length arcs)
    (ht : ∀ j x y, ImmediateSuccessor (shop sizes rel arcs K) x j →
      ImmediateSuccessor (shop sizes rel arcs K) y j → x = y) :
    WellFormed (shop sizes rel arcs K) := by
  have first (s : Fin sizes.length) : base s ∈ (pools sizes).get (stage sizes s) :=
    (mem_pool s _).mpr ⟨le_rfl, Nat.lt_add_of_pos_right (hpos _ (sizes.get_mem s))⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hr, hp, ht⟩
  · simpa [shop, pools] using hs
  · intro M hM k hk
    obtain ⟨u, rfl⟩ := List.get_of_mem (show M ∈ pools sizes from hM)
    obtain ⟨s, rfl⟩ := (stage sizes).surjective u
    exact ((mem_pool s _).mp hk).2.trans_le (end_le s)
  · change ((pools sizes).map List.toFinset).Nodup
    rw [List.nodup_iff_injective_getElem]
    intro i j h
    let s : Fin sizes.length := ⟨i.val, by simpa [pools] using i.isLt⟩
    let v : Fin sizes.length := ⟨j.val, by simpa [pools] using j.isLt⟩
    simp only [List.getElem_map] at h
    have e : ((pools sizes).get (stage sizes s)).toFinset =
        ((pools sizes).get (stage sizes v)).toFinset := h
    have hv := List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr (first s) :
      base s ∈ ((pools sizes).get (stage sizes v)).toFinset)
    have hsv := same_pool ((mem_pool s _).mp (first s)) ((mem_pool v _).mp hv)
    exact Fin.ext (show s.val = v.val from congrArg Fin.val hsv)
  · intro M hM
    obtain ⟨u, rfl⟩ := List.get_of_mem (show M ∈ pools sizes from hM)
    obtain ⟨s, rfl⟩ := (stage sizes).surjective u
    exact List.ne_nil_of_mem (first s)

-- The target of the PARTITION membership reduction is the sum of the input list.
private theorem raw_sum : PolyRaw (fun l : List ℕ => l.sum) :=
  ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun l => by simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, encodeSS]⟩

private theorem raw_take : PolyRaw (fun p : List ℕ × ℕ => p.1.take p.2) := by
  let f (n : ℕ) (v : ℕ × ℕ) := if v.2 < n then [v.1] else []
  have h (l : List ℕ) (k n : ℕ) : (l.zipIdx k).flatMap (f (k + n)) = l.take n := by
    induction l generalizing k n with
    | nil => simp
    | cons a l ih =>
      cases n with
      | zero =>
        simp only [Nat.add_zero, List.take_zero, List.flatMap_eq_nil_iff]
        intro p hp
        simp [f, (List.le_snd_of_mem_zipIdx hp).not_gt]
      | succ n =>
        rw [show k + (n + 1) = k + 1 + n by omega, List.zipIdx_cons, List.flatMap_cons, ih]
        simp [f, show k < k + 1 + n by omega]
  have ht : PolyRaw (fun p : (List ℕ × ℕ) × ℕ × ℕ => f p.1.2 p.2) := by
    have hlt : PolyRaw (fun p : (List ℕ × ℕ) × ℕ × ℕ => decide (p.2.2 < p.1.2)) :=
      (PolyRaw.snd_snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natLt
    exact (hlt.ite PolyRaw.snd_fst.singleton PolyRaw.nil).congr fun p => by simp [f]
  exact (PolyRaw.listFlatMapIdx (f := fun a => f a.2) PolyRaw.fst ht).congr
    fun p => by simpa using h p.1 0 p.2

private theorem raw_pools {sizes : Input → List ℕ} (hs : PolyRaw sizes) (q : Polynomial ℕ)
    (hsize : ∀ z, (sizes z).sum ≤ q.eval (bitEncode z).length) :
    PolyRaw (fun z => pools (sizes z)) := by
  -- Take a bounded initial segment of the full machine list, then shift it by the prefix sum.
  have allRanges := (hs.comp raw_sum).range q hsize
  have htake : PolyRaw (fun p : Input × ℕ × ℕ =>
      (List.range (sizes p.1).sum).take p.2.1) :=
    ((PolyRaw.fst.comp allRanges).pair PolyRaw.snd_fst).comp raw_take
  have hbase : PolyRaw (fun p : Input × ℕ × ℕ => ((sizes p.1).take p.2.2).sum) :=
    (((PolyRaw.fst.comp hs).pair PolyRaw.snd_snd).comp raw_take).comp raw_sum
  have hrow := htake.listMap (f := fun p k => ((sizes p.1).take p.2.2).sum + k)
    ((PolyRaw.fst.comp hbase).natAdd PolyRaw.snd)
  refine (hs.listMapIdx (f := fun z p => ((List.range (sizes z).sum).take p.1).map
    fun k => ((sizes z).take p.2).sum + k) hrow).congr fun z => List.map_congr_left ?_
  rintro ⟨n, i⟩ hi
  have hn : n ≤ (sizes z).sum := by
    obtain ⟨_, h, he⟩ := List.mem_zipIdx hi
    simp only [Nat.zero_add, Nat.sub_zero] at h he
    have hb := end_le (sizes := sizes z) ⟨i, h⟩
    simp only [List.get_eq_getElem] at hb
    omega
  simp only [List.take_range, Nat.min_eq_left hn, List.range'_eq_map_range]

private theorem raw_shop {sizes r : Input → List ℕ} {e : Input → List (ℕ × ℕ)} {K : Input → ℕ}
    (hs : PolyRaw sizes) (hr : PolyRaw r) (he : PolyRaw e) (hK : PolyRaw K) (q : Polynomial ℕ)
    (hsize : ∀ z, (sizes z).sum ≤ q.eval (bitEncode z).length) :
    PolyRaw (fun z => shop (sizes z) (r z) (e z) (K z)) :=
  (hs.comp raw_sum).pair ((raw_pools hs q hsize).pair (hr.pair (he.pair hK)))

private theorem timetable_of_feasible {sizes rel : List ℕ} {arcs : List (ℕ × ℕ)} {K : ℕ}
    (h : MultipurposeOpenShopOutTreeReleaseMakespanFeasible (shop sizes rel arcs K)) :
    Timetable sizes rel arcs K := by
  obtain ⟨σ, m, ⟨⟨hm, hjob, hmach⟩, hp⟩, hr, hK⟩ := h
  let t (j : Fin rel.length) (s : Fin sizes.length) := σ j (stage sizes s)
  have le (j : Fin rel.length) (s : Fin sizes.length) :
      t j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ (stage sizes s))
  refine ⟨t, fun j s v he => ?_, fun j s => hr j (stage sizes s),
    fun j s => (le j s).trans (hK j), fun i j hij s v => (le i s).trans (hp i j hij _), ?_⟩
  · by_contra hne
    exact unit_overlap (hjob j _ _ ((stage sizes).injective.ne hne)) he
  · intro s u
    let machine (j : Fin rel.length) : ℕ := m j (stage sizes s)
    have bounds j : base s ≤ machine j ∧ machine j < base s + sizes.get s :=
      (mem_pool s _).mp (hm j (stage sizes s))
    rw [← Finset.card_range (sizes.get s)]
    refine Finset.card_le_card_of_injOn (fun j => machine j - base s) (fun j _ => ?_) ?_
    · have := bounds j
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (show machine j - base s < sizes.get s by omega))
    · intro i hi j hj e
      have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have eq : machine i = machine j := by
        change machine i - base s = machine j - base s at e
        have := bounds i
        have := bounds j
        omega
      by_contra hne
      exact unit_overlap (hmach i (stage sizes s) j (stage sizes s)
        (fun h => hne (congrArg Prod.fst h)) (Fin.ext eq)) (h₁.trans h₂.symm)

private theorem feasible_of_timetable {sizes rel : List ℕ} {arcs : List (ℕ × ℕ)} {K : ℕ}
    (h : Timetable sizes rel arcs K) :
    MultipurposeOpenShopOutTreeReleaseMakespanFeasible (shop sizes rel arcs K) := by
  obtain ⟨t, hinj, hr, hd, hp, hc⟩ := h
  -- Rank jobs separately within each stage and time slot.
  let F (s : Fin sizes.length) (u : ℕ) := Finset.univ.filter fun j => t j s = u
  let rank (j : Fin rel.length) (s : Fin sizes.length) : ℕ :=
    ((F s (t j s)).equivFin ⟨j, by simp [F]⟩).val
  have rank_lt j s : rank j s < sizes.get s :=
    lt_of_lt_of_le (Fin.isLt _) (hc s (t j s))
  have rank_inj {i j : Fin rel.length} {s : Fin sizes.length} (ht : t i s = t j s)
      (he : rank i s = rank j s) : i = j := by
    have aux (u v : ℕ) (h : u = v) (x : F s u) (y : F s v)
        (e : ((F s u).equivFin x).val = ((F s v).equivFin y).val) : x.val = y.val := by
      subst v
      exact congrArg Subtype.val ((F s u).equivFin.injective (Fin.ext e))
    exact aux _ _ ht ⟨i, by simp [F]⟩ ⟨j, by simp [F]⟩ he
  let lane (j : Fin rel.length) (s : Fin sizes.length) : Fin sizes.sum :=
    ⟨base s + rank j s, (Nat.add_lt_add_left (rank_lt j s) _).trans_le (end_le s)⟩
  have bounds j s : base s ≤ (lane j s).val ∧ (lane j s).val < base s + sizes.get s :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (rank_lt j s) _⟩
  let idx := (stage sizes).symm
  let σ (j : Fin rel.length) (u : Fin (pools sizes).length) := t j (idx u)
  let m (j : Fin rel.length) (u : Fin (pools sizes).length) := lane j (idx u)
  refine ⟨σ, m, ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun j u => hr j (idx u), ?_⟩
  · intro j u
    change (m j u).val ∈ (pools sizes).get u
    have h := (mem_pool (idx u) _).mpr (bounds j (idx u))
    rwa [show stage sizes (idx u) = u from (stage sizes).apply_symm_apply u] at h
  · intro j u v hne
    exact unit_disjoint ((hinj j).ne (idx.injective.ne hne))
  · intro i u j v hne he
    apply unit_disjoint
    intro ht
    change lane i (idx u) = lane j (idx v) at he
    have hidx := same_pool (bounds i (idx u)) (he.symm ▸ bounds j (idx v) :
      base (idx v) ≤ (lane i (idx u)).val ∧
        (lane i (idx u)).val < base (idx v) + sizes.get (idx v))
    have huv := idx.injective hidx
    subst v
    have hrank : rank i (idx u) = rank j (idx u) := Nat.add_left_cancel (congrArg Fin.val he)
    exact hne (Prod.ext (rank_inj ht hrank) rfl)
  · intro i j hij u
    exact Finset.sup_le fun v _ => hp i j hij (idx v) (idx u)
  · intro i
    exact Finset.sup_le fun u _ => hd i (idx u)

private theorem feasible_iff (sizes rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    MultipurposeOpenShopOutTreeReleaseMakespanFeasible (shop sizes rel arcs K) ↔
      Timetable sizes rel arcs K :=
  ⟨timetable_of_feasible, feasible_of_timetable⟩

end DisjointPools

-- The slots of the singleton stages can be specified without labelling them by stage.
private def SlotPlan (p b : ℕ) (rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) : Prop :=
  ∃ (α : Fin rel.length → Finset ℕ) (β : Fin rel.length → ℕ),
    (∀ j, (α j).card = p) ∧ (∀ j, β j ∉ α j) ∧
    (∀ j, ∀ x ∈ insert (β j) (α j), rel.get j ≤ x ∧ x < K) ∧
    (∀ i k, Prec arcs i k → ∀ x ∈ insert (β i) (α i), ∀ y ∈ insert (β k) (α k), x < y) ∧
    (∀ x, (Finset.univ.filter fun j => x ∈ α j).card ≤ p) ∧
    ∀ x, (Finset.univ.filter fun j => β j = x).card ≤ b

-- Colour the edges (job, slot). At a job, all p colours occur exactly once; at a slot,
-- each occurs at most once. Thus the colours index the singleton stages.
private theorem label_slots {n p K : ℕ} (α : Fin n → Finset ℕ)
    (hsize : ∀ j, (α j).card = p) (htime : ∀ j, ∀ x ∈ α j, x < K)
    (hcap : ∀ x, (Finset.univ.filter fun j => x ∈ α j).card ≤ p) :
    ∃ u : Fin n → Fin p → ℕ, (∀ j, Function.Injective (u j)) ∧ (∀ j s, u j s ∈ α j) ∧
      ∀ s, Function.Injective fun j => u j s := by
  let E := {q : Fin n × Fin K // q.2.val ∈ α q.1}
  let job (e : E) := e.val.1
  let slot (e : E) := e.val.2
  have hj (j) : (Finset.univ.filter fun e => job e = j).card ≤ p := by
    rw [← hsize j]
    apply Finset.card_le_card_of_injOn fun e => (slot e).val
    · intro e he
      rw [← (Finset.mem_filter.mp he).2]
      exact e.property
    · intro e he f hf heq
      exact Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) (Fin.ext heq))
  have hs (x) : (Finset.univ.filter fun e => slot e = x).card ≤ p := by
    refine le_trans (Finset.card_le_card_of_injOn job ?_ ?_) (hcap x.val)
    · intro e he
      rw [← (Finset.mem_filter.mp he).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩
    · intro e he f hf heq
      exact Subtype.ext (Prod.ext heq
        ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
  obtain ⟨C, hjob, hslot⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.multigraph_bounded_color
      p (Fin n) (Fin K) E job slot hj hs
  let edge (j) (x : α j) : E := ⟨(j, ⟨x, htime j x x.property⟩), x.property⟩
  have bij (j) : Function.Bijective (fun x => C (edge j x)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => Subtype.ext ?_, by simp [hsize]⟩
    exact congrArg (fun e => (slot e).val) (hjob (edge j x) (edge j y) rfl h)
  let c (j) : α j ≃ Fin p := Equiv.ofBijective _ (bij j)
  refine ⟨fun j s => ((c j).symm s).val, fun j _ _ h => (c j).symm.injective (Subtype.ext h),
    fun j s => ((c j).symm s).property, fun s i j h => ?_⟩
  have he : edge i ((c i).symm s) = edge j ((c j).symm s) :=
    hslot _ _ (Fin.ext h) (((c i).apply_symm_apply s).trans ((c j).apply_symm_apply s).symm)
  exact congrArg job he

private theorem timetable_iff_slotPlan (p b : ℕ) (rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    DisjointPools.Timetable (List.replicate p 1 ++ [b]) rel arcs K ↔ SlotPlan p b rel arcs K := by
  let sizes := List.replicate p 1 ++ [b]
  let e : Fin (p + 1) ≃ Fin sizes.length := finCongr (by simp [sizes])
  have ha (s : Fin p) : sizes.get (e s.castSucc) = 1 := by
    rw [List.get_eq_getElem, List.getElem_append_left (by simp [e]), List.getElem_replicate]
  have hb : sizes.get (e (Fin.last p)) = b := by
    rw [List.get_eq_getElem, List.getElem_append_right (by simp [e])]
    simp [e]
  constructor
  · rintro ⟨t, hinj, hr, hd, hp, hc⟩
    let u j (s : Fin p) := t j (e s.castSucc)
    let α j := Finset.univ.image (u j)
    let β j := t j (e (Fin.last p))
    have mem (j) (x) (hx : x ∈ insert (β j) (α j)) : ∃ s, t j s = x := by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ⟨_, rfl⟩
      · obtain ⟨s, -, he⟩ := Finset.mem_image.mp h
        exact ⟨e s.castSucc, he⟩
    refine ⟨α, β, fun j => ?_, fun j h => ?_, fun j x hx => ?_, fun i k hik x hx y hy => ?_,
      fun x => ?_, fun x => (hc _ x).trans_eq hb⟩
    · have h : Function.Injective (u j) :=
        (hinj j).comp (e.injective.comp (Fin.castSucc_injective p))
      simp [α, Finset.card_image_of_injective _ h]
    · obtain ⟨s, -, he⟩ := Finset.mem_image.mp h
      exact s.castSucc_ne_last (e.injective (hinj j he))
    · obtain ⟨s, rfl⟩ := mem j x hx
      exact ⟨hr j s, hd j s⟩
    · obtain ⟨s, rfl⟩ := mem i x hx
      obtain ⟨s', rfl⟩ := mem k y hy
      exact hp i k hik s s'
    · let jobs (s : Fin p) := Finset.univ.filter fun j => u j s = x
      have sub : (Finset.univ.filter fun j => x ∈ α j) ⊆ Finset.univ.biUnion jobs := by
        intro j hj
        obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      calc
        _ ≤ _ := Finset.card_le_card sub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin p, 1 := Finset.sum_le_sum fun s _ => (hc _ x).trans_eq (ha s)
        _ = p := by simp
  · rintro ⟨α, β, hsize, hne, htime, hp, hc, hb'⟩
    obtain ⟨u, hinj, hu, hslot⟩ := label_slots α hsize
      (fun j x hx => (htime j x (Finset.mem_insert_of_mem hx)).2) hc
    let t (j) (s : Fin sizes.length) :=
      Fin.lastCases (motive := fun _ => ℕ) (β j) (u j) (e.symm s)
    have ta (j) (s : Fin p) : t j (e s.castSucc) = u j s := by simp [t]
    have tb (j) : t j (e (Fin.last p)) = β j := by simp [t]
    have cases' (s) : s = e (Fin.last p) ∨ ∃ z : Fin p, s = e z.castSucc := by
      obtain ⟨i, rfl⟩ := e.surjective s
      induction i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast i => exact Or.inr ⟨i, rfl⟩
    have mem (j s) : t j s ∈ insert (β j) (α j) := by
      rcases cases' s with rfl | ⟨i, rfl⟩
      · rw [tb]; exact Finset.mem_insert_self _ _
      · rw [ta]; exact Finset.mem_insert_of_mem (hu j i)
    refine ⟨t, fun j s s' he => ?_, fun j s => (htime j _ (mem j s)).1,
      fun j s => (htime j _ (mem j s)).2,
      fun i k hik s s' => hp i k hik _ (mem i s) _ (mem k s'), fun s x => ?_⟩
    · rcases cases' s with rfl | ⟨i, rfl⟩ <;> rcases cases' s' with rfl | ⟨i', rfl⟩
      · rfl
      · rw [tb, ta] at he
        exact (hne j (he.symm ▸ hu j i')).elim
      · rw [ta, tb] at he
        exact (hne j (he ▸ hu j i)).elim
      · rw [ta, ta] at he
        rw [hinj j he]
    · rcases cases' s with rfl | ⟨i, rfl⟩
      · rw [hb]
        simpa only [tb] using hb' x
      · rw [ha]
        apply Finset.card_le_one.mpr
        intro j hj k hk
        have he := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
        rw [ta, ta] at he
        exact hslot i he

/-! ### Cyclic filling

`f` fillers share the free places of the slots `g, …, e - 1`, `φ t` places at slot `t`: the
places are numbered slot by slot and filler `c` takes the slots of the places `≡ c` modulo `f`. -/

namespace CyclicFill

open Finset

variable (φ : ℕ → ℕ) (g : ℕ)

/-- Number of free places in the slots `g, …, t - 1`. -/
private def pos (t : ℕ) : ℕ := ∑ u ∈ Ico g t, φ u

/-- Filler `c` takes slot `t` when one of the places of `t` has number `≡ c` modulo `f`. -/
private def fill (f e c : ℕ) : Finset ℕ :=
  (Ico g e).filter fun t => ∃ i < φ t, (pos φ g t + i) % f = c

private theorem fill_subset (f e c : ℕ) : fill φ g f e c ⊆ Ico g e := filter_subset _ _

private theorem pos_succ {t : ℕ} (ht : g ≤ t) : pos φ g (t + 1) = pos φ g t + φ t := by
  simp [pos, Finset.sum_Ico_succ_top ht]

private theorem pos_mono {t u : ℕ} (htu : t ≤ u) : pos φ g t ≤ pos φ g u :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right htu)

/-- The fillers at slot `t` are `φ t` distinct residues. -/
private theorem card_at {f e t : ℕ} (hf : φ t ≤ f) (ht : t ∈ Ico g e) :
    ((range f).filter fun c => t ∈ fill φ g f e c).card = φ t := by
  have hset : ((range f).filter fun c => t ∈ fill φ g f e c) =
      (range (φ t)).image fun i => (pos φ g t + i) % f := by
    ext c
    simp only [fill, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨-, -, i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.mod_lt _ (by omega), ht, i, hi, rfl⟩
  rw [hset, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  have hm : Nat.ModEq f i j := Nat.ModEq.add_left_cancel' (pos φ g t) hij
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm

/-- Each filler takes at most `p` slots. -/
private theorem card_le {f e p c : ℕ} (htot : pos φ g e = f * p) :
    (fill φ g f e c).card ≤ p := by
  -- Send a slot to the quotient of its place with residue `c`.
  have key : ∀ t ∈ fill φ g f e c, ∃ i < φ t, (pos φ g t + i) % f = c := fun t ht =>
    (mem_filter.mp ht).2
  choose! idx hidx hmod using key
  rw [← card_range p]
  refine card_le_card_of_injOn (fun t => (pos φ g t + idx t) / f) (fun t ht => ?_) ?_
  · have hte := (mem_filter.mp ht).1
    rw [mem_Ico] at hte
    have hlt : pos φ g t + idx t < f * p := by
      have h1 := pos_succ φ g hte.1
      have h2 := pos_mono φ g (show t + 1 ≤ e by omega)
      have := hidx t ht
      omega
    simp only [coe_range, Set.mem_Iio]
    exact Nat.div_lt_of_lt_mul hlt
  · intro t ht u hu heq
    simp only at heq
    have ht0 := Finset.mem_coe.mp ht
    have hu0 := Finset.mem_coe.mp hu
    have ht' := mem_Ico.mp (mem_filter.mp ht0).1
    have hu' := mem_Ico.mp (mem_filter.mp hu0).1
    have pt := Nat.mod_add_div (pos φ g t + idx t) f
    have pu := Nat.mod_add_div (pos φ g u + idx u) f
    rw [hmod t ht0] at pt
    rw [hmod u hu0, ← heq] at pu
    -- equal places, so equal slots (the place ranges of slots are disjoint)
    have hpl : pos φ g t + idx t = pos φ g u + idx u := by omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := pos_succ φ g ht'.1
      have h2 := pos_mono φ g (show t + 1 ≤ u by omega)
      have := hidx t ht0
      omega
    · have h1 := pos_succ φ g hu'.1
      have h2 := pos_mono φ g (show u + 1 ≤ t by omega)
      have := hidx u hu0
      omega

/-- Cyclic filling: each of the `f` fillers takes exactly `p` slots of `[g, e)`. -/
private theorem card_fill {f e p : ℕ} (hle : ∀ t, φ t ≤ f) (htot : pos φ g e = f * p)
    {c : ℕ} (hc : c < f) : (fill φ g f e c).card = p := by
  -- Double counting: the fillers' slot counts add up to the number of places.
  have hsum : ∑ c ∈ range f, (fill φ g f e c).card = f * p := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := range f) (t := Ico g e) (r := fun c t => t ∈ fill φ g f e c)
    have hA : ∀ c ∈ range f,
        (Finset.bipartiteAbove (fun c t => t ∈ fill φ g f e c) (Ico g e) c).card =
          (fill φ g f e c).card := by
      intro c _
      congr 1
      ext t
      simp only [Finset.bipartiteAbove, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨fill_subset φ g f e c h, h⟩⟩
    rw [Finset.sum_congr rfl hA] at h
    rw [h, ← htot]
    unfold pos
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.bipartiteBelow]
    exact card_at φ g (hle t) ht
  by_contra hne
  have hlt : (fill φ g f e c).card < p := lt_of_le_of_ne (card_le φ g htot) hne
  have : ∑ c ∈ range f, (fill φ g f e c).card < ∑ _c ∈ range f, p := by
    apply Finset.sum_lt_sum (fun c hc' => card_le φ g htot)
    exact ⟨c, mem_range.mpr hc, hlt⟩
  simp at this
  omega

end CyclicFill

/-! ### The wall construction

`p = 6b` singleton stages `A` and one stage `B` on `b = n - k` machines; rows of `r = p + 1`
slots. Every vertex has a spine of `d = 4 * #edges + 4` jobs, one released at the start of each
row; the root (row `0`) puts its `B` operation at slot `p` (early) or `p + 1` (late), and at most
`b` roots fit at slot `p`. Edge number `t` is tested at the wall `T = 4 (t + 1) r`: a late spine,
a late endpoint probe and each fixed probe must use `B` at slot `T`. A final block of `r` closing
jobs from `K₀ = d r + 1` to `K = K₀ + r` ends every spine at `K₀`. -/

namespace Wall

-- `p` stages with one machine each, then one stage with `b` machines.
private def sizes (p b : ℕ) : List ℕ := List.replicate p 1 ++ [b]

-- The conditions of `SlotPlan` on given `A` slots `α` and `B` slots `β`.
private def IsSlotPlan (p b : ℕ) (rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ)
    (α : Fin rel.length → Finset ℕ) (β : Fin rel.length → ℕ) : Prop :=
  (∀ j, (α j).card = p) ∧ (∀ j, β j ∉ α j) ∧
    (∀ j, ∀ x ∈ insert (β j) (α j), rel.get j ≤ x ∧ x < K) ∧
    (∀ i j, Prec arcs i j → ∀ x ∈ insert (β i) (α i), ∀ y ∈ insert (β j) (α j), x < y) ∧
    (∀ x, (Finset.univ.filter fun j => x ∈ α j).card ≤ p) ∧
    ∀ x, (Finset.univ.filter fun j => β j = x).card ≤ b

-- `SlotPlan` (above) is `∃ α β, IsSlotPlan …`.
private theorem slotPlan_iff (p b : ℕ) (rel : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    SlotPlan p b rel arcs K ↔ ∃ α β, IsSlotPlan p b rel arcs K α β :=
  Iff.rfl

variable (n k : ℕ) (es : List (ℕ × ℕ))

private def wb : ℕ := n - k
private def wp : ℕ := 6 * wb n k
private def wr : ℕ := wp n k + 1
private def ws : ℕ := wb n k - k + 1
private def wd : ℕ := 4 * es.length + 4
-- The start of the closing block, and the bound.
private def wK0 : ℕ := wd es * wr n k + 1
private def wK : ℕ := wK0 n k es + wr n k
-- The first wall of the test of edge number `t`; the second one is `r` later.
private def wall (t : ℕ) : ℕ := 4 * (t + 1) * wr n k

-- Job record: release date and the list of all ancestors.
private def spine (v h : ℕ) : ℕ := v * wd es + h

private def spineJobs : List (ℕ × List ℕ) :=
  (List.range n).flatMap fun v => (List.range (wd es)).map fun h =>
    (h * wr n k, (List.range h).map (spine es v))

-- An endpoint probe hangs below the spine job of row `4 (t + 1) - 2`.
private def probeAnc (t x : ℕ) : List ℕ := (List.range (4 * (t + 1) - 1)).map (spine es x)

private def testBase (t : ℕ) : ℕ := n * wd es + t * (2 * ws n k + 5 * wb n k)

-- Two endpoint probes, then `b - k - 1` fixed probes.
private def probes (t : ℕ) (e : ℕ × ℕ) : List (ℕ × List ℕ) :=
  [(wall n k t - wr n k, probeAnc es t e.1), (wall n k t - wr n k, probeAnc es t e.2)] ++
    List.replicate (wb n k - k - 1) (wall n k t - wr n k + 1, [])

-- Probes, one starter below each probe, `2b` crossing jobs and `3b` ordinary jobs.
private def testJobs (t : ℕ) (e : ℕ × ℕ) : List (ℕ × List ℕ) :=
  probes n k es t e ++
    ((probes n k es t e).zipIdx.map fun q =>
      (wall n k t + 1, q.1.2 ++ [testBase n k es t + q.2])) ++
    List.replicate (2 * wb n k) (wall n k t - 3 * wb n k, []) ++
    List.replicate (3 * wb n k) (wall n k t, [])

private def gapStart (h : ℕ) : ℕ := if h = 0 then wp n k else (4 * h + 1) * wr n k
private def gapEnd (h : ℕ) : ℕ := if h < es.length then (4 * h + 4) * wr n k else wK0 n k es
private def gapCount (h : ℕ) : ℕ :=
  gapEnd n k es h - gapStart n k h - 3 * n - (if h < es.length then ws n k + wb n k else 0)

-- Free fillers of each gap between walls, released at its start.
private def gapJobs : List (ℕ × List ℕ) :=
  (List.range (es.length + 1)).flatMap fun h =>
    List.replicate (gapCount n k es h) (gapStart n k h, [])

-- `r` closing jobs; the closing job `c < n` is the child of the last spine job of `c`.
private def closeJobs : List (ℕ × List ℕ) :=
  (List.range (wr n k)).map fun c =>
    (wK0 n k es, if c < n then (List.range (wd es)).map (spine es c) else [])

private def jobs : List (ℕ × List ℕ) :=
  spineJobs n k es ++ es.zipIdx.flatMap (fun q => testJobs n k es q.2 q.1) ++ gapJobs n k es ++
    closeJobs n k es

private def rel : List ℕ := (jobs n k es).map Prod.fst

private def arcs : List (ℕ × ℕ) :=
  (List.range (jobs n k es).length).flatMap fun j =>
    ((jobs n k es).getD j (0, [])).2.map fun i => (i, j)

private def wallShop : Shop :=
  DisjointPools.shop (sizes (wp n k) (wb n k)) (rel n k es) (arcs n k es) (wK n k es)

-- Hypotheses under which the walls test the graph.
private def Valid : Prop :=
  2 ≤ k ∧ max 4 (k + 1) ≤ n - k ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

/-! #### Layout of the job list -/

-- Jobs per test.
private def wq : ℕ := 2 * ws n k + 5 * wb n k

-- The index of the first closing job.
private def closeBase : ℕ := n * wd es + es.length * wq n k + (gapJobs n k es).length

-- The ancestors of job `j` (none outside the list).
private def anc (j : ℕ) : List ℕ := ((jobs n k es).getD j (0, [])).2

private theorem testBase_eq (t : ℕ) : testBase n k es t = n * wd es + t * wq n k := rfl

private theorem lt_block {v h c m : ℕ} (hv : v < m) (hh : h < c) : v * c + h < m * c :=
  lt_of_lt_of_le (Nat.add_lt_add_left hh _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv)

private theorem getElem?_flatMap_const {α β : Type*} (l : List α) (g : α → List β) {c : ℕ}
    (hc : ∀ a ∈ l, (g a).length = c) {t i : ℕ} (ht : t < l.length) (hi : i < c) :
    (l.flatMap g)[t * c + i]? = (g l[t])[i]? := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    have hga : (g a).length = c := hc a (by simp)
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega)]
      rfl
    | succ t =>
      have e : (t + 1) * c + i = (t * c + i) + (g a).length := by rw [hga, Nat.succ_mul]; ring
      rw [e, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact ih (fun a' ha' => hc a' (by simp [ha'])) (by simpa using ht)

private theorem length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) {c : ℕ}
    (hc : ∀ a ∈ l, (g a).length = c) : (l.flatMap g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hc a (by simp),
      ih (fun a' ha' => hc a' (by simp [ha'])), List.length_cons, Nat.succ_mul]
    ring

private theorem snd_getD_nil {l : List (ℕ × List ℕ)} (hl : ∀ x ∈ l, x.2 = []) (i : ℕ) :
    ((l[i]?).getD (0, [])).2 = [] := by
  cases h : l[i]? with
  | none => rfl
  | some x => exact hl x (List.mem_of_getElem? h)

private theorem ws_pos : 0 < ws n k := by simp [ws]

private theorem valid_b (hv : Valid n k es) : k + 1 ≤ wb n k ∧ 4 ≤ wb n k := by
  obtain ⟨-, h, -⟩ := hv
  have := max_le_iff.mp h
  simp only [wb]
  omega

private theorem length_probes (hv : Valid n k es) (t : ℕ) (e : ℕ × ℕ) :
    (probes n k es t e).length = ws n k := by
  have := (valid_b n k es hv).1
  simp only [probes, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, ws]
  omega

private theorem length_testJobs (hv : Valid n k es) (t : ℕ) (e : ℕ × ℕ) :
    (testJobs n k es t e).length = wq n k := by
  simp only [testJobs, List.length_append, List.length_map, List.length_zipIdx,
    List.length_replicate, length_probes n k es hv, wq]
  ring

private theorem length_spineJobs : (spineJobs n k es).length = n * wd es := by
  rw [spineJobs, length_flatMap_const _ _ (c := wd es) (fun v _ => by simp)]
  simp

private theorem length_tests (hv : Valid n k es) :
    (es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1).length = es.length * wq n k := by
  rw [length_flatMap_const _ _ (c := wq n k) (fun q _ => length_testJobs n k es hv _ _)]
  simp

private theorem length_head (hv : Valid n k es) :
    (spineJobs n k es ++ es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1).length =
      n * wd es + es.length * wq n k := by
  rw [List.length_append, length_spineJobs, length_tests n k es hv]

private theorem length_jobs (hv : Valid n k es) :
    (jobs n k es).length = closeBase n k es + wr n k := by
  simp only [jobs, List.length_append, length_spineJobs, length_tests n k es hv, closeJobs,
    List.length_map, List.length_range, closeBase]

private theorem jobs_spine {v h : ℕ} (hvn : v < n) (hh : h < wd es) :
    (jobs n k es)[spine es v h]? = some (h * wr n k, (List.range h).map (spine es v)) := by
  have hlt : spine es v h < (spineJobs n k es).length := by
    rw [length_spineJobs, spine]
    exact lt_block hvn hh
  rw [jobs, List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hlt, spine, spineJobs,
    getElem?_flatMap_const _ _ (c := wd es) (fun v _ => by simp) (by simpa using hvn) hh]
  simp [hh]

private theorem jobs_test (hv : Valid n k es) {t i : ℕ} (ht : t < es.length) (hi : i < wq n k) :
    (jobs n k es)[testBase n k es t + i]? = (testJobs n k es t es[t])[i]? := by
  have h1 : t * wq n k + i < es.length * wq n k := lt_block ht hi
  have hbase : testBase n k es t + i = (spineJobs n k es).length + (t * wq n k + i) := by
    rw [length_spineJobs, testBase_eq]
    ring
  have hlt : testBase n k es t + i <
      (spineJobs n k es ++ es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1).length := by
    rw [length_head n k es hv, testBase_eq]
    omega
  rw [jobs, List.getElem?_append_left (by simp only [List.length_append] at hlt ⊢; omega),
    List.getElem?_append_left hlt, hbase, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, getElem?_flatMap_const _ _ (c := wq n k)
      (fun q _ => length_testJobs n k es hv _ _) (by simpa using ht) hi]
  simp [List.getElem_zipIdx]

private theorem jobs_close (hv : Valid n k es) {c : ℕ} (hc : c < wr n k) :
    (jobs n k es)[closeBase n k es + c]? =
      some (wK0 n k es, if c < n then (List.range (wd es)).map (spine es c) else []) := by
  have hl : (spineJobs n k es ++ (es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1) ++
      gapJobs n k es).length = closeBase n k es := by
    rw [List.length_append, length_head n k es hv, closeBase]
  rw [jobs, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, closeJobs]
  simp [hc]

private theorem anc_spine {v h : ℕ} (hvn : v < n) (hh : h < wd es) :
    anc n k es (spine es v h) = (List.range h).map (spine es v) := by
  rw [anc, List.getD_eq_getElem?_getD, jobs_spine n k es hvn hh]
  rfl

private theorem anc_test (hv : Valid n k es) {t i : ℕ} (ht : t < es.length) (hi : i < wq n k) :
    anc n k es (testBase n k es t + i) = (((testJobs n k es t es[t])[i]?).getD (0, [])).2 := by
  rw [anc, List.getD_eq_getElem?_getD, jobs_test n k es hv ht hi]

private theorem anc_close (hv : Valid n k es) {c : ℕ} (hc : c < wr n k) :
    anc n k es (closeBase n k es + c) =
      if c < n then (List.range (wd es)).map (spine es c) else [] := by
  rw [anc, List.getD_eq_getElem?_getD, jobs_close n k es hv hc]
  rfl

private theorem gap_nil : ∀ x ∈ gapJobs n k es, x.2 = [] := by
  intro x hx
  simp only [gapJobs, List.mem_flatMap, List.mem_replicate] at hx
  obtain ⟨_, _, -, rfl⟩ := hx
  rfl

private theorem anc_gap (hv : Valid n k es) {j : ℕ} (hj : n * wd es + es.length * wq n k ≤ j)
    (hj' : j < closeBase n k es) : anc n k es j = [] := by
  have hl := length_head n k es hv
  rw [anc, List.getD_eq_getElem?_getD, jobs,
    List.getElem?_append_left (by simp only [List.length_append, hl]; rw [closeBase] at hj'; omega),
    List.getElem?_append_right (by rw [hl]; exact hj)]
  exact snd_getD_nil (gap_nil n k es) _

private theorem anc_out {j : ℕ} (hj : (jobs n k es).length ≤ j) :
    anc n k es j = [] := by
  rw [anc, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
  rfl

private theorem testJobs_probe (hv : Valid n k es) (t : ℕ) (e : ℕ × ℕ) {q : ℕ}
    (hq : q < ws n k) : (testJobs n k es t e)[q]? = (probes n k es t e)[q]? := by
  have h1 : q < (probes n k es t e).length := by rw [length_probes n k es hv]; exact hq
  simp only [testJobs, List.append_assoc]
  rw [List.getElem?_append_left h1]

private theorem testJobs_starter (hv : Valid n k es) (t : ℕ) (e : ℕ × ℕ) {q : ℕ}
    (hq : q < ws n k) : (testJobs n k es t e)[ws n k + q]? =
      ((probes n k es t e)[q]?).map fun x => (wall n k t + 1, x.2 ++ [testBase n k es t + q]) := by
  have hl := length_probes n k es hv t e
  simp only [testJobs, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [hl, hq])]
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
  rfl

private theorem testJobs_rest (hv : Valid n k es) (t : ℕ) (e : ℕ × ℕ) {i : ℕ}
    (hi : 2 * ws n k ≤ i) : (((testJobs n k es t e)[i]?).getD (0, [])).2 = [] := by
  have hl := length_probes n k es hv t e
  have hpre : (probes n k es t e ++ (probes n k es t e).zipIdx.map fun q =>
      (wall n k t + 1, q.1.2 ++ [testBase n k es t + q.2])).length ≤ i := by
    simp [hl]
    omega
  rw [testJobs, List.append_assoc, List.getElem?_append_right hpre]
  refine snd_getD_nil (fun x hx => ?_) _
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

private theorem probes_zero (t : ℕ) (e : ℕ × ℕ) :
    (probes n k es t e)[0]? = some (wall n k t - wr n k, probeAnc es t e.1) := by
  simp [probes]

private theorem probes_one (t : ℕ) (e : ℕ × ℕ) :
    (probes n k es t e)[1]? = some (wall n k t - wr n k, probeAnc es t e.2) := by
  simp [probes]

private theorem probes_fixed (t : ℕ) (e : ℕ × ℕ) {q : ℕ} (hq : 2 ≤ q) :
    (((probes n k es t e)[q]?).getD (0, [])).2 = [] := by
  rw [probes, List.getElem?_append_right (by simpa using hq)]
  refine snd_getD_nil (fun x hx => ?_) _
  rw [List.mem_replicate] at hx
  rw [hx.2]

/-! #### Ancestor lists are closed chains -/

-- The jobs, sorted by kind.
private theorem index_cases (hv : Valid n k es) (j : ℕ) :
    (∃ v h, v < n ∧ h < wd es ∧ j = spine es v h) ∨
      (∃ t i, t < es.length ∧ i < wq n k ∧ j = testBase n k es t + i) ∨
      (n * wd es + es.length * wq n k ≤ j ∧ j < closeBase n k es) ∨
      (∃ c, c < wr n k ∧ j = closeBase n k es + c) ∨ (jobs n k es).length ≤ j := by
  have hd : 0 < wd es := by simp [wd]
  have hq : 0 < wq n k := by simp [wq, ws]
  have hlen := length_jobs n k es hv
  have hcb : n * wd es + es.length * wq n k ≤ closeBase n k es := by simp [closeBase]
  by_cases h1 : j < n * wd es
  · left
    refine ⟨j / wd es, j % wd es, (Nat.div_lt_iff_lt_mul hd).mpr h1, Nat.mod_lt _ hd, ?_⟩
    rw [spine, Nat.div_add_mod']
  · by_cases h2 : j < n * wd es + es.length * wq n k
    · right; left
      refine ⟨(j - n * wd es) / wq n k, (j - n * wd es) % wq n k,
        (Nat.div_lt_iff_lt_mul hq).mpr (by omega), Nat.mod_lt _ hq, ?_⟩
      rw [testBase_eq, Nat.add_assoc, Nat.div_add_mod']
      omega
    · by_cases h3 : j < closeBase n k es
      · right; right; left; exact ⟨by omega, h3⟩
      · by_cases h4 : j < closeBase n k es + wr n k
        · right; right; right; left; exact ⟨j - closeBase n k es, by omega, by omega⟩
        · right; right; right; right; omega

-- A spine ancestor list: rows below `h` of vertex `v`.
private theorem spine_anc_props {v h : ℕ} (hvn : v < n) (hh : h ≤ wd es) :
    (∀ i ∈ (List.range h).map (spine es v), i < n * wd es) ∧
      (∀ i ∈ (List.range h).map (spine es v), ∀ x ∈ anc n k es i,
        x ∈ (List.range h).map (spine es v)) ∧
      (∀ x ∈ (List.range h).map (spine es v), ∀ y ∈ (List.range h).map (spine es v),
        x < y → x ∈ anc n k es y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact lt_block hvn (lt_of_lt_of_le (List.mem_range.mp ha) hh)
  · intro i hi x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    have ha' := List.mem_range.mp ha
    rw [anc_spine n k es hvn (by omega)] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨c, List.mem_range.mpr ((List.mem_range.mp hc).trans ha'), rfl⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    have hc' := List.mem_range.mp hc
    rw [anc_spine n k es hvn (by omega)]
    exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by simpa [spine] using hxy), rfl⟩

-- The ancestor list of a probe of test `t` (below position `ws` of the block).
private theorem probe_anc (hv : Valid n k es) {t q : ℕ} (ht : t < es.length) (hq : q < ws n k) :
    ∃ v h, v < n ∧ h ≤ wd es ∧
      (anc n k es (testBase n k es t + q) = (List.range h).map (spine es v) ∨
        anc n k es (testBase n k es t + q) = []) := by
  have hqw : q < wq n k := by simp [wq]; omega
  have hedge := hv.2.2 es[t] (List.getElem_mem ht)
  have hh : 4 * (t + 1) - 1 ≤ wd es := by simp [wd]; omega
  rw [anc_test n k es hv ht hqw, testJobs_probe n k es hv t _ hq]
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · interval_cases q
    · rw [probes_zero]
      exact ⟨_, _, by omega, hh, Or.inl rfl⟩
    · rw [probes_one]
      exact ⟨_, _, hedge.2, hh, Or.inl rfl⟩
  · exact ⟨0, 0, by have := (valid_b n k es hv).2; omega, Nat.zero_le _,
      Or.inr (probes_fixed n k es t _ h2)⟩

private theorem anc_props (hv : Valid n k es) (j : ℕ) :
    (∀ i ∈ anc n k es j, i < j) ∧ (∀ i ∈ anc n k es j, ∀ x ∈ anc n k es i, x ∈ anc n k es j) ∧
      (∀ x ∈ anc n k es j, ∀ y ∈ anc n k es j, x < y → x ∈ anc n k es y) := by
  have hcb : n * wd es + es.length * wq n k ≤ closeBase n k es := by simp [closeBase]
  rcases index_cases n k es hv j with ⟨v, h, hvn, hh, rfl⟩ | ⟨t, i, ht, hi, rfl⟩ | ⟨hj, hj'⟩ |
    ⟨c, hc, rfl⟩ | hj
  · rw [anc_spine n k es hvn hh]
    obtain ⟨-, h2, h3⟩ := spine_anc_props n k es hvn hh.le
    refine ⟨fun i hi => ?_, h2, h3⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    simp only [spine]
    have := List.mem_range.mp ha
    omega
  · have hbase : n * wd es ≤ testBase n k es t := by simp [testBase_eq]
    rcases Nat.lt_or_ge i (ws n k) with hiw | hiw
    · obtain ⟨v, h, hvn, hh, he | he⟩ := probe_anc n k es hv ht hiw
      · rw [he]
        obtain ⟨h1, h2, h3⟩ := spine_anc_props n k es hvn hh
        exact ⟨fun x hx => (h1 x hx).trans_le (hbase.trans (Nat.le_add_right _ _)), h2, h3⟩
      · simp [he]
    · rcases Nat.lt_or_ge i (2 * ws n k) with hi2 | hi2
      · -- a starter: the probe's ancestors and the probe
        obtain ⟨q, rfl⟩ : ∃ q, i = ws n k + q := ⟨i - ws n k, by omega⟩
        have hq : q < ws n k := by omega
        have hqw : q < wq n k := by simp [wq]; omega
        have hs : anc n k es (testBase n k es t + (ws n k + q)) =
            anc n k es (testBase n k es t + q) ++ [testBase n k es t + q] := by
          obtain ⟨x, hx⟩ : ∃ x, (probes n k es t es[t])[q]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by rw [length_probes n k es hv t es[t]]; exact hq)⟩
          rw [anc_test n k es hv ht hi, testJobs_starter n k es hv t _ hq,
            anc_test n k es hv ht hqw, testJobs_probe n k es hv t _ hq, hx]
          rfl
        have hpos := ws_pos n k
        obtain ⟨v, h, hvn, hh, he | he⟩ := probe_anc n k es hv ht hq
        · obtain ⟨h1, h2, h3⟩ := spine_anc_props n k es hvn hh
          rw [hs, he]
          refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy hxy => ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact (h1 x hx).trans_le (by omega)
            · rw [List.mem_singleton.mp hx]; omega
          · rcases List.mem_append.mp hx with hx | hx
            · exact List.mem_append_left _ (h2 x hx y hy)
            · rw [List.mem_singleton.mp hx, he] at hy
              exact List.mem_append_left _ hy
          · rcases List.mem_append.mp hy with hy | hy
            · rcases List.mem_append.mp hx with hx | hx
              · exact h3 x hx y hy hxy
              · rw [List.mem_singleton.mp hx] at hxy
                have := h1 y hy
                omega
            · obtain rfl := List.mem_singleton.mp hy
              rw [he]
              rcases List.mem_append.mp hx with hx | hx
              · exact hx
              · rw [List.mem_singleton.mp hx] at hxy; omega
        · rw [hs, he]
          simp only [List.nil_append, List.mem_singleton]
          refine ⟨fun x hx => by rw [hx]; omega, fun x hx y hy => ?_, fun x hx y hy hxy => ?_⟩
          · rw [hx, he] at hy; simp at hy
          · rw [hx, hy] at hxy; omega
      · rw [anc_test n k es hv ht hi, testJobs_rest n k es hv t _ hi2]
        simp
  · simp [anc_gap n k es hv hj hj']
  · rw [anc_close n k es hv hc]
    split_ifs with hcn
    · obtain ⟨h1, h2, h3⟩ := spine_anc_props n k es hcn le_rfl
      exact ⟨fun x hx => (h1 x hx).trans_le (by omega), h2, h3⟩
    · simp
  · simp [anc_out n k es hj]

private theorem mem_arcs {i j : ℕ} :
    (i, j) ∈ arcs n k es ↔ j < (jobs n k es).length ∧ i ∈ anc n k es j := by
  simp only [arcs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, anc]
  constructor
  · rintro ⟨j', hj', i', hi', rfl, rfl⟩
    exact ⟨hj', hi'⟩
  · rintro ⟨hj, hi⟩
    exact ⟨j, hj, i, hi, rfl, rfl⟩

private theorem length_rel : (rel n k es).length = (jobs n k es).length := by simp [rel]

/-! #### Release dates at given indices -/

private theorem get_of_getElem? {l : List ℕ} (j : Fin l.length) {x : ℕ} (h : l[(j : ℕ)]? = some x) :
    l.get j = x := by
  rw [List.getElem?_eq_getElem j.isLt] at h
  exact Option.some.inj h

private theorem rel_getElem? (j : ℕ) : (rel n k es)[j]? = ((jobs n k es)[j]?).map Prod.fst := by
  simp [rel]

private theorem rel_starter (hv : Valid n k es) {t q : ℕ} (ht : t < es.length) (hq : q < ws n k) :
    (rel n k es)[testBase n k es t + (ws n k + q)]? = some (wall n k t + 1) := by
  obtain ⟨x, hx⟩ : ∃ x, (probes n k es t es[t])[q]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by rw [length_probes n k es hv t es[t]]; exact hq)⟩
  rw [rel_getElem?, jobs_test n k es hv ht (by simp [wq]; omega),
    testJobs_starter n k es hv t _ hq, hx]
  rfl

private theorem rel_close (hv : Valid n k es) {c : ℕ} (hc : c < wr n k) :
    (rel n k es)[closeBase n k es + c]? = some (wK0 n k es) := by
  rw [rel_getElem?, jobs_close n k es hv hc]
  rfl

/-! #### Well-formedness -/

private theorem arcs_wellFormed (hv : Valid n k es) :
    PrecedenceWellFormed (rel n k es).length (arcs n k es) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨hj, hi⟩ := (mem_arcs n k es).mp hq
    rw [length_rel]
    exact ⟨((anc_props n k es hv q.2).1 _ hi).trans hj, hj⟩
  · refine { irrefl := fun a h => ?_, trans := fun a b c hab hbc => ?_ }
    · have h' := ((mem_arcs n k es).mp h).2
      exact lt_irrefl _ ((anc_props n k es hv _).1 _ h')
    · have h1 := ((mem_arcs n k es).mp hab).2
      obtain ⟨hc, h2⟩ := (mem_arcs n k es).mp hbc
      exact (mem_arcs n k es).mpr ⟨hc, (anc_props n k es hv _).2.1 _ h2 _ h1⟩

private theorem arcs_outForest (hv : Valid n k es) :
    ∀ j x y, ImmediateSuccessor (wallShop n k es) x j →
      ImmediateSuccessor (wallShop n k es) y j → x = y := by
  intro j x y hx hy
  obtain ⟨hxj, hxmin⟩ := hx
  obtain ⟨hyj, hymin⟩ := hy
  have hx' := ((mem_arcs n k es).mp hxj).2
  have hy' := ((mem_arcs n k es).mp hyj).2
  have hxl : (x : ℕ) < (jobs n k es).length := by
    have := x.isLt
    simpa [wallShop, DisjointPools.shop, rel] using this
  have hyl : (y : ℕ) < (jobs n k es).length := by
    have := y.isLt
    simpa [wallShop, DisjointPools.shop, rel] using this
  by_contra hne
  have hne' : (x : ℕ) ≠ y := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with h | h
  · exact hxmin y ⟨(mem_arcs n k es).mpr ⟨hyl, (anc_props n k es hv _).2.2 _ hx' _ hy' h⟩, hyj⟩
  · exact hymin x ⟨(mem_arcs n k es).mpr ⟨hxl, (anc_props n k es hv _).2.2 _ hy' _ hx' h⟩, hxj⟩

private theorem rel_ne_nil (hv : Valid n k es) : rel n k es ≠ [] := by
  have hn : 0 < n := by
    obtain ⟨-, hb, -⟩ := hv
    have := max_le_iff.mp hb
    omega
  have h := jobs_spine n k es (v := 0) (h := 0) hn (by simp [wd])
  intro he
  simp only [rel, List.map_eq_nil_iff] at he
  rw [he] at h
  simp at h

private theorem wellFormed_wallShop (hv : Valid n k es) : WellFormed (wallShop n k es) := by
  refine DisjointPools.wellFormed (by simp [sizes]) (fun c hc => ?_) (rel_ne_nil n k es hv)
    (arcs_wellFormed n k es hv) (arcs_outForest n k es hv)
  obtain ⟨-, hb, -⟩ := hv
  simp only [sizes, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
  rcases hc with ⟨-, rfl⟩ | rfl
  · exact Nat.one_pos
  · simp only [wb]
    omega

/-! #### Soundness: a slot plan gives an independent set -/

-- The walls whose suffix cut is tight.
private def walls : List ℕ :=
  wp n k :: ((List.range es.length).flatMap fun t => [wall n k t, wall n k t + wr n k]) ++
    [wK0 n k es]

private def work (w : ℕ) (L : List (ℕ × List ℕ)) :=
  (L.map fun q => wp n k - (w - q.1)).sum

private theorem work_flat {α : Type} (w : ℕ) (L : List α) (f : α → List (ℕ × List ℕ)) :
    work n k w (L.flatMap f) = (L.map fun x => work n k w (f x)).sum := by
  induction L with
  | nil => simp [work]
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [work]

private theorem sum_tail (a m j : ℕ) (hj : j ≤ m) :
    ((List.range m).map fun i => if j ≤ i then a else 0).sum = (m - j) * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.sum_range_succ]
    by_cases h : j ≤ m
    · rw [ih h, ite_eq_left h, show m + 1 - j = (m - j) + 1 by omega, Nat.succ_mul]
    · have e : ((List.range m).map fun i => if j ≤ i then a else 0) =
          (List.range m).map fun _ => (0 : ℕ) := by
        apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        exact ite_eq_right (by omega)
      rw [e, ite_eq_right h]
      simp [show m + 1 - j = 0 by omega]

private theorem single_term (a m j : ℕ) (hj : j < m ∨ a = 0) :
    ((List.range m).map fun i => if i = j then a else 0).sum = a := by
  rw [← List.sum_toFinset _ List.nodup_range]
  by_cases h : j < m
  · simp [h]
  · simp [hj.resolve_left h]

private theorem work_spines (w q : ℕ) (h : q ≤ wd es)
    (hl : q * wr n k ≤ w + 1) (hu : w ≤ q * wr n k) :
    work n k w (spineJobs n k es) = n * ((wd es - q) * wp n k) := by
  have e (v : ℕ) : work n k w ((List.range (wd es)).map fun i =>
      (i * wr n k, (List.range i).map (spine es v))) = (wd es - q) * wp n k := by
    rw [← sum_tail _ _ _ h, work, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    change wp n k - (w - i * wr n k) = _
    by_cases hi : q ≤ i
    · rw [ite_eq_left hi, Nat.sub_eq_zero_of_le (hu.trans (Nat.mul_le_mul_right _ hi)),
        Nat.sub_zero]
    · have hb := Nat.mul_le_mul_right (wr n k) (show i + 1 ≤ q by omega)
      rw [Nat.succ_mul] at hb
      have hr : wr n k = wp n k + 1 := rfl
      rw [ite_eq_right hi]
      omega
  rw [spineJobs, work_flat]
  simp only [e, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]

-- At the first wall the probes contribute nothing and the crossing jobs contribute half.
-- At the second wall the entire test contributes nothing.
private theorem work_test (hv : Valid n k es) (w j d t : ℕ) (e : ℕ × ℕ)
    (hd : d ≤ 1) (hdj : d ≤ j)
    (hw : w + d * wr n k + (if j = 0 then 1 else 0) = (4 * j + 1) * wr n k) :
    work n k w (testJobs n k es t e) =
      (if j ≤ t then (2 * ws n k + 5 * wb n k) * wp n k else 0) +
      (if t = j - 1 then d * ((ws n k + 4 * wb n k) * wp n k) else 0) := by
  have hb : k + 1 ≤ wb n k := (le_max_right _ _).trans hv.2.1
  have hs : 2 + (wb n k - k - 1) = ws n k := by unfold ws; omega
  have hr : wr n k = wp n k + 1 := rfl
  have hp : wp n k = 6 * wb n k := rfl
  have hw0 : wr n k ≤ wall n k t := by
    unfold wall
    exact Nat.le_mul_of_pos_left _ (by omega)
  have aux : work n k w (testJobs n k es t e) =
      (wp n k - (w - (wall n k t - wr n k))) + (wp n k - (w - (wall n k t - wr n k))) +
      (wb n k - k - 1) * (wp n k - (w - (wall n k t - wr n k + 1))) +
      ws n k * (wp n k - (w - (wall n k t + 1))) +
      2 * wb n k * (wp n k - (w - (wall n k t - 3 * wb n k))) +
      3 * wb n k * (wp n k - (w - wall n k t)) := by
    simp only [work, testJobs, probes, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_const', List.map_replicate, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.sum_replicate, smul_eq_mul,
      List.length_zipIdx, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, hs]
  rw [aux]
  by_cases hjt : j ≤ t
  · have hwall : w + wr n k ≤ wall n k t := by
      have h := Nat.mul_le_mul_right (wr n k) (show 4*j+2 ≤ 4*(t+1) by omega)
      rw [show 4*j+2 = (4*j+1)+1 by omega, Nat.succ_mul] at h
      unfold wall
      omega
    have zero : (if t = j - 1 then d * ((ws n k + 4 * wb n k) * wp n k) else 0) = 0 := by
      split
      · rw [show d = 0 by omega, zero_mul]
      · rfl
    rw [ite_eq_left hjt, zero, show w - (wall n k t - wr n k) = 0 by omega,
      show w - (wall n k t - wr n k + 1) = 0 by omega, show w - (wall n k t + 1) = 0 by omega,
      show w - (wall n k t - 3 * wb n k) = 0 by omega, show w - wall n k t = 0 by omega]
    simp only [Nat.sub_zero, ← hs]
    ring
  rw [ite_eq_right hjt, zero_add]
  rw [ite_eq_right (show j ≠ 0 by omega), add_zero, Nat.add_mul, Nat.one_mul] at hw
  by_cases hc : t = j - 1 ∧ d = 1
  · obtain ⟨ht, hd'⟩ := hc
    have hw' : w = wall n k t := by
      unfold wall
      rw [show t + 1 = j by omega]
      rw [hd', one_mul] at hw
      omega
    rw [ite_eq_left ht, hd', one_mul, hw',
      show wp n k - (wall n k t - (wall n k t - wr n k)) = 0 by omega,
      show wp n k - (wall n k t - (wall n k t - wr n k + 1)) = 0 by omega,
      show wp n k - (wall n k t - (wall n k t - 3 * wb n k)) = 3 * wb n k by omega,
      Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.sub_self, hp]
    simp only [Nat.sub_zero]
    ring
  · have hpre : wall n k t + wr n k ≤ w := by
      unfold wall
      have h := Nat.mul_le_mul_right (wr n k) (show 4*(t+1)+d ≤ 4*j by omega)
      rw [Nat.add_mul] at h
      omega
    have zero : (if t = j - 1 then d * ((ws n k + 4 * wb n k) * wp n k) else 0) = 0 := by
      split
      · rw [show d = 0 by omega, zero_mul]
      · rfl
    rw [zero, show wp n k - (w - (wall n k t - wr n k)) = 0 by omega,
      show wp n k - (w - (wall n k t - wr n k + 1)) = 0 by omega,
      show wp n k - (w - (wall n k t + 1)) = 0 by omega,
      show wp n k - (w - (wall n k t - 3 * wb n k)) = 0 by omega,
      show wp n k - (w - wall n k t) = 0 by omega]
    simp

private theorem work_tests (hv : Valid n k es) (w j d : ℕ) (hj : j ≤ es.length)
    (hd : d ≤ 1) (hdj : d ≤ j)
    (hw : w + d * wr n k + (if j = 0 then 1 else 0) = (4 * j + 1) * wr n k) :
    work n k w (es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1) =
      (es.length - j) * ((2 * ws n k + 5 * wb n k) * wp n k) +
      d * ((ws n k + 4 * wb n k) * wp n k) := by
  let f (t : ℕ) := (if j ≤ t then (2 * ws n k + 5 * wb n k) * wp n k else 0) +
    (if t = j - 1 then d * ((ws n k + 4 * wb n k) * wp n k) else 0)
  rw [work_flat]
  have h : (es.zipIdx.map fun q => work n k w (testJobs n k es q.2 q.1)) =
      (es.zipIdx.map Prod.snd).map f := by
    rw [List.map_map]
    exact List.map_congr_left fun q _ => work_test n k es hv w j d q.2 q.1 hd hdj hw
  rw [h, List.zipIdx_map_snd, ← List.range_eq_range']
  unfold f
  rw [List.sum_map_add, sum_tail _ _ _ hj, single_term]
  by_cases h0 : j = 0
  · exact Or.inr (by rw [show d = 0 by omega, zero_mul])
  · exact Or.inl (by omega)

-- Each full gap contributes the same number of fillers, except for the two ends.
private def gapSize := 3 * wr n k - 3 * n - ws n k - wb n k

private theorem gap_size_eq (hv : Valid n k es) {h : ℕ} (hh : h ≤ es.length) :
    gapCount n k es h = gapSize n k + (if h = 0 then 1 else 0) +
      (if h = es.length then ws n k + wb n k + 1 else 0) := by
  have hb : k + 1 ≤ wb n k := (le_max_right _ _).trans hv.2.1
  have hn : n = wb n k + k := by unfold wb at *; omega
  have hr : wr n k = wp n k + 1 := rfl
  have hp : wp n k = 6 * wb n k := rfl
  have hs : ws n k = wb n k - k + 1 := rfl
  unfold gapCount gapEnd gapStart gapSize
  rcases hh.eq_or_lt with h | h
  · subst h
    simp only [lt_self_iff_false, ↓reduceIte, wK0, wd, Nat.add_mul, Nat.one_mul]
    split
    · rename_i h0; rw [h0, mul_zero, zero_mul]; omega
    · omega
  · simp only [h, h.ne, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    split
    · rename_i h0; rw [h0, mul_zero, zero_mul]; omega
    · omega

private theorem work_gaps (hv : Valid n k es) (w j d : ℕ) (hj : j ≤ es.length)
    (hd : d ≤ 1) (hdj : d ≤ j)
    (hw : w + d * wr n k + (if j = 0 then 1 else 0) = (4 * j + 1) * wr n k) :
    work n k w (gapJobs n k es) =
      (es.length + 1 - j) * (gapSize n k * wp n k) +
      (if j = 0 then wp n k else 0) + (ws n k + wb n k + 1) * wp n k := by
  have hr : wr n k = wp n k + 1 := rfl
  have hlow : 4 * j * wr n k ≤ w := by
    by_cases hj0 : j = 0
    · simp [hj0]
    rw [ite_eq_right hj0, Nat.add_mul, one_mul] at hw
    have h := Nat.mul_le_mul_right (wr n k) hd
    rw [one_mul] at h
    omega
  rw [gapJobs, work_flat]
  have hmap (i : ℕ) (hi : i ∈ List.range (es.length + 1)) :
      work n k w (List.replicate (gapCount n k es i) (gapStart n k i, [])) =
        (if j ≤ i then gapSize n k * wp n k else 0) +
        (if i = 0 then (if j = 0 then wp n k else 0) else 0) +
        (if i = es.length then (ws n k + wb n k + 1) * wp n k else 0) := by
    have hi' := List.mem_range.mp hi
    simp only [work, List.map_replicate, List.sum_replicate, smul_eq_mul]
    by_cases hji : j ≤ i
    · have h : w ≤ gapStart n k i := by
        unfold gapStart
        split
        · have hj0 : j = 0 := by omega
          simp only [hj0, show d = 0 by omega, zero_mul, mul_zero, zero_add, one_mul,
            ↓reduceIte] at hw
          omega
        · exact le_trans (by omega : w ≤ (4 * j + 1) * wr n k)
            (Nat.mul_le_mul_right _ (by omega))
      rw [gap_size_eq n k es hv (show i ≤ es.length by omega), Nat.sub_eq_zero_of_le h,
        Nat.sub_zero, ite_eq_left hji, add_mul, add_mul]
      split_ifs <;> simp_all only [one_mul, zero_mul, add_zero, zero_add] <;> omega
    · have h : gapStart n k i + wp n k ≤ w := by
        have h := Nat.mul_le_mul_right (wr n k) (show (4*i+1)+1 ≤ 4*j by omega)
        rw [Nat.succ_mul] at h
        unfold gapStart
        split
        · rename_i hz; rw [hz, mul_zero, zero_add, one_mul] at h; omega
        · omega
      rw [ite_eq_right hji, ite_eq_right (show j ≠ 0 by omega),
        ite_eq_right (show i ≠ es.length by omega),
        show wp n k - (w - gapStart n k i) = 0 by omega]
      simp
  rw [List.map_congr_left hmap, List.sum_map_add, List.sum_map_add,
    sum_tail _ _ _ (show j ≤ es.length + 1 by omega), single_term _ _ 0 (Or.inl (by omega)),
    single_term _ _ es.length (Or.inl (by omega))]

-- Count from the wall after j tests (d = 0) or one row earlier (d = 1).
-- For j = 0 the initial wall sits one slot before the end of row zero.
private theorem work_total (hv : Valid n k es) (w j d : ℕ) (hj : j ≤ es.length)
    (hd : d ≤ 1) (hdj : d ≤ j)
    (hw : w + d * wr n k + (if j = 0 then 1 else 0) = (4 * j + 1) * wr n k) :
    work n k w (spineJobs n k es ++ es.zipIdx.flatMap (fun q => testJobs n k es q.2 q.1) ++
      gapJobs n k es) = wp n k * (wK0 n k es - w) := by
  let q := 4 * j + 1 - d
  have qd : q + d = 4 * j + 1 := by unfold q; omega
  have hq : q ≤ wd es := by unfold wd; omega
  have hq' : w + (if j = 0 then 1 else 0) = q * wr n k := by
    rw [← qd, Nat.add_mul] at hw
    omega
  have append (x y) : work n k w (x ++ y) = work n k w x + work n k w y := by
    simp [work]
  have heps : (if j = 0 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  rw [append, append, work_spines n k es w q hq (by omega) (by omega),
    work_tests n k es hv w j d hj hd hdj hw, work_gaps n k es hv w j d hj hd hdj hw]
  have hb : k + 1 ≤ wb n k := (le_max_right _ _).trans hv.2.1
  have hn : n = wb n k + k := by unfold wb at *; omega
  have hr : wr n k = wp n k + 1 := rfl
  have hp : wp n k = 6 * wb n k := rfl
  have hs : ws n k = wb n k - k + 1 := rfl
  have balance : gapSize n k + 3*n + ws n k + wb n k = 3 * wr n k := by
    unfold gapSize; omega
  have row : n + ws n k + 4 * wb n k = wr n k := by omega
  have diff : wd es - q = 4 * (es.length - j) + 3 + d := by unfold wd; omega
  have rem : wK0 n k es - w = (wd es - q) * wr n k + 1 + (if j = 0 then 1 else 0) := by
    unfold wK0
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (wr n k) hq
    omega
  rw [rem, diff, show es.length + 1 - j = es.length - j + 1 by omega]
  have factor : (if j = 0 then wp n k else 0) = (if j = 0 then 1 else 0) * wp n k := by
    split <;> simp
  rw [factor]
  have key : 4*n + (2*ws n k + 5*wb n k) + gapSize n k = 4 * wr n k := by omega
  calc
    _ = ((es.length - j) * (4*n + (2*ws n k + 5*wb n k) + gapSize n k) +
        (gapSize n k + 3*n + ws n k + wb n k) + d * (n + ws n k + 4 * wb n k) +
        1 + (if j = 0 then 1 else 0)) * wp n k := by ring
    _ = _ := by rw [key, balance, row]; ring

-- No jobs other than the closing jobs contribute at the start of the closing block.
private theorem work_K0 :
    work n k (wK0 n k es) (spineJobs n k es ++
      es.zipIdx.flatMap (fun q => testJobs n k es q.2 q.1) ++ gapJobs n k es) = 0 := by
  let L := spineJobs n k es ++ es.zipIdx.flatMap (fun q => testJobs n k es q.2 q.1) ++
    gapJobs n k es
  have hr : wr n k = wp n k + 1 := rfl
  have end_le {i : ℕ} (hi : i < wd es) : i * wr n k + wr n k < wK0 n k es := by
    rw [← Nat.succ_mul, wK0]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right (wr n k) hi)
  have h (q : ℕ × List ℕ) (hq : q ∈ L) : q.1 + wp n k ≤ wK0 n k es := by
    simp only [L, List.mem_append, spineJobs, List.mem_flatMap, List.mem_range, List.mem_map,
      gapJobs, List.mem_replicate] at hq
    rcases hq with ((⟨v, _, i, hi, rfl⟩ | ⟨⟨e, t⟩, ht, hq⟩) | ⟨i, hi, _, rfl⟩)
    · exact (Nat.add_le_add_left (show wp n k ≤ wr n k by omega) _).trans (end_le hi).le
    · have ht' := (List.mem_zipIdx ht).2.1
      have he : wall n k t + wr n k < wK0 n k es := end_le (by unfold wd; omega)
      have hq' : q.1 ≤ wall n k t + 1 := by
        simp only [testJobs, probes, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_replicate, List.mem_map] at hq
        rcases hq with (((((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
          dsimp <;> omega
      omega
    · change gapStart n k i + wp n k ≤ _
      have he := end_le (i := 4*i+1) (by unfold wd; omega)
      have he0 := end_le (i := 1) (by unfold wd; omega)
      rw [one_mul] at he0
      unfold gapStart
      split <;> omega
  have h0 : (L.map fun q => wp n k - (wK0 n k es - q.1)) = L.map fun _ => (0 : ℕ) := by
    apply List.map_congr_left
    intro q hq
    have := h q hq
    omega
  change (L.map fun q => wp n k - (wK0 n k es - q.1)).sum = 0
  rw [h0]
  simp

-- Compulsory `A` work after each wall fills the `A` capacity there.
private theorem cut_tight (hv : Valid n k es) {w : ℕ} (hw : w ∈ walls n k es) :
    ((rel n k es).map fun x => wp n k - (w - x)).sum = wp n k * (wK n k es - w) := by
  let L := spineJobs n k es ++ es.zipIdx.flatMap (fun q => testJobs n k es q.2 q.1) ++
    gapJobs n k es
  have h : work n k w L = wp n k * (wK0 n k es - w) ∧ w ≤ wK0 n k es := by
    have ends (j d : ℕ) (hj : j ≤ es.length) (hd : d ≤ 1) (hdj : d ≤ j)
        (e : w + d * wr n k + (if j = 0 then 1 else 0) = (4 * j + 1) * wr n k) :
        work n k w L = wp n k * (wK0 n k es - w) ∧ w ≤ wK0 n k es := by
      refine ⟨work_total n k es hv w j d hj hd hdj e, ?_⟩
      have := Nat.mul_le_mul_right (wr n k) (show 4*j+1 ≤ wd es by unfold wd; omega)
      unfold wK0; omega
    simp only [walls, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hw
    rcases hw with (h | ⟨t, ht, ht' | ht'⟩) | h
    · exact ends 0 0 (by omega) (by omega) (by omega) (by simp [h, wr])
    · exact ends (t+1) 1 ht (by omega) (by omega) (by simp [ht', wall, Nat.add_mul])
    · exact ends (t+1) 0 ht (by omega) (by omega) (by simp [ht', wall, Nat.add_mul])
    · subst w
      exact ⟨by simpa [L] using work_K0 n k es, le_rfl⟩
  have hclose : work n k w (closeJobs n k es) = wr n k * wp n k := by
    simp [work, closeJobs, Function.comp_def, List.map_const', Nat.sub_eq_zero_of_le h.2]
  have hp : work n k w (L ++ closeJobs n k es) = work n k w L + work n k w (closeJobs n k es) := by
    simp [work]
  rw [rel, List.map_map]
  change work n k w (L ++ closeJobs n k es) = _
  have end_eq : wK n k es - w = wK0 n k es - w + wr n k := by unfold wK; omega
  rw [hp, h.1, hclose, end_eq, Nat.mul_add, mul_comm (wr n k)]

private def Tight (p : ℕ) (rel : List ℕ) (K W : ℕ) : Prop :=
  (rel.map fun x => p - (W - x)).sum = p * (K - W)

section

variable {p b K W : ℕ} {rel : List ℕ} {arcs : List (ℕ × ℕ)}
  {α : Fin rel.length → Finset ℕ} {β : Fin rel.length → ℕ}

-- Count the singleton-stage work in the suffix twice, first by job and then by slot.
private theorem window_cut (h : IsSlotPlan p b rel arcs K α β) (W : ℕ) :
    ∑ j, ((α j).filter (W ≤ ·)).card ≤ p * (K - W) := by
  let R (j : Fin rel.length) (x : ℕ) := x ∈ α j
  have heq (j) : (α j).filter (W ≤ ·) = (Finset.Ico W K).filter (· ∈ α j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun hx => ⟨⟨hx.2, (h.2.2.1 j x (Finset.mem_insert_of_mem hx.1)).2⟩, hx.1⟩,
      fun hx => ⟨hx.2, hx.1.1⟩⟩
  calc
    _ = ∑ j, (Finset.bipartiteAbove R (Finset.Ico W K) j).card :=
      Finset.sum_congr rfl fun j _ => congrArg Finset.card (heq j)
    _ = ∑ x ∈ Finset.Ico W K, (Finset.bipartiteBelow R Finset.univ x).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _x ∈ Finset.Ico W K, p := Finset.sum_le_sum fun x _ => h.2.2.2.2.1 x
    _ = _ := by simp [Nat.mul_comm]

private theorem exact_after (h : IsSlotPlan p b rel arcs K α β) (ht : Tight p rel K W)
    (j : Fin rel.length) : ((α j).filter (W ≤ ·)).card = p - (W - rel.get j) := by
  let need (i) := p - (W - rel.get i)
  let used (i) := ((α i).filter (W ≤ ·)).card
  have hle (i) (_hi : i ∈ Finset.univ) : need i ≤ used i := by
    have sub : ((α i).filter fun x => ¬ W ≤ x) ⊆ Finset.Ico (rel.get i) W := by
      intro x hx
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Ico.mpr ⟨(h.2.2.1 i x (Finset.mem_insert_of_mem hm)).1, lt_of_not_ge hl⟩
    have hcard := Finset.card_le_card sub
    rw [Nat.card_Ico] at hcard
    have he := Finset.card_filter_add_card_filter_not (s := α i) (W ≤ ·)
    rw [h.1 i] at he
    unfold need used
    omega
  have hsum : ∑ i, need i = p * (K - W) := by
    unfold Tight at ht
    rw [← List.ofFn_get rel, List.map_ofFn, List.sum_ofFn] at ht
    exact ht
  have heq : ∑ i, need i = ∑ i, used i :=
    le_antisymm (Finset.sum_le_sum hle) ((window_cut h W).trans_eq hsum.symm)
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _)).symm

private theorem before_wall (h : IsSlotPlan p b rel arcs K α β) (ht : Tight p rel K W)
    {j : Fin rel.length} (hr : rel.get j + p ≤ W) : ∀ x ∈ α j, x < W := by
  have he := exact_after h ht j
  rw [show p - (W - rel.get j) = 0 by omega, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at he
  exact fun x hx => lt_of_not_ge (he hx)

-- All p singleton slots of the starter are forced into [W+1,W+p+1).
private theorem starter_pin (h : IsSlotPlan p b rel arcs K α β) (hp : 0 < p)
    (ht : Tight p rel K (W + (p + 1))) {i j : Fin rel.length} (hij : Prec arcs i j)
    (hr : rel.get j = W + 1) : β i ≤ W := by
  have sub : α j ⊆ Finset.Ico (β i + 1) (W + (p + 1)) := by
    intro x hx
    exact Finset.mem_Ico.mpr ⟨h.2.2.2.1 i j hij _ (Finset.mem_insert_self _ _)
      x (Finset.mem_insert_of_mem hx), before_wall h ht (by omega) x hx⟩
  have he := Finset.card_le_card sub
  rw [h.1 j, Nat.card_Ico] at he
  omega

private theorem forced_B (h : IsSlotPlan p b rel arcs K α β) (ht : Tight p rel K W)
    {i : Fin rel.length} (hr : rel.get i + p ≤ W)
    (hstart : ∀ x ∈ insert (β i) (α i), W - p ≤ x) (hend : β i ≤ W) : β i = W := by
  by_contra hne
  have sub : insert (β i) (α i) ⊆ Finset.Ico (W - p) W := by
    intro x hx
    refine Finset.mem_Ico.mpr ⟨hstart _ hx, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact before_wall h ht hr _ hx
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (h.2.1 i), h.1 i, Nat.card_Ico] at hc
  omega

variable {n k d : ℕ} {S : ℕ → ℕ → Fin rel.length}

-- A job takes at least p + 1 slots, regardless of the order of its operations.
private theorem slot_span (h : IsSlotPlan p b rel arcs K α β) {i : Fin rel.length}
    {a c : ℕ} (hlo : ∀ x ∈ insert (β i) (α i), a ≤ x)
    (hhi : ∀ x ∈ insert (β i) (α i), x < c) : a + (p + 1) ≤ c := by
  have sub : insert (β i) (α i) ⊆ Finset.Ico a c :=
    fun x hx => Finset.mem_Ico.mpr ⟨hlo x hx, hhi x hx⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (h.2.1 i), h.1 i, Nat.card_Ico] at hc
  omega

private theorem propagate (h : IsSlotPlan p b rel arcs K α β) {i j : Fin rel.length}
    {a : ℕ} (hij : Prec arcs i j) (hlo : ∀ x ∈ insert (β i) (α i), a ≤ x) :
    ∀ y ∈ insert (β j) (α j), a + (p + 1) ≤ y :=
  fun y hy => slot_span h hlo fun x hx => h.2.2.2.1 i j hij x hx y hy

-- Include one closing job as row d: it enforces the deadline on row d - 1.
private theorem spine_deadline (h : IsSlotPlan p b rel arcs K α β)
    (hK : K = (d + 1) * (p + 1) + 1) {v : ℕ}
    (hs : ∀ i < d, Prec arcs (S v i) (S v (i + 1))) {i : ℕ} (hi : i ≤ d) :
    ∀ x ∈ insert (β (S v i)) (α (S v i)), x < (i + 1) * (p + 1) + 1 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro x hx
    exact (h.2.2.1 _ x hx).2.trans_eq hK
  | of_succ i hi ih =>
    intro x hx
    have hl := slot_span h (a := x + 1)
      (fun y hy => h.2.2.2.1 _ _ (hs i hi) x hx y hy) ih
    rw [Nat.succ_mul (i + 1)] at hl
    omega

private theorem root_slots (h : IsSlotPlan p b rel arcs K α β)
    (ht : Tight p rel K p) {j : Fin rel.length} (hr : rel.get j = 0) (hu : β j < p + 2) :
    β j = p ∨ β j = p + 1 := by
  have sub : α j ⊆ Finset.range p :=
    fun x hx => Finset.mem_range.mpr (before_wall h ht (by omega) x hx)
  have he : α j = Finset.range p := Finset.eq_of_subset_of_card_le sub (by simp [h.1 j])
  have hl := h.2.1 j
  rw [he, Finset.mem_range] at hl
  omega

private theorem card_late (h : IsSlotPlan p b rel arcs K α β) (hn : b + k = n)
    (hroot : ℕ → Fin rel.length) (hinj : Set.InjOn hroot ↑(Finset.range n))
    (ht : ∀ v < n, β (hroot v) = p ∨ β (hroot v) = p + 1) :
    k ≤ ((Finset.range n).filter fun v => β (hroot v) = p + 1).card := by
  have hle : ((Finset.range n).filter fun v => ¬ β (hroot v) = p + 1).card ≤ b := by
    refine le_trans (Finset.card_le_card_of_injOn hroot ?_ ?_) (h.2.2.2.2.2 p)
    · intro v hv
      obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ht v (Finset.mem_range.mp hv)).resolve_right he⟩
    · exact hinj.mono (Finset.filter_subset _ _)
  have he := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun v => β (hroot v) = p + 1)
  rw [Finset.card_range] at he
  omega

private theorem late_spine (h : IsSlotPlan p b rel arcs K α β) {v : ℕ}
    (hs : ∀ i < d, Prec arcs (S v i) (S v (i + 1))) (hl : β (S v 0) = p + 1)
    {i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    ∀ x ∈ insert (β (S v i)) (α (S v i)), i * (p + 1) + 1 ≤ x := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro x hx
    have he := h.2.2.2.1 _ _ (hs 0 hid) _ (Finset.mem_insert_self _ _) x hx
    rw [hl] at he
    simpa using he
  | succ i _ ih =>
    intro x hx
    have he := propagate h (hs i hid) (ih (by omega)) x hx
    rw [Nat.succ_mul]
    omega

-- Two disjoint families forced onto the same B-slot cannot exceed the final pool.
private theorem test_edge (h : IsSlotPlan p b rel arcs K α β) {L : Finset ℕ}
    (hcard : L.card = k) (f : ℕ → Fin rel.length) (g : Fin (b - k + 1) → Fin rel.length)
    (hf : Set.InjOn f ↑L) (hg : Function.Injective g) (hd : ∀ q, ∀ v ∈ L, g q ≠ f v)
    (hfw : ∀ v ∈ L, β (f v) = W) (hgw : ∀ q, β (g q) = W) : False := by
  have dis : Disjoint (L.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨q, -, he⟩ := Finset.mem_image.mp hj'
    exact hd q v hv he
  have sub : L.image f ∪ Finset.univ.image g ⊆ Finset.univ.filter (fun j => β j = W) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hj with hx | hx
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hfw v hv
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
      exact hgw q
  have he := (Finset.card_le_card sub).trans (h.2.2.2.2.2 W)
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn hf, hcard,
    Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at he
  omega

end

private theorem independent_of_layout {p b n k d K : ℕ} {es : List (ℕ × ℕ)}
    {rel : List ℕ} {arcs : List (ℕ × ℕ)} (hp : 0 < p) (hd : 0 < d)
    (hn : b + k = n) (hK : K = (d + 1) * (p + 1) + 1)
    (S : ℕ → ℕ → Fin rel.length)
    (hrel : ∀ v < n, ∀ i < d, rel.get (S v i) = i * (p + 1))
    (hinj : ∀ i < d, Set.InjOn (fun v => S v i) ↑(Finset.range n))
    (hprec : ∀ v < n, ∀ i < d, Prec arcs (S v i) (S v (i + 1)))
    (hroot : Tight p rel K p)
    (htest : ∀ e ∈ es, ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ < d ∧
      let T := ℓ * (p + 1)
      Tight p rel K T ∧ Tight p rel K (T + (p + 1)) ∧
      ∃ P C : Fin (b - k + 1) → Fin rel.length,
        Function.Injective P ∧ (∀ q, ∀ v < n, P q ≠ S v (ℓ - 1)) ∧
        ∀ q, Prec arcs (P q) (C q) ∧ rel.get (C q) = T + 1 ∧
          (rel.get (P q) = T - (p + 1) + 1 ∨
            (rel.get (P q) = T - (p + 1) ∧
              (Prec arcs (S e.1 (ℓ - 2)) (P q) ∨ Prec arcs (S e.2 (ℓ - 2)) (P q)))))
    (h : SlotPlan p b rel arcs K) : Independent n k es := by
  obtain ⟨α, β, h⟩ := (slotPlan_iff _ _ _ _ _).mp h
  have hr (v) (hv : v < n) : β (S v 0) = p ∨ β (S v 0) = p + 1 := by
    apply root_slots h hroot (by simpa using hrel v hv 0 hd)
    have hu := spine_deadline h hK (hprec v hv) (Nat.zero_le d) _ (Finset.mem_insert_self _ _)
    simpa only [Nat.zero_add, Nat.one_mul] using hu
  obtain ⟨L, hL, hk⟩ := Finset.exists_subset_card_eq
    (card_late h hn (fun v => S v 0) (hinj 0 hd) hr)
  have hsub : L ⊆ Finset.range n := hL.trans (Finset.filter_subset _ _)
  have hv {v} (h : v ∈ L) := Finset.mem_range.mp (hsub h)
  have hlate {v} (h : v ∈ L) : β (S v 0) = p + 1 := (Finset.mem_filter.mp (hL h)).2
  refine ⟨L, hsub, hk, fun e he hboth => ?_⟩
  obtain ⟨ℓ, hℓ, hℓd, ht, ht', P, C, hP, hdis, hq⟩ := htest e he
  let T := ℓ * (p + 1)
  have e₁ : (ℓ - 1) * (p + 1) + (p + 1) = T := by
    rw [← Nat.succ_mul, show (ℓ - 1).succ = ℓ by omega]
  have e₂ : (ℓ - 2) * (p + 1) + (p + 1) = (ℓ - 1) * (p + 1) := by
    rw [← Nat.succ_mul, show (ℓ - 2).succ = ℓ - 1 by omega]
  have hr : p + 1 ≤ T := by omega
  refine test_edge (W := T) h hk (fun v => S v (ℓ - 1)) P
    ((hinj _ (by omega)).mono hsub) hP (fun q v h => hdis q v (hv h)) ?_ ?_
  · intro v hvl
    have hrow := hrel v (hv hvl) (ℓ - 1) (by omega)
    apply forced_B h ht (by change _ ≤ T; omega)
    · intro x hx
      have lo := late_spine h (hprec v (hv hvl)) (hlate hvl) (by omega) (by omega) x hx
      change T - p ≤ x
      omega
    · have hu := spine_deadline h hK (hprec v (hv hvl)) (i := ℓ - 1) (by omega) _
        (Finset.mem_insert_self _ _)
      rw [show ℓ - 1 + 1 = ℓ by omega] at hu
      exact Nat.le_of_lt_succ hu
  · intro q
    obtain ⟨harc, hrelease, hprobe⟩ := hq q
    have hl (v) (hvl : v ∈ L) (ha : Prec arcs (S v (ℓ - 2)) (P q)) :
        ∀ x ∈ insert (β (P q)) (α (P q)), T - p ≤ x := by
      intro x hx
      have lo := propagate h ha (late_spine h (hprec v (hv hvl)) (hlate hvl)
        (i := ℓ - 2) (by omega) (by omega)) x hx
      omega
    refine forced_B h ht ?_ ?_ (starter_pin h hp ht' harc hrelease)
    · change rel.get (P q) + p ≤ T
      rcases hprobe with hrf | ⟨hrf, -⟩ <;> rw [hrf] <;> unfold T at * <;> omega
    · rcases hprobe with hrf | ⟨-, ha | ha⟩
      · intro x hx
        have hm := (h.2.2.1 _ x hx).1
        change T - p ≤ x
        rw [hrf] at hm
        unfold T at *
        omega
      · exact hl _ hboth.1 ha
      · exact hl _ hboth.2 ha

-- Use zero only to totalise the index maps off their specified domains.
private def jobAt (hv : Valid n k es) (i : ℕ) : Fin (rel n k es).length :=
  if h : i < (rel n k es).length then ⟨i, h⟩
  else ⟨0, List.length_pos_iff.mpr (rel_ne_nil n k es hv)⟩

private theorem jobAt_data (hv : Valid n k es) {i x : ℕ} {l : List ℕ}
    (he : (jobs n k es)[i]? = some (x, l)) :
    (jobAt n k es hv i).val = i ∧ (rel n k es).get (jobAt n k es hv i) = x ∧
      ∀ j : Fin (rel n k es).length, Prec (arcs n k es) j (jobAt n k es hv i) ↔ j.val ∈ l := by
  have hi : i < (jobs n k es).length := by
    by_contra! hl
    rw [List.getElem?_eq_none hl] at he
    contradiction
  have hval : (jobAt n k es hv i).val = i := by
    rw [jobAt, dite_eq_left (by rw [length_rel]; exact hi)]
  refine ⟨hval, ?_, fun j => ?_⟩
  · apply Option.some.inj
    rw [List.get_eq_getElem, ← List.getElem?_eq_getElem, hval, rel, List.getElem?_map, he]
    rfl
  · rw [Prec, mem_arcs, hval, and_iff_right hi, anc, List.getD_eq_getElem?_getD, he]
    rfl

private theorem probe_data (hv : Valid n k es) {t q : ℕ} (ht : t < es.length)
    (hq : q < ws n k) :
    ∃ x l, (jobs n k es)[testBase n k es t + q]? = some (x, l) ∧
      (jobs n k es)[testBase n k es t + (ws n k + q)]? =
        some (wall n k t + 1, l ++ [testBase n k es t + q]) ∧
      (x = wall n k t - wr n k + 1 ∨
        (x = wall n k t - wr n k ∧
          (l = probeAnc es t es[t].1 ∨ l = probeAnc es t es[t].2))) := by
  have hq' : q < wq n k := by unfold wq; omega
  have hs : ws n k + q < wq n k := by unfold wq; omega
  rw [jobs_test n k es hv ht hq', testJobs_probe n k es hv t es[t] hq,
    jobs_test n k es hv ht hs, testJobs_starter n k es hv t es[t] hq]
  by_cases h0 : q = 0
  · rw [h0, probes_zero]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  by_cases h1 : q = 1
  · rw [h1, probes_one]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have hf : (probes n k es t es[t])[q]? = some (wall n k t - wr n k + 1, []) := by
    have hlen : q - 2 < wb n k - k - 1 := by unfold ws at hq; omega
    rw [probes, List.getElem?_append_right (by simp; omega)]
    simp [hlen]
  rw [hf]
  exact ⟨_, _, rfl, rfl, Or.inl rfl⟩

private theorem independent_of_slotPlan (hv : Valid n k es)
    (hS : SlotPlan (wp n k) (wb n k) (rel n k es) (arcs n k es) (wK n k es)) :
    Independent n k es := by
  let S v i := jobAt n k es hv (if i = wd es then closeBase n k es + v else spine es v i)
  have hb := valid_b n k es hv
  have hn : wb n k + k = n := by unfold wb at *; omega
  have hd : 0 < wd es := by simp [wd]
  have hs {v i : ℕ} (hvn : v < n) (hi : i < wd es) :
      (S v i).val = spine es v i ∧ (rel n k es).get (S v i) = i * wr n k ∧
      ∀ j : Fin (rel n k es).length,
        Prec (arcs n k es) j (S v i) ↔ j.val ∈ (List.range i).map (spine es v) := by
    simp only [S, ite_eq_right hi.ne]
    exact jobAt_data n k es hv (jobs_spine n k es hvn hi)
  refine independent_of_layout (p := wp n k) (b := wb n k) (d := wd es)
    (by unfold wp; omega) hd hn ?_ S (fun _ hvn _ hi => (hs hvn hi).2.1) ?_ ?_ ?_ ?_ hS
  · change wK0 n k es + wr n k = (wd es + 1) * wr n k + 1
    rw [wK0, Nat.succ_mul]
    omega
  · intro i hi v h₁ w h₂ he
    have h₃ := congrArg Fin.val he
    rw [(hs (Finset.mem_range.mp h₁) hi).1, (hs (Finset.mem_range.mp h₂) hi).1,
      spine, spine] at h₃
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h₃)
  · intro v hvn i hi
    have hmem (l : ℕ) (hl : i < l) : (S v i).val ∈ (List.range l).map (spine es v) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hl, (hs hvn hi).1.symm⟩
    rcases lt_or_eq_of_le (show i + 1 ≤ wd es from hi) with hi' | hi'
    · exact ((hs hvn hi').2.2 _).mpr (hmem _ i.lt_succ_self)
    · have hvr : v < wr n k := by unfold wr wp; omega
      have hc := jobs_close n k es hv hvr
      rw [ite_eq_left hvn] at hc
      have he : S v (i + 1) = jobAt n k es hv (closeBase n k es + v) := by
        simp only [S, ite_eq_left hi']
      rw [he]
      exact ((jobAt_data n k es hv hc).2.2 _).mpr (hmem _ hi)
  · exact cut_tight n k es hv (by simp [walls])
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    let ℓ := 4 * (t + 1)
    have hℓ : 3 ≤ ℓ := by unfold ℓ; omega
    have hℓd : ℓ < wd es := by unfold ℓ wd; omega
    have hw : wall n k t ∈ walls n k es ∧ wall n k t + wr n k ∈ walls n k es := by
      have hmem (x : ℕ) (hx : x ∈ [wall n k t, wall n k t + wr n k]) : x ∈ walls n k es := by
        have hflat : x ∈ (List.range es.length).flatMap
            (fun i => [wall n k i, wall n k i + wr n k]) :=
          List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hx⟩
        simp only [walls, List.mem_cons, List.mem_append, hflat, or_true, true_or]
      exact ⟨hmem _ (by simp), hmem _ (by simp)⟩
    let P (q : Fin (wb n k - k + 1)) := jobAt n k es hv (testBase n k es t + q.val)
    let C (q : Fin (wb n k - k + 1)) := jobAt n k es hv (testBase n k es t + (ws n k + q.val))
    have valP (q : Fin (wb n k - k + 1)) : (P q).val = testBase n k es t + q.val := by
      obtain ⟨_, _, hq, -⟩ := probe_data n k es hv ht q.isLt
      exact (jobAt_data n k es hv hq).1
    refine ⟨ℓ, hℓ, hℓd, cut_tight n k es hv hw.1, cut_tight n k es hv hw.2,
      P, C, ?_, ?_, ?_⟩
    · intro i j hij
      have ha : (P i).val = (P j).val := congrArg Fin.val hij
      rw [valP, valP] at ha
      exact Fin.ext (Nat.add_left_cancel ha)
    · intro q v hvn heq
      have hi : ℓ - 1 < wd es := by omega
      have ha : (P q).val = (S v (ℓ - 1)).val := congrArg Fin.val heq
      rw [valP, (hs hvn hi).1, testBase_eq, spine] at ha
      have := lt_block hvn hi
      omega
    · intro q
      obtain ⟨x, l, hP, hC, hcase⟩ := probe_data n k es hv ht q.isLt
      obtain ⟨-, hrP, haP⟩ := jobAt_data n k es hv hP
      obtain ⟨-, hrC, haC⟩ := jobAt_data n k es hv hC
      refine ⟨(haC (P q)).mpr (List.mem_append_right _ (by rw [valP]; simp)), hrC, ?_⟩
      change (rel n k es).get (P q) = wall n k t - wr n k + 1 ∨
        ((rel n k es).get (P q) = wall n k t - wr n k ∧ _)
      have hm {v : ℕ} (hv' : v < n) (hl : l = probeAnc es t v) :
          Prec (arcs n k es) (S v (ℓ - 2)) (P q) := by
        apply (haP _).mpr
        rw [hl]
        exact List.mem_map.mpr ⟨ℓ - 2, List.mem_range.mpr (show ℓ - 2 < ℓ - 1 by omega),
          (hs hv' (show ℓ - 2 < wd es by omega)).1.symm⟩
      have hends := hv.2.2 es[t] (List.getElem_mem ht)
      rcases hcase with hx | ⟨hx, hl | hl⟩
      · exact Or.inl (hrP.trans hx)
      · exact Or.inr ⟨hrP.trans hx, Or.inl (hm (hends.1.trans hends.2) hl)⟩
      · exact Or.inr ⟨hrP.trans hx, Or.inr (hm hends.2 hl)⟩

/-! #### Completeness: an independent set gives a slot plan

The vertices of `S` are late, all others early. Spines follow rows (early: `A` from the row
start, `B` in one inner slot; late: `A` on the inner slots, `B` at the next row start); probes
and starters fill the tests; crossing and ordinary jobs fill slot `T` and the inner slots of the
test row with one `B` hole each; free fillers take the remaining `A` places of each gap
cyclically and a `B` slot greedily. -/

/-! #### The slot plan of an independent set -/

-- Early vertices below `v`: the inner offset of the early spine's `B` operation is one more.
private def plRank (S : Finset ℕ) (v : ℕ) : ℕ := ((Finset.range v).filter (· ∉ S)).card

-- Spine job `(v, h)`: root (`A` on `[0, p)`), late row (shifted by one slot, `B` at the next row
-- start) or early row (`B` at inner offset `1 + rank`).
private def plSpine (S : Finset ℕ) (v h : ℕ) : Finset ℕ × ℕ :=
  if h = 0 then (Finset.range (wp n k), if v ∈ S then wp n k + 1 else wp n k)
  else if v ∈ S then (Finset.Ico (h * wr n k + 1) (h * wr n k + wr n k), h * wr n k + wr n k)
  else ((Finset.Ico (h * wr n k) (h * wr n k + wr n k)).erase (h * wr n k + 1 + plRank S v),
    h * wr n k + 1 + plRank S v)

-- The block after gap `h`: the test row of edge `h`, or the closing block.
private def plAfter (h : ℕ) : ℕ := if h < es.length then wall n k h else wK0 n k es

-- The `c`-th extra `B` operation after gap `h` (fillers of the gap, then the starters before it).
private def plDump (h c : ℕ) : ℕ := plAfter n k es h + 1 + c % wp n k

private def plLate (T : ℕ) : Finset ℕ × ℕ := (Finset.Ico (T - wr n k + 1) T, T)

private def plEnd (S : Finset ℕ) (T z q : ℕ) : Finset ℕ × ℕ :=
  if z ∈ S then plLate n k T
  else ((Finset.Ico (T - wr n k) T).erase (T - wr n k + wb n k + 1 + q),
    T - wr n k + wb n k + 1 + q)

private def plProbes (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) : List (Finset ℕ × ℕ) :=
  [plEnd n k S (wall n k t) e.1 0, plEnd n k S (wall n k t) e.2 1] ++
    List.replicate (wb n k - k - 1) (plLate n k (wall n k t))

-- The half of the test row used by crossing job `i`, and its `B` offset.
private def plHalf (i : ℕ) : ℕ := if i < wb n k then 0 else 3 * wb n k
private def plCrossHole (i : ℕ) : ℕ := plHalf n k i + 2 * wb n k + i % wb n k + 1

private def plCross (T i : ℕ) : Finset ℕ × ℕ :=
  (Finset.Icc (T - 3 * wb n k) T ∪
    (Finset.Ico (T + plHalf n k i + 1) (T + plHalf n k i + 3 * wb n k + 1)).erase
      (T + plCrossHole n k i), T + plCrossHole n k i)

private def plOrdHole (i : ℕ) : ℕ := if i < wb n k then wb n k + i + 1 else 2 * wb n k + i + 1

private def plOrd (T i : ℕ) : Finset ℕ × ℕ :=
  ((Finset.Ico T (T + wr n k)).erase (T + plOrdHole n k i), T + plOrdHole n k i)

private def plTests (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) : List (Finset ℕ × ℕ) :=
  plProbes n k S t e ++
    ((List.range (ws n k)).map fun q => (Finset.Ico (wall n k t + 1) (wall n k t + wr n k),
      plDump n k es (t + 1) (gapCount n k es (t + 1) + q))) ++
    (List.range (2 * wb n k)).map (plCross n k (wall n k t)) ++
    (List.range (3 * wb n k)).map (plOrd n k (wall n k t))

private def plSpines (S : Finset ℕ) : List (Finset ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range (wd es)).map (plSpine n k S v)

private def plTestsAll (S : Finset ℕ) : List (Finset ℕ × ℕ) :=
  es.zipIdx.flatMap fun q => plTests n k es S q.2 q.1

private def plClose : List (Finset ℕ × ℕ) :=
  (List.range (wr n k)).map fun c =>
    ((Finset.Ico (wK0 n k es) (wK0 n k es + wr n k)).erase (wK0 n k es + c), wK0 n k es + c)

-- Free `A` places of slot `x` once spines, tests and closing jobs are placed.
private def plFree (S : Finset ℕ) (x : ℕ) : ℕ :=
  wp n k - (plSpines n k es S ++ plTestsAll n k es S ++ plClose n k es).countP
    (fun q => decide (x ∈ q.1))

-- Filler `c` of gap `h` takes the slots holding places `≡ c` modulo the number of fillers.
private def plFill (S : Finset ℕ) (h c : ℕ) : Finset ℕ :=
  CyclicFill.fill (plFree n k es S) (gapStart n k h) (gapCount n k es h) (gapEnd n k es h) c

private def plGaps (S : Finset ℕ) : List (Finset ℕ × ℕ) :=
  (List.range (es.length + 1)).flatMap fun h =>
    (List.range (gapCount n k es h)).map fun c => (plFill n k es S h c, plDump n k es h c)

private def plList (S : Finset ℕ) : List (Finset ℕ × ℕ) :=
  plSpines n k es S ++ plTestsAll n k es S ++ plGaps n k es S ++ plClose n k es


private def planA (n k : ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  ((plList n k es S).getD j (∅, 0)).1

private def planB (n k : ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ) (j : ℕ) : ℕ :=
  ((plList n k es S).getD j (∅, 0)).2

/-! ##### Lengths -/

private theorem pl_length_probes (hv : Valid n k es) (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) :
    (plProbes n k S t e).length = ws n k := by
  have := (valid_b n k es hv).1
  simp only [plProbes, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, ws]
  omega

private theorem pl_length_tests (hv : Valid n k es) (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) :
    (plTests n k es S t e).length = wq n k := by
  simp only [plTests, List.length_append, List.length_map, List.length_range,
    pl_length_probes n k es hv, wq]
  ring

private theorem pl_length_spines (S : Finset ℕ) : (plSpines n k es S).length = n * wd es := by
  rw [plSpines, length_flatMap_const _ _ (c := wd es) (fun v _ => by simp)]
  simp

private theorem pl_length_testsAll (hv : Valid n k es) (S : Finset ℕ) :
    (plTestsAll n k es S).length = es.length * wq n k := by
  rw [plTestsAll,
    length_flatMap_const _ _ (c := wq n k) (fun q _ => pl_length_tests n k es hv _ _ _)]
  simp

private theorem pl_length_gaps (S : Finset ℕ) :
    (plGaps n k es S).length = (gapJobs n k es).length := by
  simp only [plGaps, gapJobs, List.length_flatMap, List.length_map, List.length_range,
    List.length_replicate]

private theorem pl_length (hv : Valid n k es) (S : Finset ℕ) :
    (plList n k es S).length = (jobs n k es).length := by
  simp only [plList, jobs, List.length_append, pl_length_spines, pl_length_testsAll n k es hv,
    pl_length_gaps, length_spineJobs, length_tests n k es hv, plClose, closeJobs, List.length_map,
    List.length_range]

/-! ##### Zipping the plan with the jobs -/

private theorem zip_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ a ∈ l, (f a).length = (g a).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a => (f a).zip (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zip_append (h a (by simp)),
      ih (fun a' ha' => h a' (by simp [ha']))]

private theorem zip_replicate_map {α β : Type*} (a : α) (f : ℕ → β) (m : ℕ) :
    (List.replicate m a).zip ((List.range m).map f) = (List.range m).map fun i => (a, f i) := by
  have : List.replicate m a = (List.range m).map fun _ => a := by simp
  rw [this, List.zip_map']


/-! ##### Counting helpers -/

private theorem pl_countP_eq_sum {α : Type*} (L : List α) (P : α → Bool) (d : α) :
    L.countP P = ∑ i ∈ Finset.range L.length, if P (L.getD i d) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]

-- The number of job indices whose plan entry satisfies `P` is a `countP` over the plan list.
private theorem pl_card_filter {α : Type*} (L : List α) {N : ℕ} (hN : L.length = N)
    (P : α → Prop) [DecidablePred P] (d : α) :
    (Finset.univ.filter fun j : Fin N => P (L.getD j d)).card =
      L.countP fun a => decide (P a) := by
  rw [Finset.card_filter, pl_countP_eq_sum L _ d, hN,
    ← Fin.sum_univ_eq_sum_range (fun i => if decide (P (L.getD i d)) = true then 1 else 0) N]
  simp

private theorem sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

private theorem sum_map_zipIdx {α : Type*} (l : List α) (f : α × ℕ → ℕ) (d : α) (i : ℕ) :
    ((l.zipIdx i).map f).sum = ∑ t ∈ Finset.range l.length, f (l.getD t d, i + t) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.add_assoc, Nat.add_comm 1 t]

/-! ##### Ranks of the early vertices -/

private theorem pl_rank_lt_rank {S : Finset ℕ} {u v : ℕ} (hu : u ∉ S) (huv : u < v) :
    plRank S u < plRank S v := by
  unfold plRank
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · have hmem : u ∈ (Finset.range v).filter (· ∉ S) := by simp [huv, hu]
    have := hsub hmem
    simp at this

private theorem pl_rank_inj {S : Finset ℕ} {u v : ℕ} (hu : u ∉ S) (hv : v ∉ S)
    (h : plRank S u = plRank S v) : u = v := by
  rcases Nat.lt_trichotomy u v with huv | rfl | huv
  · exact absurd h (pl_rank_lt_rank hu huv).ne
  · rfl
  · exact absurd h.symm (pl_rank_lt_rank hv huv).ne

private theorem card_early {S : Finset ℕ} (hS : S ⊆ Finset.range n) (hk : S.card = k) :
    ((Finset.range n).filter (· ∉ S)).card = wb n k := by
  have he : (Finset.range n).filter (· ∉ S) = Finset.range n \ S := by
    ext x
    simp
  rw [he, Finset.card_sdiff_of_subset hS, Finset.card_range, hk]
  rfl

private theorem pl_rank_lt {S : Finset ℕ} (hS : S ⊆ Finset.range n) (hk : S.card = k) {v : ℕ}
    (hvn : v < n) (hvS : v ∉ S) : plRank S v < wb n k := by
  rw [← card_early n k hS hk]
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · have hmem : v ∈ (Finset.range n).filter (· ∉ S) := by simp [hvn, hvS]
    have := hsub hmem
    simp at this

private theorem pl_rank_surj {S : Finset ℕ} (hS : S ⊆ Finset.range n) (hk : S.card = k) {j : ℕ}
    (hj : j < wb n k) : ∃ v < n, v ∉ S ∧ plRank S v = j := by
  set E := (Finset.range n).filter (· ∉ S)
  have himg : E.image (plRank S) = Finset.range (wb n k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      simp only [E, Finset.mem_filter, Finset.mem_range] at hv
      exact Finset.mem_range.mpr (pl_rank_lt n k hS hk hv.1 hv.2)
    · rw [Finset.card_range, Finset.card_image_of_injOn, card_early n k hS hk]
      intro u hu v hv huv
      simp only [E, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hu hv
      exact pl_rank_inj hu.2 hv.2 huv
  have : j ∈ E.image (plRank S) := himg ▸ Finset.mem_range.mpr hj
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp this
  simp only [E, Finset.mem_filter, Finset.mem_range] at hv
  exact ⟨v, hv.1, hv.2, rfl⟩

/-! ##### Where the jobs of each kind run -/

private theorem pl_nums (hv : Valid n k es) :
    n = wb n k + k ∧ 4 ≤ wb n k ∧ k + 1 ≤ wb n k ∧ wp n k = 6 * wb n k ∧
      wr n k = 6 * wb n k + 1 ∧ ws n k = wb n k - k + 1 := by
  obtain ⟨-, h, -⟩ := hv
  obtain ⟨h4, hk1⟩ := max_le_iff.mp h
  unfold wb wp wr ws
  refine ⟨by omega, by omega, by omega, rfl, rfl, rfl⟩

private theorem pl_spine_sub (S : Finset ℕ) (v h : ℕ) :
    (plSpine n k S v h).1 ⊆ Finset.Ico (h * wr n k) (h * wr n k + wr n k) := by
  by_cases h0 : h = 0
  · subst h0
    intro x hx
    simp only [plSpine, ite_true, Finset.mem_range, Finset.mem_Ico, Nat.zero_mul,
      Nat.zero_add] at hx ⊢
    simp only [wr]
    omega
  · by_cases hvS : v ∈ S
    · simp only [plSpine, h0, hvS, ite_false, ite_true]
      exact Finset.Ico_subset_Ico (by omega) le_rfl
    · simp only [plSpine, h0, hvS, ite_false]
      exact Finset.erase_subset _ _

private theorem pl_probe_sub (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) :
    ∀ q ∈ plProbes n k S t e, q.1 ⊆ Finset.Ico (wall n k t - wr n k) (wall n k t) := by
  intro q hq
  have hl : (plLate n k (wall n k t)).1 ⊆ Finset.Ico (wall n k t - wr n k) (wall n k t) :=
    Finset.Ico_subset_Ico (by omega) le_rfl
  have he (z i : ℕ) : (plEnd n k S (wall n k t) z i).1 ⊆
      Finset.Ico (wall n k t - wr n k) (wall n k t) := by
    unfold plEnd
    split_ifs
    · exact hl
    · exact Finset.erase_subset _ _
  simp only [plProbes, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hq
  rcases hq with (rfl | rfl) | ⟨-, rfl⟩
  · exact he _ _
  · exact he _ _
  · exact hl

private theorem pl_cross_sub (T i : ℕ) :
    (plCross n k T i).1 ⊆ Finset.Ico (T - 3 * wb n k) (T + wr n k) := by
  intro x hx
  simp only [plCross, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase, Finset.mem_Ico,
    plHalf] at hx ⊢
  simp only [wr, wp]
  split_ifs at hx <;> omega

private theorem pl_ord_sub (T i : ℕ) : (plOrd n k T i).1 ⊆ Finset.Ico T (T + wr n k) :=
  Finset.erase_subset _ _

/-! ##### Counts by kind -/

private theorem countP_range (P : ℕ → Bool) (m : ℕ) :
    (List.range m).countP P = ∑ i ∈ Finset.range m, if P i then 1 else 0 := by
  rw [pl_countP_eq_sum _ P 0, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]

private theorem countP_spines (S : Finset ℕ) (x : ℕ) :
    (plSpines n k es S).countP (fun q => decide (x ∈ q.1)) =
      ∑ v ∈ Finset.range n, ∑ h ∈ Finset.range (wd es),
        if x ∈ (plSpine n k S v h).1 then 1 else 0 := by
  rw [plSpines, List.countP_flatMap, ← sum_map_range]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp, List.countP_map, countP_range, decide_eq_true_eq]

private theorem countP_testsAll (S : Finset ℕ) (P : Finset ℕ × ℕ → Bool) :
    (plTestsAll n k es S).countP P =
      ∑ t ∈ Finset.range es.length, (plTests n k es S t (es.getD t (0, 0))).countP P := by
  rw [plTestsAll, List.countP_flatMap]
  have := sum_map_zipIdx es (fun q => (plTests n k es S q.2 q.1).countP P) (0, 0) 0
  simp only [Nat.zero_add] at this
  rw [← this]
  rfl

private theorem countP_close (x : ℕ) :
    (plClose n k es).countP (fun q => decide (x ∈ q.1)) =
      ∑ c ∈ Finset.range (wr n k), if x ∈ (Finset.Ico (wK0 n k es) (wK0 n k es + wr n k)).erase
        (wK0 n k es + c) then 1 else 0 := by
  rw [plClose, List.countP_map, countP_range]
  simp only [Function.comp, decide_eq_true_eq]

private theorem countP_gaps (S : Finset ℕ) (x : ℕ) :
    (plGaps n k es S).countP (fun q => decide (x ∈ q.1)) =
      ∑ h ∈ Finset.range (es.length + 1), ∑ c ∈ Finset.range (gapCount n k es h),
        if x ∈ plFill n k es S h c then 1 else 0 := by
  rw [plGaps, List.countP_flatMap, ← sum_map_range]
  congr 1
  refine List.map_congr_left fun h _ => ?_
  simp only [Function.comp, List.countP_map, countP_range, decide_eq_true_eq]

/-! ##### Bounds by kind -/

private theorem pl_spine_row {S : Finset ℕ} {v h x : ℕ} (hx : x ∈ (plSpine n k S v h).1) :
    h = x / wr n k := by
  have h1 := Finset.mem_Ico.mp (pl_spine_sub n k S v h hx)
  have hr : 0 < wr n k := by simp [wr]
  symm
  apply Nat.div_eq_of_lt_le h1.1
  rw [Nat.succ_mul]
  exact h1.2

private theorem pl_spine_count (S : Finset ℕ) (v x : ℕ) :
    (∑ h ∈ Finset.range (wd es), if x ∈ (plSpine n k S v h).1 then 1 else 0) =
      if x / wr n k < wd es then (if x ∈ (plSpine n k S v (x / wr n k)).1 then 1 else 0)
      else 0 := by
  by_cases hd : x / wr n k < wd es
  · simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single (x / wr n k)]
    · intro h _ hne
      exact ite_eq_right_iff.mpr fun hx => absurd (pl_spine_row n k hx) hne
    · intro hn
      exact absurd (Finset.mem_range.mpr hd) hn
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun h hh => ite_eq_right_iff.mpr fun hx => ?_
    exact absurd ((pl_spine_row n k hx) ▸ Finset.mem_range.mp hh) hd

private theorem pl_spines_le (S : Finset ℕ) (x : ℕ) :
    (plSpines n k es S).countP (fun q => decide (x ∈ q.1)) ≤ n := by
  rw [countP_spines]
  calc _ ≤ ∑ _v ∈ Finset.range n, 1 := Finset.sum_le_sum fun v _ => by
          rw [pl_spine_count]; split_ifs <;> simp
    _ = n := by simp

-- All operations of the jobs of a test lie within one row of its wall.
private theorem pl_tests_sub (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) :
    ∀ q ∈ plTests n k es S t e, q.1 ⊆ Finset.Ico (wall n k t - wr n k) (wall n k t + wr n k) := by
  intro q hq
  have hrb : 3 * wb n k ≤ wr n k := by simp only [wr, wp]; omega
  simp only [plTests, List.mem_append, List.mem_map, List.mem_range] at hq
  rcases hq with ((hq | ⟨c, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact (pl_probe_sub n k S t e q hq).trans (Finset.Ico_subset_Ico le_rfl (by omega))
  · exact Finset.Ico_subset_Ico (by omega) le_rfl
  · exact (pl_cross_sub n k _ i).trans (Finset.Ico_subset_Ico (by omega) le_rfl)
  · exact (pl_ord_sub n k _ i).trans (Finset.Ico_subset_Ico (by omega) le_rfl)

private theorem pl_tests_out (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) {x : ℕ}
    (hx : x ∉ Finset.Ico (wall n k t - wr n k) (wall n k t + wr n k)) :
    (plTests n k es S t e).countP (fun q => decide (x ∈ q.1)) = 0 := by
  rw [List.countP_eq_zero]
  intro q hq hxq
  exact hx (pl_tests_sub n k es S t e q hq (by simpa using hxq))

-- Before the wall only probes and crossing jobs run.
private theorem pl_tests_before (hv : Valid n k es) (S : Finset ℕ) (t : ℕ) (e : ℕ × ℕ) {x : ℕ}
    (hx : x < wall n k t) :
    (plTests n k es S t e).countP (fun q => decide (x ∈ q.1)) ≤ ws n k + 2 * wb n k := by
  simp only [plTests, List.countP_append]
  have h1 := List.countP_le_length (p := fun q => decide (x ∈ q.1)) (l := plProbes n k S t e)
  rw [pl_length_probes n k es hv] at h1
  have h2 : ((List.range (ws n k)).map fun q => (Finset.Ico (wall n k t + 1) (wall n k t + wr n k),
      plDump n k es (t + 1) (gapCount n k es (t + 1) + q))).countP
        (fun q => decide (x ∈ q.1)) = 0 := by
    rw [List.countP_eq_zero]
    intro q hq hxq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨c, -, rfl⟩ := hq
    simp only [decide_eq_true_eq, Finset.mem_Ico] at hxq
    omega
  have h3 := List.countP_le_length (p := fun q => decide (x ∈ q.1))
    (l := (List.range (2 * wb n k)).map (plCross n k (wall n k t)))
  rw [List.length_map, List.length_range] at h3
  have h4 : ((List.range (3 * wb n k)).map (plOrd n k (wall n k t))).countP
      (fun q => decide (x ∈ q.1)) = 0 := by
    rw [List.countP_eq_zero]
    intro q hq hxq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨i, -, rfl⟩ := hq
    have := Finset.mem_Ico.mp (pl_ord_sub n k _ i (by simpa using hxq))
    omega
  omega

private theorem pl_wall_disj {t t' x : ℕ}
    (h1 : x ∈ Finset.Ico (wall n k t - wr n k) (wall n k t + wr n k))
    (h2 : x ∈ Finset.Ico (wall n k t' - wr n k) (wall n k t' + wr n k)) : t = t' := by
  simp only [Finset.mem_Ico, wall] at h1 h2
  rcases Nat.lt_trichotomy t t' with h | h | h
  · have : 4 * (t + 1) * wr n k + wr n k ≤ 4 * (t' + 1) * wr n k - wr n k := by
      have : 4 * (t + 1) + 2 ≤ 4 * (t' + 1) := by omega
      have := Nat.mul_le_mul_right (wr n k) this
      rw [Nat.add_mul] at this
      omega
    omega
  · exact h
  · have : 4 * (t' + 1) * wr n k + wr n k ≤ 4 * (t + 1) * wr n k - wr n k := by
      have : 4 * (t' + 1) + 2 ≤ 4 * (t + 1) := by omega
      have := Nat.mul_le_mul_right (wr n k) this
      rw [Nat.add_mul] at this
      omega
    omega

-- A sum where at most one term is nonzero and each is bounded.
private theorem sum_le_of_single {s : Finset ℕ} {f : ℕ → ℕ} {B : ℕ} (P : ℕ → Prop)
    (hP : ∀ t ∈ s, ∀ t' ∈ s, P t → P t' → t = t')
    (hzero : ∀ t ∈ s, ¬ P t → f t = 0) (hle : ∀ t ∈ s, f t ≤ B) : ∑ t ∈ s, f t ≤ B := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s P, Finset.sum_eq_zero (s := s.filter (¬ P ·))
    (fun t ht => hzero t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2), add_zero]
  have hcard : (s.filter P).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hP a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2
  calc _ ≤ (s.filter P).card • B := Finset.sum_le_card_nsmul _ _ _ fun t ht =>
        hle t (Finset.mem_filter.mp ht).1
    _ ≤ 1 • B := Nat.mul_le_mul_right _ hcard
    _ = B := one_smul _ _

private theorem pl_close_le (x : ℕ) :
    (plClose n k es).countP (fun q => decide (x ∈ q.1)) ≤ wp n k := by
  rw [countP_close]
  by_cases hx : x ∈ Finset.Ico (wK0 n k es) (wK0 n k es + wr n k)
  · have hc : x - wK0 n k es < wr n k := by rw [Finset.mem_Ico] at hx; omega
    rw [← Finset.card_filter]
    calc _ ≤ ((Finset.range (wr n k)).erase (x - wK0 n k es)).card := by
          apply Finset.card_le_card
          intro c hc'
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Ico] at hc' ⊢
          refine ⟨fun h => hc'.2.1 ?_, hc'.1⟩
          rw [Finset.mem_Ico] at hx
          omega
      _ = wp n k := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]; rfl
  · rw [Finset.sum_eq_zero fun c _ =>
      ite_eq_right_iff.mpr fun h => absurd (Finset.mem_of_mem_erase h) hx]
    exact Nat.zero_le _

private theorem pl_close_zero {x : ℕ} (hx : x < wK0 n k es) :
    (plClose n k es).countP (fun q => decide (x ∈ q.1)) = 0 := by
  rw [countP_close]
  refine Finset.sum_eq_zero fun c _ => ite_eq_right_iff.mpr fun h => ?_
  have := Finset.mem_Ico.mp (Finset.mem_of_mem_erase h)
  omega

-- The fillers of the gaps use at most the free places of the slot.
private theorem pl_gaps_le (S : Finset ℕ) (x : ℕ) :
    (plGaps n k es S).countP (fun q => decide (x ∈ q.1)) ≤ plFree n k es S x := by
  rw [countP_gaps]
  have hone (h : ℕ) : (∑ c ∈ Finset.range (gapCount n k es h),
      if x ∈ plFill n k es S h c then 1 else 0) ≤
        if x ∈ Finset.Ico (gapStart n k h) (gapEnd n k es h) then plFree n k es S x else 0 := by
    rw [← Finset.card_filter]
    split_ifs with hx
    · calc _ ≤ ((Finset.range (plFree n k es S x)).image fun i =>
            (CyclicFill.pos (plFree n k es S) (gapStart n k h) x + i) %
              gapCount n k es h).card := by
            apply Finset.card_le_card
            intro c hc
            simp only [Finset.mem_filter, plFill, CyclicFill.fill, Finset.mem_image,
              Finset.mem_range] at hc ⊢
            obtain ⟨-, -, i, hi, rfl⟩ := hc
            exact ⟨i, hi, rfl⟩
        _ ≤ _ := Finset.card_image_le.trans (by simp)
    · apply Nat.le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hc
      exact hx (CyclicFill.fill_subset _ _ _ _ _ hc)
  refine (Finset.sum_le_sum fun h _ => hone h).trans ?_
  apply sum_le_of_single (fun h => x ∈ Finset.Ico (gapStart n k h) (gapEnd n k es h))
  · intro h hh h' hh' hx hx'
    simp only [Finset.mem_Ico, gapStart, gapEnd, Finset.mem_range] at hx hx' hh hh'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hend : gapEnd n k es h ≤ gapStart n k h' := by
        simp only [gapEnd, gapStart]
        have h0 : h' ≠ 0 := by omega
        have hm : h < es.length := by omega
        simp only [hm, h0, ↓reduceIte]
        exact Nat.mul_le_mul_right _ (by omega)
      simp only [gapEnd, gapStart] at hend
      split_ifs at hx hx' hend <;> omega
    · have hend : gapEnd n k es h' ≤ gapStart n k h := by
        simp only [gapEnd, gapStart]
        have h0 : h ≠ 0 := by omega
        have hm : h' < es.length := by omega
        simp only [hm, h0, ↓reduceIte]
        exact Nat.mul_le_mul_right _ (by omega)
      simp only [gapEnd, gapStart] at hend
      split_ifs at hx hx' hend <;> omega
  · intro h _ hx
    simp [hx]
  · intro h _
    split_ifs <;> simp

/-! ##### Each job's own conditions -/

-- One job and its plan: `p` slots for `A`, the `B` slot apart from them, every slot inside
-- `[release, K)`.
private def Good (q : (ℕ × List ℕ) × (Finset ℕ × ℕ)) : Prop :=
  q.2.1.card = wp n k ∧ q.2.2 ∉ q.2.1 ∧ ∀ x ∈ insert q.2.2 q.2.1, q.1.1 ≤ x ∧ x < wK n k es

private theorem num_row {h : ℕ} (hh : h < wd es) : h * wr n k + wr n k < wK0 n k es := by
  have h1 : (h + 1) * wr n k ≤ wd es * wr n k := Nat.mul_le_mul_right _ hh
  rw [Nat.succ_mul] at h1
  simp only [wK0]
  omega

private theorem num_wall {t : ℕ} (ht : t < es.length) :
    4 * wr n k ≤ wall n k t ∧ wall n k t + wr n k < wK0 n k es := by
  have h1 : 4 * wr n k ≤ 4 * (t + 1) * wr n k := Nat.mul_le_mul_right _ (by omega)
  have h2 : (4 * (t + 1) + 1) * wr n k ≤ wd es * wr n k :=
    Nat.mul_le_mul_right _ (by simp only [wd]; omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  simp only [wall, wK0]
  omega

private theorem after_eq (h : ℕ) : plAfter n k es h = gapEnd n k es h := by
  unfold plAfter gapEnd wall
  split_ifs <;> ring

private theorem after_le (h : ℕ) : plAfter n k es h ≤ wK0 n k es := by
  unfold plAfter
  split_ifs with hh
  · exact le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) (num_wall n k es hh).2)
  · exact le_rfl

private theorem after_ge {t : ℕ} (ht : t < es.length) :
    wall n k t + wr n k ≤ plAfter n k es (t + 1) := by
  unfold plAfter
  split_ifs with h1
  · have : 4 * (t + 1 + 1) * wr n k = 4 * (t + 1) * wr n k + 4 * wr n k := by ring
    simp only [wall]
    omega
  · exact (num_wall n k es ht).2.le

private theorem rank_lt (hv : Valid n k es) (S : Finset ℕ) {v : ℕ} (hvn : v < n) :
    plRank S v + 1 < wr n k := by
  have h1 : plRank S v ≤ v := by
    unfold plRank
    exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨-, hb, -⟩ := hv
  have := max_le_iff.mp hb
  simp only [wr, wp, wb]
  omega

private theorem card_Ico_erase {a c x : ℕ} (hx : a ≤ x ∧ x < c) :
    ((Finset.Ico a c).erase x).card = c - a - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr hx), Nat.card_Ico]

private theorem good_spine (hv : Valid n k es) (S : Finset ℕ) {v h : ℕ} (hvn : v < n)
    (hh : h < wd es) :
    Good n k es ((h * wr n k, (List.range h).map (spine es v)), plSpine n k S v h) := by
  have hrow := num_row n k es hh
  have hK : wK n k es = wK0 n k es + wr n k := rfl
  have hp : wr n k = wp n k + 1 := rfl
  have hrank := rank_lt n k es hv S hvn
  unfold Good
  by_cases h0 : h = 0
  · subst h0
    simp only [plSpine, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at hrow ⊢
    refine ⟨by simp, ?_, fun x hx => ⟨Nat.zero_le _, ?_⟩⟩
    · split_ifs <;> simp
    · simp only [Finset.mem_insert, Finset.mem_range] at hx
      split_ifs at hx <;> omega
  · by_cases hS : v ∈ S
    · simp only [plSpine, h0, hS, ↓reduceIte]
      refine ⟨by rw [Nat.card_Ico]; omega, by simp, fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_Ico] at hx
      omega
    · simp only [plSpine, h0, hS, ↓reduceIte]
      refine ⟨by rw [card_Ico_erase (by omega)]; omega, by simp, fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hx
      omega

private theorem good_test (hv : Valid n k es) (S : Finset ℕ) {t : ℕ} (ht : t < es.length)
    (e : ℕ × ℕ) : ∀ q ∈ (testJobs n k es t e).zip (plTests n k es S t e), Good n k es q := by
  have hw := num_wall n k es ht
  have hK : wK n k es = wK0 n k es + wr n k := rfl
  have hp : wr n k = wp n k + 1 := rfl
  have hp6 : wp n k = 6 * wb n k := rfl
  have hb := valid_b n k es hv
  have hafter := after_ge n k es ht
  have hafter' := after_le n k es (t + 1)
  have l1 : (probes n k es t e).length = (plProbes n k S t e).length := by
    rw [length_probes n k es hv, pl_length_probes n k es hv]
  intro q hq
  rw [testJobs, plTests, List.zip_append, List.zip_append, List.zip_append l1] at hq
  rotate_left
  · simp [l1, pl_length_probes n k es hv]
  · simp [l1, pl_length_probes n k es hv]
  simp only [List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · -- probes
    rw [probes, plProbes, List.zip_append (by simp)] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      all_goals
        unfold Good plEnd plLate
        dsimp only
        split_ifs
        · refine ⟨by rw [Nat.card_Ico]; omega, by simp, fun x hx => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_Ico] at hx
          omega
        · refine ⟨by rw [card_Ico_erase (by omega)]; omega, by simp, fun x hx => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hx
          omega
    · have h1 := (List.of_mem_zip hq).1
      have h2 := (List.of_mem_zip hq).2
      rw [List.mem_replicate] at h1 h2
      obtain ⟨q1, q2⟩ := q
      simp only at h1 h2
      rw [h1.2, h2.2]
      unfold Good plLate
      dsimp only
      refine ⟨by rw [Nat.card_Ico]; omega, by simp, fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_Ico] at hx
      omega
  · -- starters
    have h1 := (List.of_mem_zip hq).1
    have h2 := (List.of_mem_zip hq).2
    obtain ⟨q1, q2⟩ := q
    simp only [List.mem_map, List.mem_range] at h1 h2
    obtain ⟨c, -, rfl⟩ := h2
    obtain ⟨_, -, rfl⟩ := h1
    have hd : plDump n k es (t + 1) (gapCount n k es (t + 1) + c) =
        plAfter n k es (t + 1) + 1 + (gapCount n k es (t + 1) + c) % wp n k := rfl
    have hmod : (gapCount n k es (t + 1) + c) % wp n k < wp n k := Nat.mod_lt _ (by omega)
    unfold Good
    dsimp only
    refine ⟨by rw [Nat.card_Ico]; omega, ?_, fun x hx => ?_⟩
    · simp only [Finset.mem_Ico, not_and, not_lt]
      intro _
      omega
    · simp only [Finset.mem_insert, Finset.mem_Ico] at hx
      omega
  · -- crossing jobs
    rw [zip_replicate_map, List.mem_map] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have hi' := List.mem_range.mp hi
    have hmodb : i % wb n k < wb n k := Nat.mod_lt _ (by omega)
    unfold Good plCross plCrossHole plHalf
    dsimp only
    split_ifs with hib
    all_goals
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [Finset.card_union_of_disjoint, Nat.card_Icc, card_Ico_erase (by omega)]
        · omega
        · rw [Finset.disjoint_left]
          intro y hy hy'
          simp only [Finset.mem_Icc] at hy
          simp only [Finset.mem_erase, Finset.mem_Ico] at hy'
          omega
      · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_erase, Finset.mem_Ico, not_or,
          not_and]
        omega
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase,
          Finset.mem_Ico] at hx
        omega
  · -- ordinary jobs
    rw [zip_replicate_map, List.mem_map] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have hi' := List.mem_range.mp hi
    unfold Good plOrd plOrdHole
    dsimp only
    split_ifs with hib
    all_goals
      refine ⟨by rw [card_Ico_erase (by omega)]; omega, by simp, fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hx
      omega

/-! ##### The free places of a gap -/

-- Gap `h`: its fillers, three rows of every spine and, before a test, its probes and crossing
-- jobs. It has at least `p` fillers.
private theorem gap_len (hv : Valid n k es) {h : ℕ} (hh : h ≤ es.length) :
    gapStart n k h + (gapCount n k es h + 3 * n +
      if h < es.length then ws n k + wb n k else 0) = gapEnd n k es h ∧
      wp n k ≤ gapCount n k es h := by
  obtain ⟨hn, h4, hk1, hp, hr, hs⟩ := pl_nums n k es hv
  have e1 : (4 * h + 4) * wr n k = (4 * h + 1) * wr n k + 3 * wr n k := by ring
  have hK0 : wK0 n k es = (4 * es.length + 4) * wr n k + 1 := rfl
  unfold gapCount gapEnd gapStart
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul] at e1 ⊢
    by_cases hlt : 0 < es.length
    · simp only [hlt, ↓reduceIte]
      omega
    · have he : es.length = 0 := by omega
      rw [he] at hK0
      simp only [hlt, ↓reduceIte]
      omega
  · have h0 : h ≠ 0 := by omega
    by_cases hlt : h < es.length
    · simp only [hlt, h0, ↓reduceIte]
      omega
    · have he : es.length = h := by omega
      rw [he] at hK0
      simp only [hlt, h0, ↓reduceIte]
      omega

private theorem pl_free_le (hv : Valid n k es) (S : Finset ℕ) {h : ℕ} (hh : h ≤ es.length)
    (x : ℕ) : plFree n k es S x ≤ gapCount n k es h :=
  (Nat.sub_le _ _).trans (gap_len n k es hv hh).2

private theorem gap_end_wall {h : ℕ} (hlt : h < es.length) : gapEnd n k es h = wall n k h := by
  simp only [gapEnd, hlt, ↓reduceIte, wall]
  ring

private theorem gap_lt_K0 {h x : ℕ} (hx : x ∈ Finset.Ico (gapStart n k h) (gapEnd n k es h)) :
    x < wK0 n k es := by
  have := after_le n k es h
  rw [after_eq] at this
  exact lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 this

-- A slot of gap `h` lies outside the rows of every other test.
private theorem gap_off_test {h t x : ℕ} (hh : h ≤ es.length) (ht : t < es.length)
    (hth : t ≠ h) (hx : x ∈ Finset.Ico (gapStart n k h) (gapEnd n k es h)) :
    x ∉ Finset.Ico (wall n k t - wr n k) (wall n k t + wr n k) := by
  rw [Finset.mem_Ico] at hx ⊢
  rcases Nat.lt_or_gt_of_ne hth with hlt | hgt
  · have hs : gapStart n k h = (4 * h + 1) * wr n k := by
      simp [gapStart, show h ≠ 0 by omega]
    have hw : wall n k t + wr n k ≤ (4 * h + 1) * wr n k := by
      have e : wall n k t + wr n k = (4 * t + 5) * wr n k := by unfold wall; ring
      rw [e]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have he : gapEnd n k es h = (4 * h + 4) * wr n k := by
      simp [gapEnd, show h < es.length by omega]
    have hw : (4 * h + 4) * wr n k + wr n k ≤ wall n k t := by
      have e : (4 * h + 4) * wr n k + wr n k = (4 * h + 5) * wr n k := by ring
      have e' : wall n k t = (4 * t + 4) * wr n k := by unfold wall; ring
      rw [e, e']
      exact Nat.mul_le_mul_right _ (by omega)
    omega

-- Three spine rows lie in gap `h`; the others miss it.
private theorem spine_in_gap (hv : Valid n k es) (S : Finset ℕ) {h v h' : ℕ}
    (hh : h ≤ es.length) (hvn : v < n) (hh' : h' < wd es) :
    ((Finset.Ico (gapStart n k h) (gapEnd n k es h)).filter (· ∈ (plSpine n k S v h').1)).card =
      if h' ∈ Finset.Icc (4 * h + 1) (4 * h + 3) then wp n k else 0 := by
  have hsub := pl_spine_sub n k S v h'
  have hK0 : wK0 n k es = (4 * es.length + 4) * wr n k + 1 := rfl
  have hd : wd es = 4 * es.length + 4 := rfl
  have hr : wr n k = wp n k + 1 := rfl
  rw [Finset.filter_mem_eq_inter]
  split_ifs with hR
  · rw [Finset.mem_Icc] at hR
    have hin : (plSpine n k S v h').1 ⊆ Finset.Ico (gapStart n k h) (gapEnd n k es h) := by
      refine hsub.trans (Finset.Ico_subset_Ico ?_ ?_)
      · unfold gapStart
        split_ifs with h0
        · have : 1 * wr n k ≤ h' * wr n k := Nat.mul_le_mul_right _ (by omega)
          omega
        · exact Nat.mul_le_mul_right _ hR.1
      · have e : h' * wr n k + wr n k = (h' + 1) * wr n k := by ring
        rw [e]
        unfold gapEnd
        split_ifs with hlt
        · exact Nat.mul_le_mul_right _ (by omega)
        · have : (h' + 1) * wr n k ≤ (4 * es.length + 4) * wr n k :=
            Nat.mul_le_mul_right _ (by omega)
          omega
    rw [Finset.inter_eq_right.mpr hin]
    exact (good_spine n k es hv S hvn hh').1
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxG, hxA⟩ := Finset.mem_inter.mp hx
    rw [Finset.mem_Ico] at hxG
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hR
    rcases hR with hlo | hhi
    · -- rows up to `4 h` end before the gap starts
      by_cases h'0 : h' = 0
      · subst h'0
        have hxp : x < wp n k := by
          simpa [plSpine] using hxA
        have : wp n k ≤ gapStart n k h := by
          unfold gapStart
          split_ifs
          · exact le_rfl
          · have : 1 * wr n k ≤ (4 * h + 1) * wr n k := Nat.mul_le_mul_right _ (by omega)
            omega
        omega
      · have hxr := Finset.mem_Ico.mp (hsub hxA)
        have hpos : 0 < h := by omega
        have hs : gapStart n k h = (4 * h + 1) * wr n k := by simp [gapStart, show h ≠ 0 by omega]
        have : h' * wr n k + wr n k ≤ (4 * h + 1) * wr n k := by
          have e : h' * wr n k + wr n k = (h' + 1) * wr n k := by ring
          rw [e]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
    · -- rows from `4 h + 4` on start after the gap ends
      have hxr := Finset.mem_Ico.mp (hsub hxA)
      have hlt : h < es.length := by
        by_contra hge
        omega
      have he : gapEnd n k es h = (4 * h + 4) * wr n k := by simp [gapEnd, hlt]
      have : (4 * h + 4) * wr n k ≤ h' * wr n k := Nat.mul_le_mul_right _ (by omega)
      omega

private theorem sum_countP_mem (L : List (Finset ℕ × ℕ)) (G : Finset ℕ) :
    ∑ x ∈ G, L.countP (fun q => decide (x ∈ q.1)) =
      (L.map fun q => (G.filter (· ∈ q.1)).card).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih,
      decide_eq_true_eq, Finset.card_filter]
    ring

private theorem sum_map_const_of {α : Type*} (L : List α) (f : α → ℕ) {c : ℕ}
    (h : ∀ a ∈ L, f a = c) : (L.map f).sum = L.length * c := by
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]

-- The probes and crossing jobs of edge `h` fill `(s + b) p` places of gap `h`.
private theorem tests_in_gap (hv : Valid n k es) (S : Finset ℕ) {h : ℕ} (hlt : h < es.length)
    (e : ℕ × ℕ) :
    ((plTests n k es S h e).map fun q =>
      ((Finset.Ico (gapStart n k h) (gapEnd n k es h)).filter (· ∈ q.1)).card).sum =
        (ws n k + wb n k) * wp n k := by
  obtain ⟨hn, h4, hk1, hp, hr, hs⟩ := pl_nums n k es hv
  have hend : gapEnd n k es h = wall n k h := gap_end_wall n k es hlt
  obtain ⟨h1, h2⟩ := gap_len n k es hv hlt.le
  simp only [hlt, ↓reduceIte] at h1
  have hstart : gapStart n k h + wr n k ≤ wall n k h := by omega
  have hT4 : 4 * wr n k ≤ wall n k h := (num_wall n k es hlt).1
  set G := Finset.Ico (gapStart n k h) (gapEnd n k es h) with hG
  -- `G` is the interval just before the wall, from at least one row earlier.
  have memG (x : ℕ) : x ∈ G ↔ gapStart n k h ≤ x ∧ x < wall n k h := by
    rw [hG, Finset.mem_Ico, hend]
  have hprobe : ∀ q ∈ plProbes n k S h e, (G.filter (· ∈ q.1)).card = wp n k := by
    intro q hq
    have hsub := pl_probe_sub n k S h e q hq
    have hin : q.1 ⊆ G := fun x hx => by
      have := Finset.mem_Ico.mp (hsub hx)
      exact (memG x).mpr ⟨by omega, this.2⟩
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hin]
    simp only [plProbes, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
      or_false] at hq
    have hlate : (plLate n k (wall n k h)).1.card = wp n k := by
      simp only [plLate, Nat.card_Ico]
      omega
    have hend' (z i : ℕ) (hi : i < 2) : (plEnd n k S (wall n k h) z i).1.card = wp n k := by
      unfold plEnd
      split_ifs
      · exact hlate
      · rw [card_Ico_erase (by omega)]
        omega
    rcases hq with (rfl | rfl) | ⟨-, rfl⟩
    · exact hend' _ _ (by omega)
    · exact hend' _ _ (by omega)
    · exact hlate
  have hstarter : ∀ q ∈ (List.range (ws n k)).map (fun c =>
      (Finset.Ico (wall n k h + 1) (wall n k h + wr n k),
        plDump n k es (h + 1) (gapCount n k es (h + 1) + c))),
      (G.filter (· ∈ q.1)).card = 0 := by
    intro q hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hx'
    have := (memG x).mp hx
    have := Finset.mem_Ico.mp hx'
    omega
  have hcross : ∀ q ∈ (List.range (2 * wb n k)).map (plCross n k (wall n k h)),
      (G.filter (· ∈ q.1)).card = 3 * wb n k := by
    intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    have hset : G.filter (· ∈ (plCross n k (wall n k h) i).1) =
        Finset.Ico (wall n k h - 3 * wb n k) (wall n k h) := by
      ext x
      simp only [Finset.mem_filter, memG, plCross, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_erase, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨-, hxT⟩, hx⟩
        rcases hx with hx | ⟨-, hx⟩ <;> omega
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by omega, h2⟩, Or.inl ⟨h1, h2.le⟩⟩
    rw [hset, Nat.card_Ico]
    omega
  have hord : ∀ q ∈ (List.range (3 * wb n k)).map (plOrd n k (wall n k h)),
      (G.filter (· ∈ q.1)).card = 0 := by
    intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hx'
    have := (memG x).mp hx
    have := Finset.mem_Ico.mp (pl_ord_sub n k _ i hx')
    omega
  simp only [plTests, List.map_append, List.sum_append]
  rw [sum_map_const_of _ _ hprobe, sum_map_const_of _ _ hstarter, sum_map_const_of _ _ hcross,
    sum_map_const_of _ _ hord, pl_length_probes n k es hv]
  simp only [List.length_map, List.length_range]
  rw [hp]
  ring

private theorem pl_pos_total (hv : Valid n k es) (S : Finset ℕ) {h : ℕ} (hh : h ≤ es.length) :
    CyclicFill.pos (plFree n k es S) (gapStart n k h) (gapEnd n k es h) =
      gapCount n k es h * wp n k := by
  obtain ⟨hn, h4, hk1, hp, hr, hs⟩ := pl_nums n k es hv
  set G := Finset.Ico (gapStart n k h) (gapEnd n k es h) with hG
  let cS (x : ℕ) := (plSpines n k es S).countP (fun q => decide (x ∈ q.1))
  let cT (x : ℕ) := (plTestsAll n k es S).countP (fun q => decide (x ∈ q.1))
  let cC (x : ℕ) := (plClose n k es).countP (fun q => decide (x ∈ q.1))
  have hocc (x : ℕ) : (plSpines n k es S ++ plTestsAll n k es S ++ plClose n k es).countP
      (fun q => decide (x ∈ q.1)) = cS x + cT x + cC x := by
    simp only [List.countP_append, cS, cT, cC]
  -- The tests other than `h` miss the gap.
  have htest (x : ℕ) (hx : x ∈ G) (t : ℕ) (ht : t ∈ Finset.range es.length) (hth : t ≠ h) :
      (plTests n k es S t (es.getD t (0, 0))).countP (fun q => decide (x ∈ q.1)) = 0 :=
    pl_tests_out n k es S t _ (gap_off_test n k es hh (Finset.mem_range.mp ht) hth hx)
  have hC (x : ℕ) (hx : x ∈ G) : cC x = 0 := pl_close_zero n k es (gap_lt_K0 n k es hx)
  have hTle (x : ℕ) (hx : x ∈ G) : cT x ≤ ws n k + 2 * wb n k := by
    simp only [cT]
    rw [countP_testsAll]
    apply sum_le_of_single (fun t => t = h) (fun t _ t' _ ht ht' => ht.trans ht'.symm)
    · intro t ht hth
      exact htest x hx t ht hth
    · intro t ht
      by_cases hth : t = h
      · subst hth
        apply pl_tests_before n k es hv
        have := (Finset.mem_Ico.mp hx).2
        rwa [gap_end_wall n k es (Finset.mem_range.mp ht)] at this
      · rw [htest x hx t ht hth]
        exact Nat.zero_le _
  have hle (x : ℕ) (hx : x ∈ G) : cS x + cT x + cC x ≤ wp n k := by
    have h1 : cS x ≤ n := pl_spines_le n k es S x
    have h2 := hTle x hx
    have h3 := hC x hx
    omega
  have hsumS : ∑ x ∈ G, cS x = 3 * n * wp n k := by
    simp only [cS]
    simp_rw [countP_spines]
    rw [Finset.sum_comm]
    have hv' (v : ℕ) (hvn : v ∈ Finset.range n) :
        (∑ x ∈ G, ∑ h' ∈ Finset.range (wd es), if x ∈ (plSpine n k S v h').1 then 1 else 0) =
          3 * wp n k := by
      rw [Finset.sum_comm]
      have hrow (h' : ℕ) (hh' : h' ∈ Finset.range (wd es)) :
          (∑ x ∈ G, if x ∈ (plSpine n k S v h').1 then 1 else 0) =
            if h' ∈ Finset.Icc (4 * h + 1) (4 * h + 3) then wp n k else 0 := by
        rw [← Finset.card_filter]
        exact spine_in_gap n k es hv S hh (Finset.mem_range.mp hvn) (Finset.mem_range.mp hh')
      rw [Finset.sum_congr rfl hrow, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (fun x hx => by
          rw [Finset.mem_Icc] at hx
          rw [Finset.mem_range]
          simp only [wd]
          omega),
        Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      congr 1
      omega
    rw [Finset.sum_congr rfl hv', Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hsumT : ∑ x ∈ G, cT x = if h < es.length then (ws n k + wb n k) * wp n k else 0 := by
    simp only [cT]
    simp_rw [countP_testsAll]
    rw [Finset.sum_comm]
    have hterm (t : ℕ) (ht : t ∈ Finset.range es.length) :
        (∑ x ∈ G, (plTests n k es S t (es.getD t (0, 0))).countP (fun q => decide (x ∈ q.1))) =
          if t = h then (ws n k + wb n k) * wp n k else 0 := by
      split_ifs with hth
      · subst hth
        rw [sum_countP_mem]
        exact tests_in_gap n k es hv S (Finset.mem_range.mp ht) _
      · exact Finset.sum_eq_zero fun x hx => htest x hx t ht hth
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hsumC : ∑ x ∈ G, cC x = 0 := Finset.sum_eq_zero fun x hx => hC x hx
  have hlen := (gap_len n k es hv hh).1
  unfold CyclicFill.pos plFree
  rw [← hG]
  simp_rw [hocc]
  rw [Finset.sum_tsub_distrib _ (fun x hx => hle x hx), Finset.sum_const, Nat.card_Ico,
    smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, hsumS, hsumT, hsumC]
  have hcard : gapEnd n k es h - gapStart n k h =
      gapCount n k es h + 3 * n + if h < es.length then ws n k + wb n k else 0 := by omega
  rw [hcard]
  split_ifs <;> ring_nf <;> omega

private theorem good_gap (hv : Valid n k es) (S : Finset ℕ) {h c : ℕ} (hh : h ≤ es.length)
    (hc : c < gapCount n k es h) :
    Good n k es ((gapStart n k h, []), (plFill n k es S h c, plDump n k es h c)) := by
  have hK : wK n k es = wK0 n k es + wr n k := rfl
  have hp : wr n k = wp n k + 1 := rfl
  have he := after_eq n k es h
  have hle := after_le n k es h
  have hge : gapStart n k h < gapEnd n k es h := by
    unfold gapCount at hc
    omega
  have hp0 : 0 < wp n k := by have := (valid_b n k es hv).2; simp only [wp]; omega
  have hmod : c % wp n k < wp n k := Nat.mod_lt _ hp0
  have hd : plDump n k es h c = plAfter n k es h + 1 + c % wp n k := rfl
  have hsub := CyclicFill.fill_subset (plFree n k es S) (gapStart n k h) (gapCount n k es h)
    (gapEnd n k es h) c
  unfold Good
  dsimp only
  refine ⟨CyclicFill.card_fill (plFree n k es S) (gapStart n k h)
    (pl_free_le n k es hv S hh) (pl_pos_total n k es hv S hh) hc, fun hm => ?_,
    fun x hx => ?_⟩
  · have := Finset.mem_Ico.mp (hsub hm)
    omega
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · have := Finset.mem_Ico.mp (hsub hx)
      omega

private theorem good_close {c : ℕ} (hc : c < wr n k) (a : List ℕ) :
    Good n k es ((wK0 n k es, a), ((Finset.Ico (wK0 n k es) (wK0 n k es + wr n k)).erase
      (wK0 n k es + c), wK0 n k es + c)) := by
  have hK : wK n k es = wK0 n k es + wr n k := rfl
  have hp : wr n k = wp n k + 1 := rfl
  unfold Good
  dsimp only
  refine ⟨by rw [card_Ico_erase (by omega)]; omega, by simp, fun x hx => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hx
  omega

private theorem good_all (hv : Valid n k es) (S : Finset ℕ) :
    ∀ q ∈ (jobs n k es).zip (plList n k es S), Good n k es q := by
  have l1 : (spineJobs n k es).length = (plSpines n k es S).length := by
    rw [length_spineJobs, pl_length_spines]
  have l2 : (spineJobs n k es ++ es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1).length =
      (plSpines n k es S ++ plTestsAll n k es S).length := by
    rw [List.length_append, List.length_append, l1, length_tests n k es hv,
      pl_length_testsAll n k es hv]
  have l3 : (spineJobs n k es ++ (es.zipIdx.flatMap fun q => testJobs n k es q.2 q.1) ++
      gapJobs n k es).length = (plSpines n k es S ++ plTestsAll n k es S ++
        plGaps n k es S).length := by
    simp only [List.length_append] at l2 ⊢
    rw [pl_length_gaps]
    omega
  intro q hq
  rw [jobs, plList, List.zip_append l3, List.zip_append l2, List.zip_append l1] at hq
  simp only [List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · rw [spineJobs, plSpines, zip_flatMap _ _ _ (fun v _ => by simp)] at hq
    simp only [List.zip_map', List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨v, hv', h, hh, rfl⟩ := hq
    exact good_spine n k es hv S hv' hh
  · rw [plTestsAll, zip_flatMap _ _ _ (fun q _ => by
      rw [length_testJobs n k es hv, pl_length_tests n k es hv])] at hq
    obtain ⟨⟨e, t⟩, het, hq⟩ := List.mem_flatMap.mp hq
    have ht : t < es.length := by
      have := List.mem_zipIdx het
      omega
    exact good_test n k es hv S ht e q hq
  · rw [gapJobs, plGaps, zip_flatMap _ _ _ (fun h _ => by simp)] at hq
    simp only [zip_replicate_map, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨h, hh, c, hc, rfl⟩ := hq
    exact good_gap n k es hv S (by omega) hc
  · rw [closeJobs, plClose, List.zip_map', List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    exact good_close n k es (List.mem_range.mp hc) _

private theorem good_at (hv : Valid n k es) (S : Finset ℕ) (j : Fin (rel n k es).length) :
    Good n k es (((jobs n k es).getD j (0, [])), ((plList n k es S).getD j (∅, 0))) := by
  have hj : (j : ℕ) < (jobs n k es).length := by simpa [length_rel] using j.isLt
  have hj' : (j : ℕ) < (plList n k es S).length := by rw [pl_length n k es hv]; exact hj
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  apply good_all n k es hv S
  have hz : (j : ℕ) < ((jobs n k es).zip (plList n k es S)).length := by
    rw [List.length_zip]; omega
  rw [← List.getElem_zip (h := hz)]
  exact List.getElem_mem hz

private theorem rel_get_eq (j : Fin (rel n k es).length) :
    (rel n k es).get j = ((jobs n k es).getD j (0, [])).1 := by
  have hj : (j : ℕ) < (jobs n k es).length := by simpa [length_rel] using j.isLt
  rw [List.getD_eq_getElem _ _ hj, List.get_eq_getElem]
  simp [rel]

private theorem plan_card (hv : Valid n k es) {S : Finset ℕ} (j : Fin (rel n k es).length) :
    (planA n k es S j).card = wp n k :=
  (good_at n k es hv S j).1

private theorem plan_disjoint (hv : Valid n k es) {S : Finset ℕ} (j : Fin (rel n k es).length) :
    planB n k es S j ∉ planA n k es S j :=
  (good_at n k es hv S j).2.1

private theorem plan_window (hv : Valid n k es) {S : Finset ℕ} (j : Fin (rel n k es).length) :
    ∀ x ∈ insert (planB n k es S j) (planA n k es S j), (rel n k es).get j ≤ x ∧ x < wK n k es := by
  rw [rel_get_eq]
  exact (good_at n k es hv S j).2.2

/-! ##### Precedence along spines and their branches -/

private def plTimes (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  insert (planB n k es S j) (planA n k es S j)

-- In a non-root row of the spine the starting and finishing boundaries both shift by one
-- exactly for a selected vertex. The root has the same finishing boundary as this rule gives.
private theorem pl_spine_bounds (hv : Valid n k es) {S : Finset ℕ} {v h x : ℕ}
    (hvn : v < n) (hh : h < wd es) (hx : x ∈ plTimes n k es S (spine es v h)) :
    x < (h + 1) * wr n k + (if v ∈ S then 1 else 0) ∧
      (0 < h → h * wr n k + (if v ∈ S then 1 else 0) ≤ x) := by
  have hlt : spine es v h < (plSpines n k es S).length := by
    rw [pl_length_spines, spine]
    exact lt_block hvn hh
  have he : (plList n k es S)[spine es v h]? = some (plSpine n k S v h) := by
    rw [plList, List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left hlt, spine, plSpines,
      getElem?_flatMap_const _ _ (c := wd es) (fun _ _ => by simp) (by simpa using hvn) hh]
    simp [hh]
  have hr : plRank S v ≤ v := (Finset.card_filter_le _ _).trans_eq (Finset.card_range v)
  have hb := valid_b n k es hv
  have hn : n = wb n k + k := by unfold wb at *; omega
  have hw : wr n k = 6 * wb n k + 1 := rfl
  have hp : wr n k = wp n k + 1 := rfl
  rw [Nat.succ_mul]
  simp only [plTimes, planA, planB, List.getD_eq_getElem?_getD, he, Option.getD_some,
    plSpine] at hx
  split_ifs at hx ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_erase, Finset.mem_Ico] at hx <;>
    omega

private theorem pl_spine_anc_bound (hv : Valid n k es) {S : Finset ℕ} {v h i x : ℕ}
    (hvn : v < n) (hh : h ≤ wd es) (hi : i ∈ (List.range h).map (spine es v))
    (hx : x ∈ plTimes n k es S i) : x < h * wr n k + (if v ∈ S then 1 else 0) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  have hal := List.mem_range.mp ha
  have hmul : (a + 1) * wr n k ≤ h * wr n k := Nat.mul_le_mul_right _ hal
  exact (pl_spine_bounds n k es hv hvn (hal.trans_le hh) hx).1.trans_le
    (Nat.add_le_add_right hmul _)

private theorem pl_probe_at (hv : Valid n k es) (S : Finset ℕ) {t q : ℕ}
    (ht : t < es.length) (hq : q < ws n k) :
    (plList n k es S)[testBase n k es t + q]? = (plProbes n k S t es[t])[q]? := by
  have hw : q < wq n k := by unfold wq; omega
  have h1 : t * wq n k + q < es.length * wq n k := lt_block ht hw
  have hbase : testBase n k es t + q = (plSpines n k es S).length + (t * wq n k + q) := by
    rw [pl_length_spines, testBase_eq, Nat.add_assoc]
  have hlt : testBase n k es t + q < (plSpines n k es S ++ plTestsAll n k es S).length := by
    rw [List.length_append, pl_length_spines, pl_length_testsAll n k es hv, testBase_eq]
    omega
  rw [plList, List.getElem?_append_left (by simp only [List.length_append] at hlt ⊢; omega),
    List.getElem?_append_left hlt, hbase, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, plTestsAll, getElem?_flatMap_const _ _ (c := wq n k)
      (fun _ _ => pl_length_tests n k es hv _ _ _) (by simpa using ht) hw]
  have hp : q < (plProbes n k S t es[t]).length := by rw [pl_length_probes n k es hv]; exact hq
  simp only [List.getElem_zipIdx, Nat.zero_add, plTests, List.append_assoc]
  rw [List.getElem?_append_left hp]

private theorem pl_end_bounds (hv : Valid n k es) {S : Finset ℕ} {t v q y : ℕ} (hq : q ≤ 1)
    (hy : y ∈ insert (plEnd n k S (wall n k t) v q).2 (plEnd n k S (wall n k t) v q).1) :
    y ≤ wall n k t ∧ (4 * (t + 1) - 1) * wr n k + (if v ∈ S then 1 else 0) ≤ y := by
  have he : (4 * (t + 1) - 1) * wr n k + wr n k = wall n k t := by
    rw [← Nat.succ_mul, show (4 * (t + 1) - 1).succ = 4 * (t + 1) by omega, wall]
  have hw : wr n k = 6 * wb n k + 1 := rfl
  have hb := valid_b n k es hv
  by_cases hz : v ∈ S
  · simp only [plEnd, hz, ↓reduceIte, plLate, Finset.mem_insert, Finset.mem_Ico] at hy ⊢
    omega
  · simp only [plEnd, hz, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hy ⊢
    omega

-- A probe finishes by the wall. In addition, its two possible endpoint positions start after
-- all their spine ancestors, and the remaining probes have no ancestors.
private theorem pl_probe_bounds (hv : Valid n k es) {S : Finset ℕ} {t q y : ℕ}
    (ht : t < es.length) (hq : q < ws n k)
    (hy : y ∈ plTimes n k es S (testBase n k es t + q)) :
    y ≤ wall n k t ∧ ∀ i ∈ anc n k es (testBase n k es t + q), ∀ x ∈ plTimes n k es S i, x < y := by
  have hw : q < wq n k := by unfold wq; omega
  rw [anc_test n k es hv ht hw, testJobs_probe n k es hv t _ hq]
  simp only [plTimes, planA, planB, List.getD_eq_getElem?_getD, pl_probe_at n k es hv S ht hq] at hy
  have he := hv.2.2 es[t] (List.getElem_mem ht)
  have ha : 4 * (t + 1) - 1 ≤ wd es := by unfold wd; omega
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · interval_cases q
    · rw [probes_zero]
      have hb := pl_end_bounds n k es hv (S := S) (t := t) (v := es[t].1) (q := 0) (by decide)
        (by simpa [plProbes] using hy)
      exact ⟨hb.1, fun _ hi _ hx =>
        (pl_spine_anc_bound n k es hv (he.1.trans he.2) ha hi hx).trans_le hb.2⟩
    · rw [probes_one]
      have hb := pl_end_bounds n k es hv (S := S) (t := t) (v := es[t].2) (q := 1) (by decide)
        (by simpa [plProbes] using hy)
      exact ⟨hb.1, fun _ hi _ hx => (pl_spine_anc_bound n k es hv he.2 ha hi hx).trans_le hb.2⟩
  · rw [probes_fixed n k es t _ h2]
    have hlen : q - 2 < wb n k - k - 1 := by unfold ws at hq; omega
    rw [plProbes, List.getElem?_append_right (by simpa using h2)] at hy
    simp [hlen, plLate] at hy
    exact ⟨by omega, fun i hi => (List.not_mem_nil hi).elim⟩

private theorem plan_prec (hv : Valid n k es) {S : Finset ℕ}
    (i j : Fin (rel n k es).length) (hij : Prec (arcs n k es) i j) :
    ∀ x ∈ insert (planB n k es S i) (planA n k es S i),
      ∀ y ∈ insert (planB n k es S j) (planA n k es S j), x < y := by
  intro x hx y hy
  have hlow := (plan_window n k es hv j _ hy).1
  change x ∈ plTimes n k es S i at hx
  change y ∈ plTimes n k es S j at hy
  obtain ⟨hj, ha⟩ := (mem_arcs n k es).mp hij
  rcases index_cases n k es hv j with ⟨v, h, hvn, hh, he⟩ | ⟨t, a, ht, hw, he⟩ | ⟨h₁, h₂⟩ |
    ⟨c, hc, he⟩ | hbad
  · rw [he, anc_spine n k es hvn hh] at ha
    rw [he] at hy
    have hp : 0 < h := by
      obtain ⟨z, hz, -⟩ := List.mem_map.mp ha
      exact Nat.zero_lt_of_lt (List.mem_range.mp hz)
    exact (pl_spine_anc_bound n k es hv hvn hh.le ha hx).trans_le
      ((pl_spine_bounds n k es hv hvn hh hy).2 hp)
  · rw [he] at ha hy
    rcases Nat.lt_or_ge a (ws n k) with hq | hq
    · exact (pl_probe_bounds n k es hv ht hq hy).2 _ ha _ hx
    rcases Nat.lt_or_ge a (2 * ws n k) with ha' | ha'
    · obtain ⟨q, rfl⟩ : ∃ q, a = ws n k + q := ⟨a - ws n k, by omega⟩
      have hqs : q < ws n k := by omega
      have hrel : (rel n k es).get j = wall n k t + 1 := by
        apply get_of_getElem?
        rw [he]
        exact rel_starter n k es hv ht hqs
      rw [hrel] at hlow
      have hanc : anc n k es (testBase n k es t + (ws n k + q)) =
          anc n k es (testBase n k es t + q) ++ [testBase n k es t + q] := by
        obtain ⟨_, _, hp, hc, -⟩ := probe_data n k es hv ht hqs
        rw [anc, anc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hc, hp]
        rfl
      rw [hanc] at ha
      rcases List.mem_append.mp ha with hi | hi
      · have hm : planB n k es S (testBase n k es t + q) ∈
            plTimes n k es S (testBase n k es t + q) := Finset.mem_insert_self _ _
        have hb := pl_probe_bounds n k es hv ht hqs hm
        exact ((hb.2 _ hi _ hx).trans_le hb.1).trans_le (by omega)
      · rw [List.mem_singleton.mp hi] at hx
        exact (pl_probe_bounds n k es hv ht hqs hx).1.trans_lt hlow
    · rw [anc_test n k es hv ht hw, testJobs_rest n k es hv t _ ha'] at ha
      exact (List.not_mem_nil ha).elim
  · rw [anc_gap n k es hv h₁ h₂] at ha
    exact (List.not_mem_nil ha).elim
  · rw [he, anc_close n k es hv hc] at ha
    split_ifs at ha with hcn
    · have hr : (rel n k es).get j = wK0 n k es := by
        apply get_of_getElem?
        rw [he]
        exact rel_close n k es hv hc
      have hbound := pl_spine_anc_bound n k es hv hcn le_rfl ha hx
      rw [hr, wK0] at hlow
      split at hbound <;> omega
    · exact (List.not_mem_nil ha).elim
  · omega

/-! ##### The `A` load of a test row -/

private theorem pl_wall_div {t o : ℕ} (ho : o < wr n k) :
    (wall n k t + o) / wr n k = 4 * t + 4 := by
  apply Nat.div_eq_of_lt_le
  · simp only [wall]; nlinarith
  · simp only [wall, Nat.succ_mul]; nlinarith

-- Spine jobs at slot `T + o` of the test row of edge `t`.
private theorem pl_wall_spines (hv : Valid n k es) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hk : S.card = k) {t o : ℕ} (ht : t < es.length) (ho : o < wr n k) :
    (plSpines n k es S).countP (fun q => decide (wall n k t + o ∈ q.1)) ≤
      if o = 0 then wb n k else if o ≤ wb n k then n - 1 else n := by
  obtain ⟨hn, hb4, hkb, hp, hr, hs⟩ := pl_nums n k es hv
  have hd : 4 * t + 4 < wd es := by simp only [wd]; omega
  rw [countP_spines]
  simp only [pl_spine_count, pl_wall_div n k ho, hd, ↓reduceIte]
  rw [← Finset.card_filter]
  have hrow : (4 * t + 4) * wr n k = wall n k t := by simp only [wall]; ring
  have h0 : 4 * t + 4 ≠ 0 := by omega
  split_ifs with ho0 hob
  · -- slot `T`: no late spine
    rw [← card_early n k hS hk]
    apply Finset.card_le_card
    intro v hv'
    simp only [Finset.mem_filter, Finset.mem_range] at hv' ⊢
    refine ⟨hv'.1, fun hvS => ?_⟩
    have := hv'.2
    simp only [plSpine, h0, hvS, ↓reduceIte, Finset.mem_Ico, hrow, ho0] at this
    omega
  · -- the early spine of rank `o - 1` has its `B` here
    obtain ⟨v0, hv0, hv0S, hrk⟩ := pl_rank_surj n k hS hk (j := o - 1) (by omega)
    calc _ ≤ ((Finset.range n).erase v0).card := by
          apply Finset.card_le_card
          intro v hv'
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hv' ⊢
          refine ⟨fun hvv => ?_, hv'.1⟩
          subst hvv
          have := hv'.2
          simp only [plSpine, h0, hv0S, ↓reduceIte, Finset.mem_erase, hrow, hrk] at this
          omega
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hv0), Finset.card_range]
  · exact (Finset.card_filter_le _ _).trans (by simp)

-- Crossing jobs at slot `T + o`.
private theorem pl_wall_cross (hv : Valid n k es) {T o : ℕ} (ho : o < wr n k) :
    ((Finset.range (2 * wb n k)).filter fun i => T + o ∈ (plCross n k T i).1).card ≤
      if o = 0 then 2 * wb n k
      else if 2 * wb n k + 1 ≤ o ∧ o ≤ 3 * wb n k ∨ 5 * wb n k + 1 ≤ o then wb n k - 1
      else wb n k := by
  obtain ⟨hn, hb4, hkb, hp, hr, hs⟩ := pl_nums n k es hv
  set b := wb n k
  have hmem (i : ℕ) : T + o ∈ (plCross n k T i).1 ↔ (o = 0 ∨
      (plHalf n k i + 1 ≤ o ∧ o ≤ plHalf n k i + 3 * b ∧ o ≠ plCrossHole n k i)) := by
    simp only [plCross, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro (⟨-, h⟩ | ⟨hne, h1, h2⟩)
      · left; omega
      · right; refine ⟨by omega, by omega, fun h => hne (by omega)⟩
    · rintro (h | ⟨h1, h2, hne⟩)
      · left; omega
      · right; refine ⟨fun h => hne (by omega), by omega, by omega⟩
  have hhalf (i : ℕ) : plHalf n k i = if i < b then 0 else 3 * b := rfl
  have hhole (i : ℕ) (hi : i < 2 * b) :
      plCrossHole n k i = if i < b then 2 * b + i + 1 else 4 * b + i + 1 := by
    simp only [plCrossHole, plHalf]
    split_ifs with hib
    · rw [Nat.mod_eq_of_lt hib]; ring
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  split_ifs with ho0 hcase
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · -- a hole of the active half lies at `o`
    rcases hcase with ⟨h1, h2⟩ | h3
    · calc _ ≤ ((Finset.range b).erase (o - 2 * b - 1)).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hmem, ho0,
              false_or] at hi ⊢
            obtain ⟨hi2, h1', h2', hne⟩ := hi
            rw [hhalf] at h1' h2'
            rw [hhole i hi2] at hne
            split_ifs at h1' h2' hne with hib <;> refine ⟨?_, ?_⟩ <;> omega
        _ = b - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    · calc _ ≤ ((Finset.Ico b (2 * b)).erase (o - 4 * b - 1)).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Ico, hmem,
              ho0, false_or] at hi ⊢
            obtain ⟨hi2, h1', h2', hne⟩ := hi
            rw [hhalf] at h1' h2'
            rw [hhole i hi2] at hne
            split_ifs at h1' h2' hne with hib <;> refine ⟨?_, ?_, ?_⟩ <;> omega
        _ = b - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr (by omega)), Nat.card_Ico]
            omega
  · -- only one half is active
    by_cases hlow : o ≤ 3 * b
    · calc _ ≤ (Finset.range b).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range, hmem, ho0, false_or] at hi ⊢
            obtain ⟨hi2, h1', h2', -⟩ := hi
            rw [hhalf] at h1' h2'
            split_ifs at h1' h2' with hib <;> omega
        _ = b := Finset.card_range _
    · calc _ ≤ (Finset.Ico b (2 * b)).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hmem, ho0,
              false_or] at hi ⊢
            obtain ⟨hi2, h1', h2', -⟩ := hi
            rw [hhalf] at h1' h2'
            split_ifs at h1' h2' with hib <;> omega
        _ = b := by rw [Nat.card_Ico]; omega

-- Ordinary jobs at slot `T + o`.
private theorem pl_wall_ord (hv : Valid n k es) {T o : ℕ} :
    ((Finset.range (3 * wb n k)).filter fun i => T + o ∈ (plOrd n k T i).1).card ≤
      if wb n k + 1 ≤ o ∧ o ≤ 2 * wb n k ∨ 3 * wb n k + 1 ≤ o ∧ o ≤ 5 * wb n k then
        3 * wb n k - 1 else 3 * wb n k := by
  obtain ⟨hn, hb4, hkb, hp, hr, hs⟩ := pl_nums n k es hv
  set b := wb n k
  split_ifs with hcase
  · have hi0 : ∃ i0 < 3 * b, plOrdHole n k i0 = o := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨o - b - 1, by omega, by simp only [plOrdHole]; split_ifs <;> omega⟩
      · exact ⟨o - 2 * b - 1, by omega, by simp only [plOrdHole]; split_ifs <;> omega⟩
    obtain ⟨i0, hi0, hh⟩ := hi0
    calc _ ≤ ((Finset.range (3 * b)).erase i0).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hi ⊢
          refine ⟨fun hii => ?_, hi.1⟩
          subst hii
          have := hi.2
          simp only [plOrd, Finset.mem_erase, hh] at this
          exact this.1 rfl
      _ = 3 * b - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi0), Finset.card_range]
  · exact (Finset.card_filter_le _ _).trans (by simp)

private theorem pl_countP_map_range {β : Type*} (f : ℕ → β) (m : ℕ) (P : β → Prop)
    [DecidablePred P] :
    ((List.range m).map f).countP (fun q => decide (P q)) =
      ((Finset.range m).filter fun i => P (f i)).card := by
  rw [List.countP_map, countP_range, Finset.card_filter]
  simp only [Function.comp, decide_eq_true_eq]

-- All jobs of the test of edge `t` at slot `T + o` of its row.
private theorem pl_wall_tests (hv : Valid n k es) (S : Finset ℕ) {t o : ℕ} (e : ℕ × ℕ)
    (ho : o < wr n k) :
    (plTests n k es S t e).countP (fun q => decide (wall n k t + o ∈ q.1)) ≤
      (if o = 0 then 0 else ws n k) +
      (if o = 0 then 2 * wb n k
        else if 2 * wb n k + 1 ≤ o ∧ o ≤ 3 * wb n k ∨ 5 * wb n k + 1 ≤ o then wb n k - 1
        else wb n k) +
      (if wb n k + 1 ≤ o ∧ o ≤ 2 * wb n k ∨ 3 * wb n k + 1 ≤ o ∧ o ≤ 5 * wb n k then
        3 * wb n k - 1 else 3 * wb n k) := by
  simp only [plTests, List.countP_append]
  have h1 : (plProbes n k S t e).countP (fun q => decide (wall n k t + o ∈ q.1)) = 0 := by
    rw [List.countP_eq_zero]
    intro q hq hxq
    have := Finset.mem_Ico.mp (pl_probe_sub n k S t e q hq (by simpa using hxq))
    omega
  have h2 : ((List.range (ws n k)).map fun q =>
      (Finset.Ico (wall n k t + 1) (wall n k t + wr n k),
        plDump n k es (t + 1) (gapCount n k es (t + 1) + q))).countP
          (fun q => decide (wall n k t + o ∈ q.1)) ≤ if o = 0 then 0 else ws n k := by
    rw [pl_countP_map_range]
    split_ifs with ho0
    · apply Nat.le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      simp only [Finset.mem_Ico] at hq
      omega
    · exact (Finset.card_filter_le _ _).trans (by simp)
  have h3 := pl_wall_cross n k es hv (T := wall n k t) ho
  have h4 := pl_wall_ord n k es hv (T := wall n k t) (o := o)
  rw [pl_countP_map_range (plCross n k (wall n k t)) _ (fun q => wall n k t + o ∈ q.1),
    pl_countP_map_range (plOrd n k (wall n k t)) _ (fun q => wall n k t + o ∈ q.1), h1]
  omega

-- At a test row the fixed jobs fill exactly the `p` singleton machines; we only need `≤`.
private theorem pl_fixed_wall (hv : Valid n k es) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hk : S.card = k) {t o : ℕ} (ht : t < es.length) (ho : o < wr n k) :
    (plSpines n k es S ++ plTestsAll n k es S ++ plClose n k es).countP
      (fun q => decide (wall n k t + o ∈ q.1)) ≤ wp n k := by
  obtain ⟨hn, hb4, hkb, hp, hr, hs⟩ := pl_nums n k es hv
  have hK := (num_wall n k es ht).2
  rw [List.countP_append, List.countP_append, pl_close_zero n k es (by omega), add_zero,
    countP_testsAll]
  have hsp := pl_wall_spines n k es hv hS hk ht ho
  have hte : (∑ t' ∈ Finset.range es.length, (plTests n k es S t' (es.getD t' (0, 0))).countP
      (fun q => decide (wall n k t + o ∈ q.1))) =
        (plTests n k es S t (es.getD t (0, 0))).countP
          (fun q => decide (wall n k t + o ∈ q.1)) := by
    rw [Finset.sum_eq_single t]
    · intro t' _ hne
      apply pl_tests_out
      intro hmem
      have hmem' : wall n k t + o ∈ Finset.Ico (wall n k t - wr n k) (wall n k t + wr n k) := by
        simp only [Finset.mem_Ico]; omega
      exact hne (pl_wall_disj n k hmem hmem')
    · intro hn'
      exact absurd (Finset.mem_range.mpr ht) hn'
  rw [hte]
  have hts := pl_wall_tests n k es hv S (t := t) (es.getD t (0, 0)) ho
  rw [hp]
  split_ifs at hsp hts <;> omega

-- Spines, tests and closing jobs never exceed the `p` singleton machines.
private theorem pl_fixed_le (hv : Valid n k es) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hk : S.card = k) (x : ℕ) :
    (plSpines n k es S ++ plTestsAll n k es S ++ plClose n k es).countP
      (fun q => decide (x ∈ q.1)) ≤ wp n k := by
  obtain ⟨hn, hb4, hkb, hp, hr, hs⟩ := pl_nums n k es hv
  by_cases hK : wK0 n k es ≤ x
  · -- the closing block
    have hsp : (plSpines n k es S).countP (fun q => decide (x ∈ q.1)) = 0 := by
      rw [countP_spines]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [pl_spine_count]
      have : wd es ≤ x / wr n k := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        simp only [wK0] at hK
        omega
      simp [show ¬ x / wr n k < wd es by omega]
    have hte : (plTestsAll n k es S).countP (fun q => decide (x ∈ q.1)) = 0 := by
      rw [countP_testsAll]
      refine Finset.sum_eq_zero fun t ht => pl_tests_out n k es S t _ ?_
      have := (num_wall n k es (Finset.mem_range.mp ht)).2
      simp only [Finset.mem_Ico]
      omega
    rw [List.countP_append, List.countP_append, hsp, hte]
    simpa using pl_close_le n k es x
  · by_cases hw : ∃ t < es.length, wall n k t ≤ x ∧ x < wall n k t + wr n k
    · obtain ⟨t, ht, h1, h2⟩ := hw
      have := pl_fixed_wall n k es hv hS hk ht (o := x - wall n k t) (by omega)
      rwa [Nat.add_sub_cancel' h1] at this
    · -- a gap slot: spines, at most one test before its wall
      push Not at hw hK
      rw [List.countP_append, List.countP_append, pl_close_zero n k es hK, add_zero]
      have hsp := pl_spines_le n k es S x
      have hte : (plTestsAll n k es S).countP (fun q => decide (x ∈ q.1)) ≤
          ws n k + 2 * wb n k := by
        rw [countP_testsAll]
        apply sum_le_of_single (fun t => x ∈ Finset.Ico (wall n k t - wr n k) (wall n k t + wr n k))
        · intro t _ t' _ h h'
          exact pl_wall_disj n k h h'
        · intro t _ hnot
          exact pl_tests_out n k es S t _ hnot
        · intro t ht
          by_cases hx : x < wall n k t
          · exact pl_tests_before n k es hv S t _ hx
          · by_cases hx' : x < wall n k t + wr n k
            · exact absurd (hw t (Finset.mem_range.mp ht) (by omega)) (by omega)
            · rw [pl_tests_out n k es S t _ (by simp only [Finset.mem_Ico]; omega)]
              exact Nat.zero_le _
      omega

-- `A` load: exactly `p` from slot `p` on (selection, test rows, gaps with cyclic fillers).
private theorem plan_loadA (hv : Valid n k es) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hk : S.card = k) (x : ℕ) :
    (Finset.univ.filter fun j : Fin (rel n k es).length => x ∈ planA n k es S j).card ≤ wp n k := by
  have hN : (plList n k es S).length = (rel n k es).length := by
    rw [pl_length n k es hv S, length_rel]
  have hc := pl_card_filter (plList n k es S) hN (fun q => x ∈ q.1) (∅, 0)
  refine le_of_eq_of_le hc ?_
  have hF := pl_fixed_le n k es hv hS hk x
  have hG := pl_gaps_le n k es S x
  simp only [plFree] at hG
  simp only [plList, List.countP_append] at hF hG ⊢
  omega

/-! ##### Load on the final pool -/

namespace BLoad

open Finset

private def hit (x y : ℕ) : ℕ := if y = x then 1 else 0
private def count (x : ℕ) (L : List (Finset ℕ × ℕ)) := (L.map fun q => hit x q.2).sum

private theorem append (x : ℕ) (L M : List (Finset ℕ × ℕ)) :
    count x (L ++ M) = count x L + count x M := by simp [count]

private theorem flat {α : Type} (x : ℕ) (L : List α) (f : α → List (Finset ℕ × ℕ)) :
    count x (L.flatMap f) = (L.map fun a => count x (f a)).sum := by
  induction L with
  | nil => simp [count]
  | cons a L ih => rw [List.flatMap_cons, append, ih, List.map_cons, List.sum_cons]

private theorem indexed (x d : ℕ) (f : ℕ → Finset ℕ × ℕ) :
    count x ((List.range d).map f) = ∑ j ∈ range d, hit x (f j).2 := by
  rw [count, List.map_map, sum_map_range]
  rfl

private theorem many (x d : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range d, hit x (f j)) = ((range d).filter fun j => f j = x).card := by
  unfold hit
  rw [Finset.sum_boole, Nat.cast_id]

private theorem one (x d : ℕ) (f : ℕ → ℕ)
    (hinj : ∀ i < d, ∀ j < d, f i = f j → i = j) :
    (∑ j ∈ range d, hit x (f j)) ≤ 1 := by
  rw [many, Finset.card_le_one]
  intro i hi j hj
  obtain ⟨hi, ei⟩ := mem_filter.mp hi
  obtain ⟨hj, ej⟩ := mem_filter.mp hj
  exact hinj _ (mem_range.mp hi) _ (mem_range.mp hj) (ei.trans ej.symm)

private theorem empty (x d : ℕ) (f : ℕ → ℕ) (h : ∀ i < d, f i ≠ x) :
    (∑ j ∈ range d, hit x (f j)) = 0 :=
  sum_eq_zero fun j hj => ite_eq_right (h j (mem_range.mp hj))

-- Gap fillers and the preceding starters share one cyclic enumeration.
private def dump (x h : ℕ) := ∑ c ∈ range (gapCount n k es h + ws n k), hit x (plDump n k es h c)

private theorem dump_le (hv : Valid n k es) (x h : ℕ) (hh : h ≤ es.length) :
    dump n k es x h ≤ 3 := by
  obtain ⟨hb, hb'⟩ := valid_b n k es hv
  have hp : 0 < wp n k := by unfold wp; omega
  have hs : gapCount n k es h + ws n k ≤ 3 * wp n k := by
    have hn : n = wb n k + k := by unfold wb at *; omega
    have hk := hv.1
    rw [gap_size_eq n k es hv hh]
    unfold gapSize wr ws wp
    split_ifs <;> omega
  rw [dump, many, ← card_range 3]
  refine card_le_card_of_injOn (fun i => i / wp n k) ?_ ?_
  · intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hi'.trans_le hs))
  · intro i hi j hj e
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hm := Nat.add_left_cancel (show plAfter n k es h + 1 + i % wp n k =
      plAfter n k es h + 1 + j % wp n k from eq)
    change i / wp n k = j / wp n k at e
    have hi' := Nat.mod_add_div i (wp n k)
    rw [e, hm, Nat.mod_add_div] at hi'
    exact hi'.symm

private theorem dump_outside (hv : Valid n k es) (x h : ℕ)
    (hout : x ≤ plAfter n k es h ∨ plAfter n k es h + wr n k ≤ x) :
    dump n k es x h = 0 := by
  have hp : 0 < wp n k := by have := (valid_b n k es hv).2; unfold wp; omega
  apply empty
  intro i _
  have := Nat.mod_lt i hp
  unfold plDump
  unfold wr at hout
  omega

private theorem hole_cross (hv : Valid n k es) {i : ℕ} (hi : i < 2 * wb n k) :
    plCrossHole n k i = if i < wb n k then 2 * wb n k + i + 1 else 4 * wb n k + i + 1 := by
  have hb := (valid_b n k es hv).2
  unfold plCrossHole plHalf
  by_cases h : i < wb n k
  · rw [Nat.mod_eq_of_lt h, ite_eq_left h, ite_eq_left h, zero_add]
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega : i - wb n k < wb n k),
      ite_eq_right h, ite_eq_right h]
    omega

private def holes (x T : ℕ) :=
  (∑ i ∈ range (2 * wb n k), hit x (T + plCrossHole n k i)) +
  ∑ i ∈ range (3 * wb n k), hit x (T + plOrdHole n k i)

private theorem holes_le (hv : Valid n k es) (x T : ℕ) : holes n k x T ≤ 1 := by
  have hc : (∑ i ∈ range (2 * wb n k), hit x (T + plCrossHole n k i)) ≤ 1 := by
    apply one
    intro i hi j hj e
    rw [hole_cross n k es hv hi, hole_cross n k es hv hj] at e
    split_ifs at e <;> omega
  by_cases hex : ∃ i < 2 * wb n k, T + plCrossHole n k i = x
  · obtain ⟨i, hi, e⟩ := hex
    have ho (j) (hj : j < 3 * wb n k) : T + plOrdHole n k j ≠ x := by
      rw [hole_cross n k es hv hi] at e
      unfold plOrdHole
      split_ifs at * <;> omega
    rw [holes, empty x _ (fun j => T + plOrdHole n k j) ho, add_zero]
    exact hc
  · push Not at hex
    rw [holes, empty x _ (fun i => T + plCrossHole n k i) hex, zero_add]
    apply one
    intro i hi j hj e
    unfold plOrdHole at e
    split_ifs at e <;> omega

private theorem holes_outside (hv : Valid n k es) (x T : ℕ)
    (hout : x ≤ T + wb n k ∨ T + wr n k ≤ x) : holes n k x T = 0 := by
  have hr : wr n k = 6 * wb n k + 1 := rfl
  unfold holes
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · apply empty
    intro i hi
    rw [hole_cross n k es hv hi]
    split <;> omega
  · apply empty
    intro i hi
    unfold plOrdHole
    split <;> omega

private theorem probes_at (hv : Valid n k es) {S : Finset ℕ} {e : ℕ × ℕ}
    (hind : ¬ (e.1 ∈ S ∧ e.2 ∈ S)) (t : ℕ) :
    count (wall n k t) (plProbes n k S t e) ≤ wb n k - k := by
  have hb := valid_b n k es hv
  have hw : wr n k ≤ wall n k t := Nat.le_mul_of_pos_left _ (by omega)
  have hr : wr n k = 6 * wb n k + 1 := rfl
  simp only [count, plProbes, List.map_append, List.sum_append, List.map_replicate,
    List.sum_replicate, smul_eq_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    plEnd, plLate, hit]
  split_ifs <;> simp only [add_zero, mul_one] <;>
    first | omega | exact (hind ⟨by assumption, by assumption⟩).elim

private theorem probes_off (hv : Valid n k es) (S : Finset ℕ) (e : ℕ × ℕ) (t x : ℕ)
    (hx : x ≠ wall n k t) : count x (plProbes n k S t e) ≤ 1 ∧
      (x ≤ wall n k t - wr n k + wb n k ∨ wall n k t < x →
        count x (plProbes n k S t e) = 0) := by
  have hb := valid_b n k es hv
  have hw : wr n k ≤ wall n k t := Nat.le_mul_of_pos_left _ (by omega)
  have hr : wr n k = 6 * wb n k + 1 := rfl
  simp only [count, plProbes, List.map_append, List.sum_append, List.map_replicate,
    List.sum_replicate, smul_eq_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    plEnd, plLate, hit, ite_eq_right (Ne.symm hx), mul_zero, add_zero]
  split_ifs <;> omega

-- At inner offsets the early ranks are distinct. At block boundaries only late spines run.
private def spineBound (x : ℕ) :=
  if wd es * wr n k < x then 0 else if x = wp n k then wb n k else
  if x % wr n k = 0 then k else if x % wr n k ≤ wb n k then 1 else 0

private theorem spine_le (hv : Valid n k es) {S : Finset ℕ} (hS : S ⊆ range n) (hk : S.card = k)
    (x : ℕ) : count x (plSpines n k es S) ≤ spineBound n k es x := by
  classical
  have hb := valid_b n k es hv
  have hp : wp n k = 6 * wb n k := rfl
  have hr : wr n k = wp n k + 1 := rfl
  let f (v i : ℕ) := (plSpine n k S v i).2
  have bounds (v) (hv' : v < n) (i) : i * wr n k < f v i ∧ f v i ≤ (i + 1) * wr n k := by
    dsimp only [f, plSpine]
    rw [Nat.succ_mul]
    by_cases h0 : i = 0
    · subst i
      simp only [zero_mul, zero_add, ↓reduceIte]
      split <;> omega
    rw [ite_eq_right h0]
    split
    · dsimp; omega
    · rename_i he
      have := pl_rank_lt n k hS hk hv' he
      dsimp; omega
  let V := (range n).filter fun v => ∃ i ∈ range (wd es), f v i = x
  have hsub : count x (plSpines n k es S) ≤ V.card := by
    rw [plSpines, flat, sum_map_range]
    unfold V
    suffices h : (∑ v ∈ range n, count x ((List.range (wd es)).map (plSpine n k S v))) ≤
        ∑ v ∈ range n, if ∃ i ∈ range (wd es), f v i = x then 1 else 0 by
      rwa [sum_boole, Nat.cast_id] at h
    refine sum_le_sum fun v hvm => ?_
    have hv' := mem_range.mp hvm
    rw [indexed]
    split
    · apply one
      intro i _ j _ he
      have h1 := bounds v hv' i
      have h2 := bounds v hv' j
      change f v i = f v j at he
      rcases lt_trichotomy i j with h | h | h
      · have := Nat.mul_le_mul_right (wr n k) (show i + 1 ≤ j from h)
        omega
      · exact h
      · have := Nat.mul_le_mul_right (wr n k) (show j + 1 ≤ i from h)
        omega
    · rename_i h
      apply le_of_eq
      apply empty
      exact fun i hi he => h ⟨i, mem_range.mpr hi, he⟩
  apply hsub.trans
  have info (v) (h : v ∈ V) : x ≤ wd es * wr n k ∧
      (v ∈ S → x % wr n k = 0) ∧
      (v ∉ S → x = wp n k ∨ (x % wr n k = 1 + plRank S v ∧ 1 + plRank S v ≤ wb n k)) := by
    obtain ⟨hv', i, hi, he⟩ := mem_filter.mp h
    have hlt := mem_range.mp hv'
    have hle := (bounds v hlt i).2.trans (Nat.mul_le_mul_right (wr n k) (mem_range.mp hi))
    refine ⟨he ▸ hle, ?_, ?_⟩
    · intro hs
      rw [← he]
      by_cases hi0 : i = 0
      · simp [f, plSpine, hi0, hs, hr]
      · simp [f, plSpine, hi0, hs, Nat.add_mod_right]
    · intro hs
      rw [← he]
      by_cases hi0 : i = 0
      · exact Or.inl (by simp [f, plSpine, hi0, hs])
      have hvb := pl_rank_lt n k hS hk hlt hs
      right
      rw [show f v i = i * wr n k + (1 + plRank S v) by simp [f, plSpine, hi0, hs, add_assoc],
        Nat.mul_add_mod_of_lt (by omega : 1 + plRank S v < wr n k)]
      omega
  rcases V.eq_empty_or_nonempty with he | ⟨v, hv'⟩
  · simp [he]
  unfold spineBound
  rw [ite_eq_right (info v hv').1.not_gt]
  by_cases hxp : x = wp n k
  · rw [ite_eq_left hxp, ← card_early n k hS hk]
    apply card_le_card
    intro u hu
    refine mem_filter.mpr ⟨(mem_filter.mp hu).1, fun hs => ?_⟩
    have hm := (info u hu).2.1 hs
    rw [hxp, Nat.mod_eq_of_lt (by omega : wp n k < wr n k)] at hm
    omega
  rw [ite_eq_right hxp]
  by_cases hm : x % wr n k = 0
  · rw [ite_eq_left hm, ← hk]
    apply card_le_card
    intro u hu
    by_contra hs
    have := ((info u hu).2.2 hs).resolve_left hxp
    omega
  rw [ite_eq_right hm]
  have early (u) (hu : u ∈ V) : u ∉ S ∧ x % wr n k = 1 + plRank S u ∧
      1 + plRank S u ≤ wb n k := by
    have hs : u ∉ S := fun hs => hm ((info u hu).2.1 hs)
    exact ⟨hs, ((info u hu).2.2 hs).resolve_left hxp⟩
  have := early v hv'
  rw [ite_eq_left (by omega : x % wr n k ≤ wb n k), card_le_one]
  intro u hu v hv'
  obtain ⟨huS, he, -⟩ := early u hu
  obtain ⟨hvS, he', -⟩ := early v hv'
  exact pl_rank_inj huS hvS (by omega)

private def localLoad (S : Finset ℕ) (x t : ℕ) :=
  count x (plProbes n k S t (es.getD t (0, 0))) + holes n k x (wall n k t) + dump n k es x t

private theorem local_support (hv : Valid n k es) (S : Finset ℕ) (x t : ℕ) (ht : t < es.length)
    (h : localLoad n k es S x t ≠ 0) :
    wall n k t - wr n k < x ∧ x < wall n k t + wr n k := by
  by_contra! ho
  have hr : wr n k = wp n k + 1 := rfl
  have hw : wr n k ≤ wall n k t := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ := (probes_off n k es hv S (es.getD t (0, 0)) t x (by omega)).2 (by omega)
  have h₂ := holes_outside n k es hv x (wall n k t) (by omega)
  have h₃ := dump_outside n k es hv x t (by rw [plAfter, ite_eq_left ht]; omega)
  exact h (by rw [localLoad, h₁, h₂, h₃])

private theorem inner (x i : ℕ) (hi : 0 < i)
    (hlo : i * wr n k < x) (hhi : x < i * wr n k + wr n k) :
    spineBound n k es x ≤ 1 ∧ (i * wr n k + wb n k < x → spineBound n k es x = 0) := by
  have h := Nat.le_mul_of_pos_left (wr n k) hi
  have hr : wr n k = wp n k + 1 := rfl
  have hm : x % wr n k = x - i * wr n k := by
    have eq := Nat.mul_add_mod_of_lt (a := i) (b := wr n k) (c := x - i * wr n k) (by omega)
    rwa [Nat.add_sub_of_le hlo.le] at eq
  unfold spineBound
  split_ifs <;> omega

private theorem common (hv : Valid n k es) (x : ℕ) : spineBound n k es x ≤ wb n k := by
  have := valid_b n k es hv
  unfold spineBound
  split_ifs <;> omega

private theorem local_le (hv : Valid n k es) {S : Finset ℕ}
    (hind : ∀ e ∈ es, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) (x t : ℕ) (ht : t < es.length) :
    spineBound n k es x + localLoad n k es S x t ≤ wb n k := by
  by_cases h0 : localLoad n k es S x t = 0
  · rw [h0, add_zero]
    exact common n k es hv x
  obtain ⟨hlo, hhi⟩ := local_support n k es hv S x t ht h0
  have hb := valid_b n k es hv
  have hr : wr n k = wp n k + 1 := rfl
  have hw : wr n k ≤ wall n k t := Nat.le_mul_of_pos_left _ (by omega)
  have ha : plAfter n k es t = wall n k t := ite_eq_left ht
  unfold localLoad
  rcases lt_trichotomy x (wall n k t) with hx | hx | hx
  · have ht' : (4 * t + 3) * wr n k + wr n k = wall n k t := by
      rw [← Nat.succ_mul, show (4*t+3).succ = 4*(t+1) by omega]; rfl
    have hs := (inner n k es x (4*t+3) (by omega) (by omega) (by omega)).1
    have hp := (probes_off n k es hv S (es.getD t (0, 0)) t x hx.ne).1
    rw [holes_outside n k es hv _ _ (by omega), dump_outside n k es hv _ _ (by omega)]
    omega
  · subst x
    have he := hind (es.getD t (0, 0)) (by
      rw [List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem ht)
    have hp := probes_at n k es hv he t
    have hs : spineBound n k es (wall n k t) ≤ k := by
      have hm : wall n k t % wr n k = 0 := Nat.mul_mod_left _ _
      unfold spineBound
      split_ifs <;> omega
    rw [holes_outside n k es hv _ _ (by omega), dump_outside n k es hv _ _ (by omega)]
    omega
  · have hs : spineBound n k es x ≤ 1 ∧
        (wall n k t + wb n k < x → spineBound n k es x = 0) :=
      inner n k es x (4 * (t + 1)) (by omega) hx hhi
    have hd := dump_le n k es hv x t ht.le
    rw [(probes_off n k es hv S (es.getD t (0, 0)) t x hx.ne').2 (Or.inr hx)]
    by_cases hh : x ≤ wall n k t + wb n k
    · rw [holes_outside n k es hv _ _ (Or.inl hh)]
      omega
    · have := holes_le n k es hv x (wall n k t)
      omega

private theorem closing (hv : Valid n k es) (x : ℕ) :
    spineBound n k es x + dump n k es x es.length + count x (plClose n k es) ≤ wb n k := by
  have hb := valid_b n k es hv
  rw [plClose, indexed]
  change spineBound n k es x + dump n k es x es.length +
    (∑ i ∈ range (wr n k), hit x (wK0 n k es + i)) ≤ wb n k
  by_cases h : x < wK0 n k es
  · have ha : plAfter n k es es.length = wK0 n k es := ite_eq_right (lt_irrefl _)
    rw [dump_outside n k es hv _ _ (by omega),
      empty x _ (fun i => wK0 n k es + i) (fun _ _ => by omega), add_zero, add_zero]
    exact common n k es hv x
  · have hd := dump_le n k es hv x es.length le_rfl
    have hc := one x (wr n k) (fun i => wK0 n k es + i) (by intros; omega)
    unfold wK0 at h
    rw [spineBound, ite_eq_left (by omega : wd es * wr n k < x)]
    omega

private theorem all_le (hv : Valid n k es) {S : Finset ℕ}
    (hind : ∀ e ∈ es, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) (x : ℕ) :
    spineBound n k es x + (∑ t ∈ range es.length, localLoad n k es S x t) +
      dump n k es x es.length + count x (plClose n k es) ≤ wb n k := by
  by_cases hz : ∑ t ∈ range es.length, localLoad n k es S x t = 0
  · rw [hz, add_zero]
    exact closing n k es hv x
  obtain ⟨t, ht, hn⟩ := exists_ne_zero_of_sum_ne_zero hz
  have ht' := mem_range.mp ht
  obtain ⟨hl, hu⟩ := local_support n k es hv S x t ht' hn
  have hbefore : x < wK0 n k es := by
    have := Nat.mul_le_mul_right (wr n k) (show 4*(t+1)+1 ≤ wd es by unfold wd; omega)
    rw [Nat.succ_mul] at this
    unfold wall at hu
    unfold wK0; omega
  have hclose : count x (plClose n k es) = 0 := by
    rw [plClose, indexed]
    exact empty x _ (fun i => wK0 n k es + i) (fun _ _ => by omega)
  have ha : plAfter n k es es.length = wK0 n k es := ite_eq_right (lt_irrefl _)
  rw [hclose, dump_outside n k es hv _ _ (by omega), add_zero, add_zero,
    sum_eq_single_of_mem t ht]
  · exact local_le n k es hv hind x t ht'
  · intro i hi hne
    by_contra h
    obtain ⟨hlo, hhi⟩ := local_support n k es hv S x i (mem_range.mp hi) h
    exact hne (pl_wall_disj n k (x := x) (mem_Ico.mpr ⟨hlo.le, hhi⟩) (mem_Ico.mpr ⟨hl.le, hu⟩))

-- Pair the starters of test `t` with gap `t+1`. Adding a fictitious batch of starters at
-- gap zero gives a uniform upper bound, with the closing block at index `es.length`.
private theorem tests_le (S : Finset ℕ) (x : ℕ) :
    count x (plTestsAll n k es S) + count x (plGaps n k es S) ≤
      (∑ t ∈ range es.length, localLoad n k es S x t) + dump n k es x es.length := by
  let base (t : ℕ) := count x (plProbes n k S t (es.getD t (0, 0))) +
    holes n k x (wall n k t)
  let fill (h : ℕ) := ∑ i ∈ range (gapCount n k es h), hit x (plDump n k es h i)
  let extra (h : ℕ) := ∑ i ∈ range (ws n k), hit x (plDump n k es h (gapCount n k es h + i))
  have ha (h : ℕ) : dump n k es x h = fill h + extra h := Finset.sum_range_add _ _ _
  have ht : count x (plTestsAll n k es S) =
      (∑ t ∈ range es.length, base t) + ∑ t ∈ range es.length, extra (t + 1) := by
    rw [plTestsAll, flat, sum_map_zipIdx _ _ (0, 0), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [base, extra, zero_add, plTests]
    rw [append, append, append, indexed, indexed, indexed]
    unfold holes plCross plOrd
    dsimp only
    omega
  have hg : count x (plGaps n k es S) = ∑ h ∈ range (es.length + 1), fill h := by
    rw [plGaps, flat, sum_map_range]
    exact Finset.sum_congr rfl fun i _ => indexed _ _ _
  have hl : (∑ t ∈ range es.length, localLoad n k es S x t) + dump n k es x es.length =
      (∑ t ∈ range es.length, base t) + ∑ t ∈ range (es.length + 1), dump n k es x t := by
    rw [sum_range_succ, ← add_assoc, ← sum_add_distrib]
    rfl
  rw [ht, hg, hl]
  simp only [ha, sum_add_distrib]
  rw [sum_range_succ' extra]
  omega

private theorem countP_eq (x : ℕ) (l : List (Finset ℕ × ℕ)) :
    (l.countP fun q => decide (q.2 = x)) = count x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, ih, count, count, List.map_cons, List.sum_cons, add_comm]
    simp [hit]

end BLoad

open BLoad in
-- `B` load: at most `b` per slot; at a wall `k` late spines, `b - k - 1` fixed probes and at
-- most one endpoint probe, since `S` is independent.
private theorem plan_loadB (hv : Valid n k es) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hk : S.card = k) (hind : ∀ e ∈ es, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) (x : ℕ) :
    (Finset.univ.filter fun j : Fin (rel n k es).length => planB n k es S j = x).card ≤
      wb n k := by
  have he := (pl_length n k es hv S).trans (length_rel n k es).symm
  have h := pl_card_filter (plList n k es S) he (fun q => q.2 = x) (∅, 0)
  unfold planB
  rw [h, countP_eq, plList, BLoad.append, BLoad.append, BLoad.append]
  have hs := spine_le n k es hv hS hk x
  have ht := tests_le n k es S x
  have hu := all_le n k es hv hind x
  omega

private theorem slotPlan_of_independent (hv : Valid n k es) (hI : Independent n k es) :
    SlotPlan (wp n k) (wb n k) (rel n k es) (arcs n k es) (wK n k es) := by
  obtain ⟨S, hS, hk, hind⟩ := hI
  exact ⟨fun j => planA n k es S j, fun j => planB n k es S j, plan_card n k es hv,
    plan_disjoint n k es hv, plan_window n k es hv, plan_prec n k es hv,
    plan_loadA n k es hv hS hk, plan_loadB n k es hv hS hk hind⟩

private theorem feasible_iff_independent (hv : Valid n k es) :
    MultipurposeOpenShopOutTreeReleaseMakespanFeasible (wallShop n k es) ↔ Independent n k es := by
  rw [wallShop, DisjointPools.feasible_iff, sizes, timetable_iff_slotPlan]
  exact ⟨independent_of_slotPlan n k es hv, slotPlan_of_independent n k es hv⟩

end Wall

/-! ### Padding, trivial cases and the builder -/

-- Universal vertices joined to everything make `n - k ≥ max 4 (k + 1)`.
private def padCount (n k : ℕ) : ℕ := max 4 (k + 1) - (n - k)

private def padEdges (n k : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es ++ (List.range (padCount n k)).flatMap fun i => (List.range (n + i)).map fun u => (u, n + i)

private theorem independent_pad {n k : ℕ} {es : List (ℕ × ℕ)} (h2 : 2 ≤ k)
    (_hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    Independent (n + padCount n k) k (padEdges n k es) ↔ Independent n k es := by
  -- A padding vertex is adjacent to every other vertex, and an independent set has two vertices.
  have hpad {u w : ℕ} (huw : u < w) (hw : n ≤ w) (hwc : w < n + padCount n k) :
      (u, w) ∈ padEdges n k es := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨w - n, ?_, List.mem_map.mpr ⟨u, ?_, ?_⟩⟩)
    · rw [List.mem_range]; omega
    · rw [List.mem_range]; omega
    · simp only [Prod.mk.injEq, true_and]; omega
  constructor
  · rintro ⟨S, hS, hk, hfree⟩
    have hsub : S ⊆ Finset.range n := by
      intro w hw
      by_contra hwn
      rw [Finset.mem_range, not_lt] at hwn
      have hwc := Finset.mem_range.mp (hS hw)
      obtain ⟨u, hu, huw⟩ : ∃ u ∈ S, u ≠ w := by
        by_contra hno
        push Not at hno
        have := Finset.card_le_card (fun x hx => Finset.mem_singleton.mpr (hno x hx) :
          S ⊆ {w})
        rw [Finset.card_singleton] at this
        omega
      have huc := Finset.mem_range.mp (hS hu)
      rcases lt_or_gt_of_ne huw with h | h
      · exact hfree (u, w) (hpad h hwn hwc) ⟨hu, hw⟩
      · exact hfree (w, u) (hpad h (by omega) huc) ⟨hw, hu⟩
    exact ⟨S, hsub, hk, fun e he => hfree e (List.mem_append_left _ he)⟩
  · rintro ⟨S, hS, hk, hfree⟩
    refine ⟨S, hS.trans (Finset.range_mono (Nat.le_add_right _ _)), hk,
      fun e he hboth => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hfree e he hboth
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
      obtain ⟨i, -, u, -, rfl⟩ := he
      have := Finset.mem_range.mp (hS hboth.2)
      omega

private theorem valid_pad {n k : ℕ} {es : List (ℕ × ℕ)} (h2 : 2 ≤ k) (hkn : k ≤ n)
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    Wall.Valid (n + padCount n k) k (padEdges n k es) := by
  refine ⟨h2, ?_, fun e he => ?_⟩
  · unfold padCount
    generalize max 4 (k + 1) = M
    omega
  · rcases List.mem_append.mp he with he | he
    · have := hes e he
      omega
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
      obtain ⟨i, hi, u, hu, rfl⟩ := he
      exact ⟨hu, by omega⟩

private def noShop : Shop := (1, [[0]], [0], [], 0)
private def yesShop : Shop := (1, [[0]], [0], [], 1)

private theorem noShop_not :
    ¬ (WellFormed noShop ∧ MultipurposeOpenShopOutTreeReleaseMakespanFeasible noShop) := by
  rintro ⟨-, σ, a, -, -, hK⟩
  let j : Fin 1 := 0
  have h' : σ j j + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ j)
  have h := h'.trans (hK j)
  simp [noShop] at h

private theorem yesShop_ok :
    WellFormed yesShop ∧ MultipurposeOpenShopOutTreeReleaseMakespanFeasible yesShop := by
  have hno (i j : Fin 1) : ¬ Prec ([] : List (ℕ × ℕ)) i j := by simp [Prec]
  have hpw : PrecedenceWellFormed 1 [] := by
    refine ⟨by simp, ?_⟩
    exact { irrefl := fun a h => hno a a h, trans := fun a b _ h _ => (hno a b h).elim }
  refine ⟨⟨⟨by simp [yesShop], by simp [yesShop], by simp [yesShop]⟩, by simp [yesShop],
    by simp [yesShop], hpw, fun _ x _ hx => (hno x _ hx.1).elim⟩, ?_⟩
  have one (a b : Fin 1) : a = b := Subsingleton.elim a b
  refine ⟨fun _ _ => 0, fun _ _ => (0 : Fin 1), ⟨⟨fun i s => ?_, fun i s s' hs => ?_,
    fun i s i' s' hne _ => ?_⟩, fun i k h => (hno i k h).elim⟩, fun j s => ?_, fun j => ?_⟩
  · obtain rfl : s = (0 : Fin 1) := one _ _
    simp [yesShop]
  · exact absurd (one s s') hs
  · exact absurd (Prod.ext (one i i') (one s s')) hne
  · fin_cases j
    simp [releaseDate, yesShop]
  · exact Finset.sup_le fun s _ => le_rfl

private theorem independent_large {n k : ℕ} {es : List (ℕ × ℕ)} (h : n < k) :
    ¬ Independent n k es := by
  rintro ⟨S, hS, hk, -⟩
  have := Finset.card_le_card hS
  simp only [Finset.card_range] at this
  omega

private theorem independent_small {n k : ℕ} {es : List (ℕ × ℕ)} (h : k ≤ 1) (hkn : k ≤ n)
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : Independent n k es := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, rfl, fun e _ hboth => by simp at hboth⟩
  · refine ⟨{0}, Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), rfl,
      fun e he hboth => ?_⟩
    simp only [Finset.mem_singleton] at hboth
    have := (hes e he).1
    omega

/-! #### Polynomial running time of the wall construction -/

namespace Emit

open Wall PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- A bound is available in unary when we can emit the list of indices below it.
private def Unary (f : α → ℕ) := PolyRaw (fun x => List.range (f x))

private theorem Unary.raw {f : α → ℕ} (hf : Unary f) : PolyRaw f :=
  (PolyRaw.comp hf PolyRaw.length).congr fun _ => List.length_range

private theorem Unary.first {f : α → ℕ} (hf : Unary f) :
    Unary (fun p : α × β => f p.1) := PolyRaw.fst.comp hf

private theorem Unary.const (d : ℕ) : Unary (fun _ : α => d) := PolyRaw.const (List.range d)

private theorem Unary.len {l : α → List β} (hl : PolyRaw l) : Unary (fun z => (l z).length) :=
  hl.comp PolyRaw.rangeLength

private theorem Unary.add {f g : α → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun z => f z + g z) :=
  ((PolyRaw.append hf hg).comp PolyRaw.rangeLength).congr fun z => by simp

private theorem Unary.mul {f g : α → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun z => f z * g z) := by
  have hm := PolyRaw.listFlatMap (f := fun z (_ : ℕ) => List.range (g z)) hf (PolyRaw.fst.comp hg)
  refine (hm.comp PolyRaw.rangeLength).congr fun z => ?_
  simp [List.length_flatMap, List.map_const']

private theorem Unary.cut {f g : α → ℕ} (hf : Unary f) (hg : PolyRaw g) :
    Unary (fun z => min (g z) (f z)) :=
  ((PolyRaw.pair hf hg).comp DisjointPools.raw_take).congr fun _ => List.take_range

private theorem Unary.of_le {f g : α → ℕ} (hf : Unary f) (hg : PolyRaw g)
    (hle : ∀ z, g z ≤ f z) : Unary g :=
  PolyRaw.congr (hf.cut hg) fun z => congrArg List.range (min_eq_left (hle z))

private theorem Unary.copies {f : α → ℕ} {g : α → β} (hf : Unary f) (hg : PolyRaw g) :
    PolyRaw (fun z => List.replicate (f z) (g z)) :=
  (PolyRaw.listMap (f := fun z (_ : ℕ) => g z) hf (PolyRaw.fst.comp hg)).congr fun z => by
    simp only [List.map_const', List.length_range]

private theorem raw_if_lt {f g : α → ℕ} {a b : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun z => if f z < g z then a z else b z) :=
  (((hf.pair hg).comp natLt).ite ha hb).congr fun _ => by simp

private theorem raw_pad {n k : α → ℕ} (hn : Unary n) (hk : Unary k) :
    Unary (fun z => padCount (n z) (k z)) := by
  have hm : PolyRaw (fun z => max 4 (k z + 1)) :=
    (raw_if_lt (const 4) (hk.raw.natAdd (const 1)) (hk.raw.natAdd (const 1)) (const 4)).congr
      fun z => by split <;> omega
  exact ((Unary.const 4).add hk).of_le (hm.natSub (hn.raw.natSub hk.raw))
    fun z => by unfold padCount; omega

private theorem raw_padEdges {n k : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : Unary n) (hk : Unary k)
    (he : PolyRaw es) : PolyRaw (fun z => padEdges (n z) (k z) (es z)) := by
  let a (z : α) := padCount (n z) (k z)
  have ha : Unary a := raw_pad hn hk
  have hz : PolyRaw (fun x : α × ℕ => n x.1 + x.2) := (fst.comp hn.raw).natAdd snd
  have hU : Unary (fun x : α × ℕ => min (n x.1 + x.2) (n x.1 + a x.1)) :=
    (hn.add ha).first.cut hz
  have hi := PolyRaw.listMap (f := fun x u => (u, n x.1 + x.2)) hU
    (snd.pair (fst.comp hz))
  refine he.append ?_
  refine (PolyRaw.listFlatMap (f := fun z i =>
    (List.range (min (n z + i) (n z + a z))).map fun u => (u, n z + i)) ha hi).congr
      fun z => List.flatMap_congr ?_
  intro i hi
  rw [min_eq_left (Nat.add_le_add_left (List.mem_range.mp hi).le _)]

variable {n k : α → ℕ} {es : α → List (ℕ × ℕ)}

private theorem raw_b (hn : Unary n) (hk : PolyRaw k) : Unary (fun z => wb (n z) (k z)) :=
  hn.of_le (hn.raw.natSub hk) fun _ => Nat.sub_le _ _

private theorem raw_p (hn : Unary n) (hk : PolyRaw k) : Unary (fun z => wp (n z) (k z)) :=
  (Unary.const 6).mul (raw_b hn hk)

private theorem raw_r (hn : Unary n) (hk : PolyRaw k) : Unary (fun z => wr (n z) (k z)) :=
  (raw_p hn hk).add (Unary.const 1)

private theorem raw_s (hn : Unary n) (hk : PolyRaw k) : PolyRaw (fun z => ws (n z) (k z)) :=
  ((raw_b hn hk).raw.natSub hk).natAdd (const 1)

private theorem raw_d (he : PolyRaw es) : Unary (fun z => wd (es z)) :=
  ((Unary.const 4).mul (Unary.len he)).add (Unary.const 4)

private theorem raw_K0 (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es) :
    Unary (fun z => wK0 (n z) (k z) (es z)) :=
  ((raw_d he).mul (raw_r hn hk)).add (Unary.const 1)

private theorem raw_path {v h : α → ℕ} (he : PolyRaw es) (hv : PolyRaw v) (hh : Unary h) :
    PolyRaw (fun z => (List.range (h z)).map (spine (es z) (v z))) :=
  PolyRaw.listMap (f := fun z => spine (es z) (v z)) hh
    ((fst.comp (hv.natMul (raw_d he).raw)).natAdd snd)

private theorem raw_spines (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es) :
    PolyRaw (fun z => spineJobs (n z) (k z) (es z)) := by
  have hd := raw_d he
  have h : PolyRaw (fun z : (α × ℕ) × ℕ =>
      (z.2 * wr (n z.1.1) (k z.1.1),
        (List.range (min z.2 (wd (es z.1.1)))).map (spine (es z.1.1) z.1.2))) :=
    (snd.natMul (fst.comp (fst.comp (raw_r hn hk).raw))).pair
      (raw_path (fst.comp (fst.comp he)) (fst.comp snd) (hd.first.first.cut snd))
  have hr := PolyRaw.listMap (f := fun (z : α × ℕ) h =>
    (h * wr (n z.1) (k z.1), (List.range (min h (wd (es z.1)))).map (spine (es z.1) z.2)))
      hd.first h
  refine (PolyRaw.listFlatMap (f := fun z v => (List.range (wd (es z))).map fun h =>
    (h * wr (n z) (k z), (List.range (min h (wd (es z)))).map (spine (es z) v))) hn hr).congr
      fun z => List.flatMap_congr fun v _ => List.map_congr_left ?_
  intro i hi
  rw [min_eq_left (List.mem_range.mp hi).le]

private theorem raw_close (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es) :
    PolyRaw (fun z => closeJobs (n z) (k z) (es z)) := by
  exact PolyRaw.listMap (f := fun z c => (wK0 (n z) (k z) (es z), if c < n z then
      (List.range (wd (es z))).map (spine (es z) c) else [])) (raw_r hn hk)
    ((fst.comp (raw_K0 hn hk he).raw).pair (raw_if_lt snd (fst.comp hn.raw)
      (raw_path (fst.comp he) snd (raw_d he).first) nil))

private theorem raw_test {t : α → ℕ} {e : α → ℕ × ℕ} (hn : Unary n) (hk : PolyRaw k)
    (he : PolyRaw es) (ht : Unary t) (hedge : PolyRaw e) :
    PolyRaw (fun z => testJobs (n z) (k z) (es z) (t z) (e z)) := by
  have hb := raw_b hn hk
  have hr := (raw_r hn hk).raw
  have hs := raw_s hn hk
  have hx := (Unary.const 4).mul (ht.add (Unary.const 1))
  have hw : PolyRaw (fun z => wall (n z) (k z) (t z)) := hx.raw.natMul hr
  have hbase : PolyRaw (fun z => testBase (n z) (k z) (es z) (t z)) :=
    (hn.raw.natMul (raw_d he).raw).natAdd (ht.raw.natMul
      (((const 2).natMul hs).natAdd ((const 5).natMul hb.raw)))
  have hanc : Unary (fun z => 4 * (t z + 1) - 1) :=
    hx.of_le (hx.raw.natSub (const 1)) fun _ => Nat.sub_le _ _
  have hf : Unary (fun z => wb (n z) (k z) - k z - 1) :=
    hb.of_le ((hb.raw.natSub hk).natSub (const 1)) fun z => by omega
  have hp : PolyRaw (fun z => probes (n z) (k z) (es z) (t z) (e z)) := by
    have left := (hw.natSub hr).pair (raw_path he (hedge.comp fst) hanc)
    have right := (hw.natSub hr).pair (raw_path he (hedge.comp snd) hanc)
    exact (left.cons right.singleton).append (hf.copies
      (((hw.natSub hr).natAdd (const 1)).pair nil))
  have hstart := hp.listMapIdx (f := fun z q => (wall (n z) (k z) (t z) + 1,
      q.1.2 ++ [testBase (n z) (k z) (es z) (t z) + q.2]))
    ((fst.comp (hw.natAdd (const 1))).pair ((snd_fst.comp snd).append
      ((fst.comp hbase).natAdd snd_snd).singleton))
  have hc := (Unary.const 3).mul hb
  exact ((hp.append hstart).append (((Unary.const 2).mul hb).copies
    ((hw.natSub hc.raw).pair nil))).append (hc.copies (hw.pair nil))

-- Bound the index even on inputs that do not come from the indexed edge list.
private theorem raw_tests (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es) :
    PolyRaw (fun z => (es z).zipIdx.flatMap fun q => testJobs (n z) (k z) (es z) q.2 q.1) := by
  have h := raw_test (e := fun p : α × (ℕ × ℕ) × ℕ => p.2.1) hn.first (fst.comp hk)
    (fst.comp he) ((Unary.len he).first.cut snd_snd) snd_fst
  refine (he.listFlatMapIdx (f := fun z q => testJobs (n z) (k z) (es z)
    (min q.2 (es z).length) q.1) h).congr fun z => List.flatMap_congr ?_
  rintro ⟨e, i⟩ hi
  have hlt := (List.mem_zipIdx hi).2.1
  dsimp only
  rw [min_eq_left (by omega)]

private theorem raw_gap {h : α → ℕ} (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es)
    (hh : PolyRaw h) : PolyRaw (fun z => List.replicate (gapCount (n z) (k z) (es z) (h z))
      (gapStart (n z) (k z) (h z), ([] : List ℕ))) := by
  have hf := (const 4).natMul hh
  have hr := (raw_r hn hk).raw
  have h0 := raw_K0 hn hk he
  have ha : PolyRaw (fun z => gapStart (n z) (k z) (h z)) :=
    (((hh.pair (const 0)).comp natEq).ite (raw_p hn hk).raw
      ((hf.natAdd (const 1)).natMul hr)).congr fun z => by simp [gapStart]
  have hl := he.comp PolyRaw.length
  have hb : PolyRaw (fun z => gapEnd (n z) (k z) (es z) (h z)) :=
    raw_if_lt hh hl ((hf.natAdd (const 4)).natMul hr) h0.raw
  have hc : Unary (fun z => gapCount (n z) (k z) (es z) (h z)) := by
    refine h0.of_le (((hb.natSub ha).natSub ((const 3).natMul hn.raw)).natSub
      (raw_if_lt hh hl ((raw_s hn hk).natAdd (raw_b hn hk).raw) (const 0))) ?_
    intro z
    unfold gapCount
    refine le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) ?_))
    unfold gapEnd
    split
    · unfold wK0 wd
      exact (Nat.mul_le_mul_right _ (by omega : 4 * h z + 4 ≤ 4 * (es z).length + 4)).trans
        (Nat.le_succ _)
    · exact le_rfl
  exact hc.copies (ha.pair nil)

private theorem raw_jobs (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es) :
    PolyRaw (fun z => jobs (n z) (k z) (es z)) := by
  have hgap : PolyRaw (fun z => gapJobs (n z) (k z) (es z)) :=
    PolyRaw.listFlatMap (f := fun z i => List.replicate (gapCount (n z) (k z) (es z) i)
      (gapStart (n z) (k z) i, ([] : List ℕ))) ((Unary.len he).add (Unary.const 1))
      (raw_gap hn.first (fst.comp hk) (fst.comp he) snd)
  exact (((raw_spines hn hk he).append (raw_tests hn hk he)).append hgap).append
    (raw_close hn hk he)

-- Read each ancestor list together with its job index.
private theorem raw_arcs (hn : Unary n) (hk : PolyRaw k) (he : PolyRaw es) :
    PolyRaw (fun z => arcs (n z) (k z) (es z)) := by
  have hj := raw_jobs hn hk he
  refine (hj.listFlatMapIdx (f := fun _ q => q.1.2.map fun i => (i, q.2))
    (PolyRaw.listMap (f := fun p i => (i, p.2.2)) (snd_fst.comp snd)
      (snd.pair (fst.comp snd_snd)))).congr fun z => ?_
  let l := jobs (n z) (k z) (es z)
  unfold arcs
  rw [List.range_eq_range', ← List.zipIdx_map_snd 0 l, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨a,i⟩ hi
  obtain ⟨_, h, ha⟩ := List.mem_zipIdx hi
  simp only [Nat.zero_add, Nat.sub_zero] at h ha
  change a.2.map (fun j => (j, i)) = (l.getD i (0, [])).2.map (fun j => (j, i))
  rw [List.getD_eq_getElem l _ h, ha]

-- On arbitrary inputs the two binary fields need not be bounded by the graph string.
private def order (z : Input) := min z.2.1 z.1.length
private def target (z : Input) := min z.2.2.2.1 z.1.length

private theorem raw_wall : PolyRaw (fun z : Input =>
    wallShop (order z + padCount (order z) (target z)) (target z)
      (padEdges (order z) (target z) z.2.2.1)) := by
  have hL : Unary (fun z : Input => z.1.length) := Unary.len fst
  have hn : Unary order := hL.cut snd_fst
  have hk : Unary target := hL.cut (snd_snd.comp snd_fst)
  have hp := hn.add (raw_pad hn hk)
  have he := raw_padEdges hn hk (snd_snd.comp fst)
  have hj := raw_jobs hp hk.raw he
  have hr := raw_r hp hk.raw
  have hK := ((raw_K0 hp hk.raw he).add hr).raw
  have hm := ((raw_p hp hk.raw).copies (const 1)).append (raw_b hp hk.raw).raw.singleton
  refine DisjointPools.raw_shop hm (hj.listMap (f := fun _ => Prod.fst) snd_fst)
    (raw_arcs hp hk.raw he) hK (14 * Polynomial.X + 28) ?_
  intro z
  have hL' : z.1.length ≤ (bitEncode z).length := by
    have h := length_le_encode_list z.1
    rw [encode_prod z, List.length_append, length_delimit]
    omega
  simp only [sizes, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    order, target, wp, wb, padCount]
  omega

end Emit

private def build (z : Input) : Shop :=
  if Emit.order z < Emit.target z then noShop else if Emit.target z ≤ 1 then yesShop else
    Wall.wallShop (Emit.order z + padCount (Emit.order z) (Emit.target z)) (Emit.target z)
      (padEdges (Emit.order z) (Emit.target z) z.2.2.1)

private theorem build_polyRaw : PolyRaw build := by
  have hL : Emit.Unary (fun z : Input => z.1.length) := Emit.Unary.len PolyRaw.fst
  have hn : Emit.Unary Emit.order := hL.cut PolyRaw.snd_fst
  have hk : Emit.Unary Emit.target := hL.cut (PolyRaw.snd_snd.comp PolyRaw.snd_fst)
  exact (Emit.raw_if_lt hn.raw hk.raw (PolyRaw.const noShop)
    (Emit.raw_if_lt hk.raw (PolyRaw.const 2) (PolyRaw.const yesShop) Emit.raw_wall)).congr
    fun z => by simp only [build, Nat.lt_succ_iff]

private theorem build_graph (k n : ℕ) (bits : List Bool) :
    build (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2) =
      if n < k then noShop else if k ≤ 1 then yesShop else
        Wall.wallShop (n + padCount n k) k (padEdges n k (edgesOfBits n bits)) := by
  have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
  have hk : k ≤ (encodeKG k n bits).length := by simp [encodeKG]
  simp only [build, Emit.order, Emit.target, min_eq_left hn, min_eq_left hk]

private theorem construction : Construction := by
  refine ⟨build, build_polyRaw, fun k n bits _ => ?_⟩
  have hes : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun e he => edge_increasing he
  rw [build_graph]
  by_cases hnk : n < k
  · rw [ite_eq_left hnk]
    exact ⟨fun h => (noShop_not h).elim, fun h => (independent_large hnk h).elim⟩
  · rw [ite_eq_right hnk]
    by_cases hk : k ≤ 1
    · rw [ite_eq_left hk]
      exact ⟨fun _ => independent_small hk (not_lt.mp hnk) hes, fun _ => yesShop_ok⟩
    · have hv := valid_pad (by omega) (not_lt.mp hnk) hes
      rw [ite_eq_right hk, and_iff_right (Wall.wellFormed_wallShop _ _ _ hv),
        Wall.feasible_iff_independent _ _ _ hv, independent_pad (by omega) hes]

open FrameLoop (polyIte polyIsEmpty polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private theorem reduceIndependent (hc : Construction) :
    Cslib.Complexity.PolyManyOneRed indSetDec multipurposeOpenShopOutTreeReleaseMakespanDec := by
  obtain ⟨build, ⟨F, hF, hFe⟩, hcorrect⟩ := hc
  let g (x : List Bool) := if (cliqueToDensest x).isEmpty then [] else
    F (delimit (bitEncode x) ++ cliqueToDensest x)
  refine ⟨g, polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    ((polyPack polyEncode isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  have hbad : multipurposeOpenShopOutTreeReleaseMakespanDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    simp only [g, cliqueToDensest, hx, List.isEmpty_nil, ↓reduceIte, hbad]
    exact kgDec_of_decodeKG_eq_none hx
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hne : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [List.isEmpty_iff_length_eq_zero, PolyRaw.encode_prod, List.length_append,
          length_delimit] at h
        omega
      have hg : g (encodeKG k n bits) =
          bitEncode (build (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2)) := by
        simp only [g, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, hne,
          Bool.false_eq_true]
        exact hFe (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2)
      rw [hg]
      simp only [multipurposeOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode,
        decide_eq_true_eq]
      rw [hcorrect k n bits hb, and_iff_right hb, independent_iff hb]
    · simp [hb, g, cliqueToDensest, hbad]

/-- **SAT reduces to `OMPM|outtree; r_i; p_ij = 1|C_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification (with the special case `O|p_ij=1;outtree;r_i|C_max`); Brucker (2007), Chapter 10
(model). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopOutTreeReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopOutTreeReleaseMakespanDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_cliqueDec
    (Cslib.Complexity.PolyManyOneRed.trans cliqueDec_polyManyOneRed_indSetDec
      (reduceIndependent construction))

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan
