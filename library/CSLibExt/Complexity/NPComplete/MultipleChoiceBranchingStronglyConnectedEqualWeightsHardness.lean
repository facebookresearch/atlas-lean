/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# 3SAT reduces to strongly connected multiple choice branching with equal weights
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open MultipleChoiceBranching (MultipleChoiceBranchingInstance MultipleChoiceBranchingFeasible)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
  hamiltonianPathUndirectedDec satDec_polyManyOneRed_hamiltonianPathUndirected)
open Cslib.Complexity Cslib.Complexity.Karp Relation
open BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ
private abbrev Arc := ℕ × ℕ × ℕ × ℕ
private abbrev GraphInput := HamiltonianPathUndirectedInstance

-- As in the unrestricted branching reduction, each tail is a class. Here each undirected
-- edge contributes both orientations, so a spanning path also gives strong connectivity.
private def arcOf (e : Edge) : Arc := (e.1, e.2, 1, e.1)

private def both (es : List Edge) := es ++ es.map Prod.swap

private def branching (g : GraphInput) : MultipleChoiceBranchingInstance :=
  (g.1, (both g.2).map arcOf, g.1 - 1)

private def step (as : List Arc) (x y : ℕ) : Prop := ∃ a ∈ as, a.1 = x ∧ a.2.1 = y

private theorem mem_both {es : List Edge} {u v : ℕ} :
    (u, v) ∈ both es ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [both]

private theorem base_iff (g : GraphInput) :
    MultipleChoiceBranching.WellFormed (branching g) ↔
      1 < g.1 ∧ HamiltonianPathUndirected.WellFormed g := by
  have proj : ((branching g).2.1.map fun a => (a.1, a.2.1)) = both g.2 := by
    simp [branching, arcOf, List.map_map, Function.comp_def]
  unfold MultipleChoiceBranching.WellFormed
  rw [proj]
  change (both g.2).Nodup ∧ (∀ a ∈ (both g.2).map arcOf,
    a.1 < g.1 ∧ a.2.1 < g.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2.1) ∧ 0 < g.1 - 1 ↔ _
  rw [both, List.nodup_append]
  constructor
  · rintro ⟨⟨hd, _, hdis⟩, hb, hn⟩
    refine ⟨by omega, by omega, hd, fun e he => ?_⟩
    have b := hb _ (List.mem_map_of_mem (f := arcOf) (List.mem_append_left _ he))
    exact ⟨b.1, b.2.1, b.2.2.1, fun h => hdis _ he _ (List.mem_map_of_mem h) rfl⟩
  · rintro ⟨hn, _, hd, hb⟩
    refine ⟨⟨hd, hd.map Prod.swap_injective, ?_⟩, ?_, by omega⟩
    · rintro a ha b hb' rfl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb'
      exact (hb e he).2.2.2 ha
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp he with h | h
      · exact ⟨(hb e h).1, (hb e h).2.1, (hb e h).2.2.1, Nat.zero_lt_one⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        exact ⟨(hb f hf).2.1, (hb f hf).1, (hb f hf).2.2.1.symm, Nat.zero_lt_one⟩

private theorem arc_mem {g : GraphInput} {u v : Fin g.1}
    (h : (HamiltonianPathUndirected.Graph g).Adj u v) :
    arcOf (u.val, v.val) ∈ (branching g).2.1 :=
  List.mem_map_of_mem (mem_both.mpr ((SimpleGraph.fromRel_adj _ _ _).mp h).2)

private theorem connected {g : GraphInput} (hf : HamiltonianPathUndirectedFeasible g) :
    StronglyConnected (branching g) := by
  obtain ⟨p, _, _, hall, hadj⟩ := hf
  have chain : p.IsChain (HamiltonianPathUndirected.Graph g).Adj :=
    List.isChain_iff_getElem.mpr hadj
  let R := step (branching g).2.1
  have edge {u v : Fin g.1} (h : (HamiltonianPathUndirected.Graph g).Adj u v) :
      R u.val v.val := ⟨_, arc_mem h, rfl, rfl⟩
  intro u hu v hv
  have ne : p ≠ [] := List.ne_nil_of_mem (hall ⟨u, hu⟩)
  let r := (p.head ne).val
  have reach : ∀ w ∈ p, ReflTransGen R r w.val ∧ ReflTransGen R w.val r := by
    refine chain.induction (fun w => ReflTransGen R r w.val ∧ ReflTransGen R w.val r) _ ?_
      (fun _ => ⟨.refl, .refl⟩)
    exact fun _ _ h h' => ⟨h'.1.tail (edge h), h'.2.head (edge h.symm)⟩
  exact (reach _ (hall ⟨u, hu⟩)).2.trans (reach _ (hall ⟨v, hv⟩)).1

private theorem forward {g : GraphInput} (hf : HamiltonianPathUndirectedFeasible g) :
    MultipleChoiceBranchingFeasible (branching g) := by
  classical
  obtain ⟨p, hd, hl, _, hadj⟩ := hf
  let q := p.map Fin.val
  have hq : q.Nodup := hd.map Fin.val_injective
  have len : q.length = p.length := List.length_map _
  let edge (j : Fin (p.length - 1)) := arcOf (q[j.val]'(by omega), q[j.val + 1]'(by omega))
  have rank (j : Fin (p.length - 1)) : q.idxOf (edge j).1 = j.val ∧
      q.idxOf (edge j).2.1 = j.val + 1 :=
    ⟨hq.idxOf_getElem _ _, hq.idxOf_getElem _ _⟩
  have inj : Function.Injective edge := by
    intro i j h
    apply Fin.ext
    rw [← (rank i).1, ← (rank j).1, h]
  let chosen := (branching g).2.1.filter (· ∈ List.ofFn edge)
  have mem (a : Arc) : a ∈ chosen ↔ ∃ j, edge j = a := by
    simp only [chosen, List.mem_filter, decide_eq_true_eq, List.mem_ofFn]
    refine and_iff_right_of_imp ?_
    rintro ⟨j, rfl⟩
    simpa only [edge, q, List.getElem_map] using arc_mem (hadj j.val (by omega))
  refine ⟨chosen, List.filter_sublist, ?_, ?_, ?_, ?_⟩
  · have size := (List.nodup_ofFn.mpr inj).length_le_of_subset (l₂ := chosen)
      (fun a ha => (mem a).mpr (List.mem_ofFn.mp ha))
    have weight : chosen.map (fun a => a.2.2.1) = List.replicate chosen.length 1 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map _, fun w hw => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      obtain ⟨j, rfl⟩ := (mem a).mp ha
      rfl
    rw [weight]
    simpa [branching, hl] using size
  · intro a ha b hb h
    obtain ⟨i, rfl⟩ := (mem a).mp ha
    obtain ⟨j, rfl⟩ := (mem b).mp hb
    have eq := congrArg q.idxOf h
    rw [(rank i).2, (rank j).2] at eq
    exact congrArg edge (Fin.ext (Nat.succ.inj eq))
  · have inc {u v} (h : step chosen u v) : q.idxOf u < q.idxOf v := by
      obtain ⟨a, ha, rfl, rfl⟩ := h
      obtain ⟨i, rfl⟩ := (mem a).mp ha
      rw [(rank i).1, (rank i).2]
      exact Nat.lt_succ_self _
    have path {u v} (h : TransGen (step chosen) u v) : q.idxOf u < q.idxOf v := by
      induction h with
      | single h => exact inc h
      | tail _ h ih => exact ih.trans (inc h)
    exact fun v h => (Nat.lt_irrefl _) (path h)
  · intro a ha b hb h
    obtain ⟨i, rfl⟩ := (mem a).mp ha
    obtain ⟨j, rfl⟩ := (mem b).mp hb
    have eq : (edge i).1 = (edge j).1 := h
    exact congrArg edge (Fin.ext (by rw [← (rank i).1, ← (rank j).1, eq]))

-- In a finite acyclic relation with at most one successor, following successors lists
-- every vertex reachable from the starting point.
private theorem chain_of_reach {n : ℕ} {R : Fin n → Fin n → Prop}
    (hac : ∀ v, ¬ TransGen R v v) (hout : ∀ {a b c}, R a b → R a c → b = c) (s : Fin n) :
    ∃ p : List (Fin n), p.IsChain R ∧ p.Nodup ∧ ∀ v, ReflTransGen R s v → v ∈ p := by
  let T := Function.swap (TransGen R)
  let : IsTrans (Fin n) T := ⟨fun _ _ _ h k => k.trans h⟩
  let : Std.Irrefl T := ⟨hac⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl T
  have go (u : Fin n) : ∃ l, (u :: l).IsChain R ∧ ∀ v, ReflTransGen R u v → v ∈ u :: l := by
    induction u using wf.induction with
    | h u ih =>
      by_cases h : ∃ v, R u v
      · obtain ⟨v, huv⟩ := h
        obtain ⟨l, hl, hmem⟩ := ih v (TransGen.single huv)
        refine ⟨v :: l, .cons_cons huv hl, fun w hw => ?_⟩
        rcases hw.cases_head with rfl | ⟨b, e, hb⟩
        · exact List.mem_cons_self
        · exact .tail _ (hmem _ (hout e huv ▸ hb))
      · refine ⟨[], .singleton _, fun w hw => ?_⟩
        rcases hw.cases_head with rfl | ⟨b, e, _⟩
        · exact List.mem_cons_self
        · exact (h ⟨b, e⟩).elim
  obtain ⟨l, hl, hm⟩ := go s
  have ht : (s :: l).IsChain (TransGen R) := hl.imp fun _ _ h => .single h
  refine ⟨_, hl, ?_, hm⟩
  apply ht.pairwise.imp
  intro a b h he
  subst b
  exact hac a h

private theorem backward {g : GraphInput} (hw : MultipleChoiceBranching.WellFormed (branching g))
    (hf : MultipleChoiceBranchingFeasible (branching g)) : HamiltonianPathUndirectedFeasible g := by
  obtain ⟨arcs, ha, hwt, hhead, hacyc, hclass⟩ := hf
  have hpos := ((base_iff g).mp hw).2.1
  have bounds (a : Arc) (h : a ∈ arcs) := hw.2.1 a (ha.subset h)
  have form (a : Arc) (h : a ∈ arcs) : a.2.2.1 = 1 ∧ a.2.2.2 = a.1 ∧
      (a.1, a.2.1) ∈ both g.2 := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (ha.subset h)
    exact ⟨rfl, rfl, he⟩
  let R (u v : Fin g.1) := step arcs u.val v.val
  have ac (v : Fin g.1) (h : TransGen R v v) : False :=
    hacyc v.val (TransGen.lift Fin.val (fun _ _ h => h) v v h)
  let : IsTrans (Fin g.1) (TransGen R) := ⟨fun _ _ _ => TransGen.trans⟩
  let : Std.Irrefl (TransGen R) := ⟨ac⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (TransGen R)
  obtain ⟨s, _, hs⟩ := wf.has_min Set.univ ⟨⟨0, hpos⟩, Set.mem_univ _⟩
  have hroot : s.val ∉ arcs.map (fun a => a.2.1) := by
    intro h
    obtain ⟨a, hm, he⟩ := List.mem_map.mp h
    exact hs ⟨a.1, (bounds a hm).1⟩ (Set.mem_univ _) (.single ⟨a, hm, rfl, he⟩)
  have hd := List.Nodup.of_map _ (hw.1.sublist (ha.map _))
  have heads := List.nodup_cons.mpr ⟨hroot, (List.nodup_map_iff_inj_on hd).mpr hhead⟩
  have cover := heads.subperm (l₂ := List.range g.1) (by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hx with rfl | h
    · exact s.isLt
    · obtain ⟨a, hm, rfl⟩ := List.mem_map.mp h
      exact (bounds _ hm).2.1)
  have count : g.1 - 1 ≤ arcs.length := by
    have h : arcs.map (fun a => a.2.2.1) = List.replicate arcs.length 1 := by
      refine List.eq_replicate_iff.mpr ⟨List.length_map _, fun w hw => ?_⟩
      obtain ⟨a, hm, rfl⟩ := List.mem_map.mp hw
      exact (form _ hm).1
    rw [h] at hwt
    simpa [branching] using hwt
  have perm := cover.perm_of_length_le (by simp; omega)
  have reach (v : Fin g.1) : ReflTransGen R s v := by
    induction v using wf.induction with
    | h v ih =>
      have hm := perm.mem_iff.mpr (List.mem_range.mpr v.isLt)
      rcases List.mem_cons.mp hm with he | h
      · rw [Fin.ext he]
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
        have e : R ⟨a.1, (bounds a ha).1⟩ v := ⟨a, ha, rfl, he⟩
        exact (ih _ (.single e)).tail e
  have out {u v w} (e : R u v) (f : R u w) : v = w := by
    obtain ⟨a, ha, hu, hv⟩ := e
    obtain ⟨b, hb, hu', hw'⟩ := f
    have eq := hclass _ ha _ hb (by rw [(form _ ha).2.1, (form _ hb).2.1, hu, hu'])
    exact Fin.ext (by rw [← hv, ← hw', eq])
  obtain ⟨p, hp, hn, hm⟩ := chain_of_reach ac out s
  have hall (v) := hm v (reach v)
  have card : p.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v =>
    List.mem_toFinset.mpr (hall v))
  refine ⟨p, hn, by simpa [List.toFinset_card_of_nodup hn] using congrArg Finset.card card,
    hall, List.isChain_iff_getElem.mp (hp.imp ?_)⟩
  intro u v huv
  obtain ⟨a, h, h₁, h₂⟩ := huv
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨fun he => (bounds _ h).2.2.1 (by rw [h₁, h₂, he]), ?_⟩
  rw [← h₁, ← h₂]
  exact mem_both.mp (form _ h).2.2

private theorem branching_iff (g : GraphInput) (hn : 1 < g.1) :
    WellFormed (branching g) ∧ MultipleChoiceBranchingFeasible (branching g) ↔
      HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g := by
  constructor
  · rintro ⟨⟨hw, _⟩, hf⟩
    exact ⟨((base_iff g).mp hw).2, backward hw hf⟩
  · rintro ⟨hw, hf⟩
    refine ⟨⟨(base_iff g).mpr ⟨hn, hw⟩, connected hf, ?_⟩, forward hf⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    rfl

-- A singleton has a Hamiltonian path but its threshold would be zero.
private def instanceOf (g : GraphInput) :=
  if decide (g.1 = 1) && decide (g.2.length = 0) then branching (2, [(0, 1)]) else branching g

private theorem instanceOf_iff (g : GraphInput) :
    WellFormed (instanceOf g) ∧ MultipleChoiceBranchingFeasible (instanceOf g) ↔
      HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g := by
  unfold instanceOf
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff] at h
    obtain rfl : g = (1, []) := Prod.ext h.1 h.2
    rw [branching_iff _ (by decide)]
    have yes : HamiltonianPathUndirected.WellFormed (2, [(0, 1)]) ∧
        HamiltonianPathUndirectedFeasible (2, [(0, 1)]) := by
      refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, [0, 1], by decide, rfl,
        by decide, ?_⟩
      rw [← List.isChain_iff_getElem, List.isChain_pair]
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl List.mem_cons_self⟩
    exact iff_of_true yes ⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
      [0], by decide, rfl, by decide, by simp⟩
  · rename_i h
    by_cases hn : 1 < g.1
    · exact branching_iff g hn
    · refine iff_of_false (fun hf => hn ((base_iff g).mp hf.1.1).1) ?_
      rintro ⟨⟨hp, _, hb⟩, _⟩
      have hempty : g.2 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨hu, hv, hne, _⟩ := hb e he
        omega
      exact h (by simp [hempty, show g.1 = 1 by omega])

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem polyInstance : PolyRaw instanceOf := by
  have hn : PolyRaw (fun g : GraphInput => g.1) := PolyRaw.fst
  have he : PolyRaw (fun g : GraphInput => g.2) := PolyRaw.snd
  have hs : PolyRaw (fun g : GraphInput => both g.2) :=
    he.append (he.listMap (f := fun _ e => e.swap)
      ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.fst)))
  have ha : PolyRaw (fun g : GraphInput => (both g.2).map arcOf) := by
    apply hs.listMap (f := fun _ e => arcOf e)
    have hu : PolyRaw (fun p : GraphInput × Edge => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
    exact hu.pair ((PolyRaw.snd.comp PolyRaw.snd).pair ((PolyRaw.const 1).pair hu))
  have sub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := BinaryNatArith.natSub_raw
  have hg : PolyRaw branching := hn.pair (ha.pair ((hn.pair (PolyRaw.const 1)).comp sub))
  exact (PolyRaw.boolOp Bool.and ((hn.pair (PolyRaw.const 1)).comp PolyRaw.natEq)
    (((he.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq)).ite
      (PolyRaw.const _) hg

private theorem reduction : PolyManyOneRed hamiltonianPathUndirectedDec
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec := by
  classical
  let bad : MultipleChoiceBranchingInstance := (0, [], 0)
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine ⟨_, (polyInstance.decodeElim hc hd bad).comp polyEncode, fun x => ?_⟩
  rw [Function.comp_apply, hamiltonianPathUndirectedDec,
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec, bitDecode_bitEncode]
  cases bitDecode (α := GraphInput) x with
  | none => simp [bad, WellFormed, MultipleChoiceBranching.WellFormed]
  | some g =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (instanceOf_iff g).symm

/-- **3SAT reduces to MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal
weights.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND11], comment. -/
public theorem sat3Dec_polyManyOneRed_multipleChoiceBranchingStronglyConnectedEqualWeights :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec multipleChoiceBranchingStronglyConnectedEqualWeightsDec :=
  (Cslib.Complexity.CookLevin.Hardness.satDec_npHard _ sat3Dec_npComplete.1).trans
    (satDec_polyManyOneRed_hamiltonianPathUndirected.trans reduction)

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
