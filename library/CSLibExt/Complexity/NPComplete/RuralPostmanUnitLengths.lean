/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RuralPostmanUnitLengthsDefs
import CSLibExt.Complexity.NPComplete.RuralPostmanMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# RURAL POSTMAN with unit lengths is NP-complete

The decision problem uses closed walks, counting repeated traversals. Malformed instances
and undecodable bitstrings are rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostmanUnitLengths

open RuralPostman (RuralPostmanInstance RuralPostmanFeasible Graph edgeLength)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
  hamiltonianPathUndirectedDec)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

open FrameLoop Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

/-! ### Restricting the general problem to unit lengths -/

private def unitTest (_ b : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame b)) = 1)

private def units (x : List Bool) : Bool := allF unitTest [] (firstFrame (afterFrame x))

private theorem units_iff {x : List Bool} {i : RuralPostmanInstance} (hx : bitDecode x = some i) :
    units x = true ↔ ∀ e ∈ i.2.1, e.2.2 = 1 := by
  have hE := (decode_pair_fields (decode_pair_fields hx).2).1
  rw [units, allF_decode (Q := fun e => decide (e.2.2 = 1)) hE, List.all_eq_true]
  · simp
  · intro b e he
    have hb := (decode_pair_fields (decode_pair_fields he).2).2
    unfold unitTest
    rw [Option.some.inj hb]

private theorem membership : ruralPostmanUnitLengthsDec ∈ NP := by
  have hp : IsPolyTime fun s => unitTest (firstFrame s) (afterFrame s) := by
    have h := polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
      (polyConst (bitEncode (1 : ℕ)))
    exact h
  have hu : IsPolyTime units := polyAllF hp (polyConst []) (polyAfterFrame.comp polyFirstFrame)
  refine mem_NP_of_polyManyOneRed RuralPostman.ruralPostman_mem_NP
    ⟨_, polyIte hu polyId (polyConst []), fun x => ?_⟩
  have hno : RuralPostman.ruralPostmanDec [] = false := rfl
  cases hx : bitDecode (α := RuralPostmanInstance) x with
  | none =>
    have h : RuralPostman.ruralPostmanDec x = false := by simp [RuralPostman.ruralPostmanDec, hx]
    split <;> simp [ruralPostmanUnitLengthsDec, hx, h, hno]
  | some i =>
    rw [ruralPostmanUnitLengthsDec, hx, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    split_ifs with h
    · simp only [RuralPostman.ruralPostmanDec, hx, decide_eq_true_eq]
      exact ⟨fun ⟨hw, hf⟩ => ⟨hw.1, hf⟩, fun ⟨hw, hf⟩ => ⟨⟨hw, (units_iff hx).mp h⟩, hf⟩⟩
    · rw [hno]
      exact ⟨fun hw => (h ((units_iff hx).mpr hw.1.2)).elim, by simp⟩

/-! ### Splitting the vertices of the cone over an undirected graph -/

private abbrev Pair := ℕ × ℕ
private abbrev Input := HamiltonianPathUndirectedInstance

private def forward (g : Input) : List Pair :=
  ((List.range g.1).map fun i => (0, i + 1)) ++ g.2.map fun e => (e.1 + 1, e.2 + 1)

private def arcs (g : Input) : List Pair :=
  ((List.range (g.1 + 1)).map fun i => (i, i)) ++ (forward g ++ (forward g).map Prod.swap)

private def link (e : Pair) : Pair := (2 * e.1 + 1, 2 * e.2)

private def target (g : Input) : RuralPostmanInstance :=
  (2 * (g.1 + 1), (arcs g).map fun e => ((link e).1, (link e).2, 1),
    (List.range (g.1 + 1)).map fun i => link (i, i), 2 * (g.1 + 1))

private theorem endpoints (g : Input) :
    ((target g).2.1.map fun e => (e.1, e.2.1)) = (arcs g).map link := by
  simp [target, Function.comp_def]

private theorem diag_mem (g : Input) {i : ℕ} (hi : i < g.1 + 1) : (i, i) ∈ arcs g :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

private theorem wf_arcs (g : Input) : WellFormed (target g) ↔
    (arcs g).Nodup ∧ ∀ e ∈ arcs g, e.1 < g.1 + 1 ∧ e.2 < g.1 + 1 := by
  unfold WellFormed RuralPostman.WellFormed
  rw [endpoints]
  constructor
  · rintro ⟨⟨⟨hd, hb⟩, -⟩, -⟩
    refine ⟨List.Nodup.of_map link hd, fun e he => ?_⟩
    have h := hb ((link e).1, (link e).2, 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp only [target, link] at h
    omega
  · rintro ⟨hd, hb⟩
    refine ⟨⟨⟨hd.map ?_, ?_⟩, ?_, by simp [target]⟩, ?_⟩
    · rintro ⟨u, v⟩ ⟨w, z⟩ h
      simp only [link, Prod.mk.injEq] at h ⊢
      omega
    · intro e he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      have := hb a ha
      simp only [target, link, List.mem_map, Prod.mk.injEq]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro ⟨b, _, h, _⟩
      omega
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact .inl (List.mem_map.mpr ⟨_, diag_mem g (List.mem_range.mp hi), rfl⟩)
    · intro e he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      rfl

private theorem forward_mem {g : Input} {e : Pair} (he : e ∈ g.2) :
    (e.1 + 1, e.2 + 1) ∈ forward g := List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)

private theorem forward_spec {g : Input} (hw : HamiltonianPathUndirected.WellFormed g)
    {e : Pair} (he : e ∈ forward g) : e.1 < g.1 + 1 ∧ e.2 < g.1 + 1 ∧ e.1 ≠ e.2 ∧
      e.swap ∉ forward g := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp [forward, List.mem_range.mp hi]
  · obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, hr⟩ := hw.2.2 _ huv
    simp only at hu hv hne hr
    simp [forward, hu, hv, hne, hr]

private theorem target_wf {g : Input} (hn : 0 < g.1) :
    WellFormed (target g) ↔ HamiltonianPathUndirected.WellFormed g := by
  rw [wf_arcs]
  constructor
  · rintro ⟨hd, hb⟩
    have hd' := List.nodup_append.mp (List.nodup_append.mp hd).2.1
    refine ⟨hn, List.Nodup.of_map _ (List.nodup_append.mp hd'.1).2.1, ?_⟩
    rintro ⟨u, v⟩ he
    have hm := forward_mem he
    have h := hb _ (List.mem_append_right _ (List.mem_append_left _ hm))
    have hr : (v, u) ∉ g.2 := fun hrev =>
      hd'.2.2 _ hm _ (List.mem_map.mpr ⟨_, forward_mem hrev, rfl⟩) rfl
    refine ⟨Nat.lt_of_succ_lt_succ h.1, Nat.lt_of_succ_lt_succ h.2, ?_, hr⟩
    change u ≠ v
    rintro rfl
    exact hr he
  · intro hw
    have hf : (forward g).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_range.map ?_, hw.2.1.map ?_, ?_⟩
      · intro a b; simp
      · rintro ⟨u, v⟩ ⟨w, z⟩; simp
      · intro a ha b hb
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
        simp
    constructor
    · refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).1),
        List.nodup_append.mpr ⟨hf, hf.map Prod.swap_injective, ?_⟩, ?_⟩
      · rintro a ha b hb rfl
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
        exact (forward_spec hw he).2.2.2 ha
      · rintro a ha b hb rfl
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        rcases List.mem_append.mp hb with h | h
        · exact (forward_spec hw h).2.2.1 rfl
        · obtain ⟨⟨u, v⟩, h, heq⟩ := List.mem_map.mp h
          exact (forward_spec hw h).2.2.1 ((Prod.mk.inj heq).2.trans (Prod.mk.inj heq).1.symm)
    · intro e he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact ⟨List.mem_range.mp hi, List.mem_range.mp hi⟩
      rcases List.mem_append.mp h with h | h
      · exact ⟨(forward_spec hw h).1, (forward_spec hw h).2.1⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        exact ⟨(forward_spec hw ha).2.1, (forward_spec hw ha).1⟩

open SimpleGraph.Walk

private def near (es : List Pair) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

private theorem path_iff_perm {g : Input} : HamiltonianPathUndirectedFeasible g ↔
    ∃ p : List ℕ, (List.range g.1).Perm p ∧ p.IsChain (near g.2) := by
  constructor
  · rintro ⟨p, _, hl, hm, ha⟩
    refine ⟨p.map Fin.val, ?_, ?_⟩
    · apply List.Subperm.perm_of_length_le _ (by simp [hl])
      apply List.nodup_range.subperm
      exact fun i hi => List.mem_map.mpr ⟨⟨i, List.mem_range.mp hi⟩, hm _, rfl⟩
    · rw [List.isChain_map, List.isChain_iff_getElem]
      exact fun i hi => ((SimpleGraph.fromRel_adj _ _ _).mp (ha i hi)).2
  · rintro ⟨p, hp, ha⟩
    have hb : ∀ i ∈ p, i < g.1 := fun i hi => List.mem_range.mp (hp.mem_iff.mpr hi)
    let q := p.pmap (fun i hi => (⟨i, hi⟩ : Fin g.1)) hb
    have hq : q.map Fin.val = p := by
      unfold q
      rw [List.map_pmap]
      exact (List.pmap_eq_map (f := id) hb).trans (List.map_id _)
    rw [← hq] at hp ha
    have hd := List.Nodup.of_map _ (hp.nodup List.nodup_range)
    refine ⟨q, hd, by simpa using hp.length_eq.symm, ?_, ?_⟩
    · intro i
      obtain ⟨j, hj, h⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_range.mpr i.isLt))
      exact Fin.ext h ▸ hj
    · rw [List.isChain_map, List.isChain_iff_getElem] at ha
      intro j hj
      exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun he => (Nat.ne_of_lt (Nat.lt_succ_self j)) (hd.getElem_inj_iff.mp he), ha j hj⟩

private theorem cost_eq {i : RuralPostmanInstance} (hw : WellFormed i) {u v : Fin i.1}
    (w : (Graph i).Walk u v) : (w.edges.map (edgeLength i)).sum = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    obtain ⟨e, he, _, hl⟩ := RuralPostman.listed h
    simp [hl, hw.2 e he, ih, Nat.add_comm]

private def enter (g : Input) (i : ℕ) (hi : i ≤ g.1) : Fin (target g).1 :=
  ⟨2 * i, by simp only [target]; omega⟩

private def leave (g : Input) (i : ℕ) (hi : i ≤ g.1) : Fin (target g).1 :=
  ⟨2 * i + 1, by simp only [target]; omega⟩

private theorem connect {g : Input} {i j : ℕ} {hi : i ≤ g.1} {hj : j ≤ g.1}
    (h : (i, j) ∈ arcs g) : (Graph (target g)).Adj (leave g i hi) (enter g j hj) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl ?_⟩
  · simp only [leave, enter, ne_eq, Fin.mk.injEq]; omega
  · rw [endpoints]
    exact List.mem_map.mpr ⟨(i, j), h, rfl⟩

private def mark (i : ℕ) : Sym2 ℕ := s(2 * i + 1, 2 * i)

private theorem lift_chain {g : Input} (l : List ℕ) (i : ℕ) (hi : i ≤ g.1)
    (hb : ∀ j ∈ l, j ≤ g.1) (ha : (i :: (l ++ [0])).IsChain (fun u v => (u, v) ∈ arcs g)) :
    ∃ w : (Graph (target g)).Walk (enter g i hi) (enter g 0 (Nat.zero_le _)),
      w.length = 2 * (l.length + 1) ∧
        ∀ j ∈ i :: l, mark j ∈ w.edges.map (Sym2.map Fin.val) := by
  induction l generalizing i with
  | nil =>
    have h := connect (hi := hi) (hj := Nat.zero_le _) ha.rel
    refine ⟨.cons (connect (diag_mem g (Nat.lt_succ_of_le hi))).symm (.cons h .nil), rfl, ?_⟩
    intro j hj
    obtain rfl : j = i := by simpa using hj
    exact List.mem_cons.mpr (.inl (Sym2.eq_swap))
  | cons j l ih =>
    have hj := hb j (by simp)
    obtain ⟨w, hw, hm⟩ := ih j hj (fun _ h => hb _ (List.mem_cons_of_mem _ h)) ha.of_cons
    refine ⟨.cons (connect (diag_mem g (Nat.lt_succ_of_le hi))).symm
      (.cons (connect (hi := hi) ha.rel) w), ?_, ?_⟩
    · simp only [length_cons, hw, List.length_cons]; omega
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact List.mem_cons.mpr (.inl Sym2.eq_swap)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hm k hk))

private theorem arc_of_forward {g : Input} {u v : ℕ} (h : near (forward g) u v) :
    (u, v) ∈ arcs g := by
  apply List.mem_append_right
  exact List.mem_append.mpr (h.imp_right fun h => List.mem_map.mpr ⟨(v, u), h, rfl⟩)

private theorem expand {g : Input} (hw : HamiltonianPathUndirected.WellFormed g)
    (hp : HamiltonianPathUndirectedFeasible g) : RuralPostmanFeasible (target g) := by
  obtain ⟨p, perm, ha⟩ := path_iff_perm.mp hp
  have hl : p.length = g.1 := by simpa using perm.length_eq.symm
  have hm (i) (hi : i < g.1) : i ∈ p := perm.mem_iff.mp (List.mem_range.mpr hi)
  let q := p.map Nat.succ
  have hb (j) (hj : j ∈ q) : j ≤ g.1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mp (perm.mem_iff.mpr hi)
  have spoke (j) (hj : j ∈ q) : (0, j) ∈ forward g := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, perm.mem_iff.mpr hi, rfl⟩)
  have hq : q.IsChain (fun u v => (u, v) ∈ arcs g) := by
    rw [show q = p.map Nat.succ from rfl, List.isChain_map]
    exact ha.imp fun _ _ h => arc_of_forward (h.imp forward_mem forward_mem)
  have hc : (0 :: (q ++ [0])).IsChain (fun u v => (u, v) ∈ arcs g) := by
    rw [← List.cons_append, List.isChain_append]
    refine ⟨?_, .singleton _, ?_⟩
    · cases he : q with
      | nil => exact .singleton _
      | cons a l =>
        rw [he] at hq
        exact .cons_cons (arc_of_forward (.inl (spoke a (by simp [he])))) hq
    · intro a ha b hb
      obtain rfl : b = 0 := by simpa using hb.symm
      have hm : a ∈ 0 :: q := List.mem_of_getLast? ha
      rcases List.mem_cons.mp hm with rfl | h
      · exact diag_mem g (Nat.succ_pos _)
      · exact arc_of_forward (.inr (spoke _ h))
  obtain ⟨w, hlen, hcov⟩ := lift_chain q 0 (Nat.zero_le _) hb hc
  refine ⟨_, w, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    apply hcov i
    cases i with
    | zero => simp
    | succ i =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i, hm i (Nat.lt_of_succ_lt_succ (List.mem_range.mp hi)), rfl⟩)
  · rw [cost_eq ((target_wf hw.1).mpr hw), hlen]
    simp [q, hl, target]

/-! ### Recovering a path by contracting the required edges -/

private theorem projected_step {g : Input} {u v : Fin (target g).1}
    (h : (Graph (target g)).Adj u v) (hne : u.val / 2 ≠ v.val / 2) :
    near (forward g) (u.val / 2) (v.val / 2) := by
  have ha := ((SimpleGraph.fromRel_adj _ _ _).mp h).2
  rw [endpoints] at ha
  have aux {x y : ℕ} (h : (x, y) ∈ (arcs g).map link) (hd : x / 2 ≠ y / 2) :
      near (forward g) (x / 2) (y / 2) := by
    obtain ⟨⟨i, j⟩, hij, heq⟩ := List.mem_map.mp h
    simp only [link, Prod.mk.injEq] at heq
    rw [show x / 2 = i by omega, show y / 2 = j by omega]
    rcases List.mem_append.mp hij with hf | hf
    · obtain ⟨k, _, hk⟩ := List.mem_map.mp hf
      simp only [Prod.mk.injEq] at hk
      omega
    rcases List.mem_append.mp hf with hm | hm
    · exact .inl hm
    · obtain ⟨⟨a, b⟩, hab, h'⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact .inr hab
  exact ha.elim (fun h => aux h hne) (fun h => (aux h hne.symm).symm)

-- Keep the labels of the contracted steps, with multiplicity, to account for the budget.
private theorem compress {g : Input} {u v : Fin (target g).1} (w : (Graph (target g)).Walk u v) :
    ∃ p d : List ℕ, (u.val / 2 :: p).getLast? = some (v.val / 2) ∧
      (u.val / 2 :: p).IsChain (near (forward g)) ∧ p.length + d.length = w.length ∧
      ∀ i, mark i ∈ w.edges.map (Sym2.map Fin.val) → i ∈ d ∧ i ∈ u.val / 2 :: p := by
  induction w with
  | nil => exact ⟨[], [], rfl, .singleton _, rfl, by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨p, d, hl, ha, he, hm⟩ := ih
    have hs (i) (hi : mark i = (Sym2.map Fin.val) s(a, b)) :
        i = a.val / 2 ∧ i = b.val / 2 := by
      change s(2 * i + 1, 2 * i) = s(a.val, b.val) at hi
      rw [Sym2.eq_iff] at hi
      omega
    by_cases hab : a.val / 2 = b.val / 2
    · refine ⟨p, a.val / 2 :: d, hab.symm ▸ hl, hab.symm ▸ ha, ?_, ?_⟩
      · simp only [length_cons, List.length_cons]; omega
      · intro i hi
        rw [edges_cons, List.map_cons, List.mem_cons] at hi
        rcases hi with h' | h'
        · exact ⟨List.mem_cons.mpr (.inl (hs _ h').1), List.mem_cons.mpr (.inl (hs _ h').1)⟩
        · rw [hab]
          exact ⟨List.mem_cons_of_mem _ (hm _ h').1, (hm _ h').2⟩
    · refine ⟨b.val / 2 :: p, d, hl, .cons_cons (projected_step h hab) ha, ?_, ?_⟩
      · simp only [length_cons, List.length_cons]; omega
      · intro i hi
        rw [edges_cons, List.map_cons, List.mem_cons] at hi
        rcases hi with h' | h'
        · exact (hab ((hs _ h').1.symm.trans (hs _ h').2)).elim
        · exact ⟨(hm _ h').1, List.mem_cons_of_mem _ (hm _ h').2⟩

private theorem remove_hub {g : Input} (hw : HamiltonianPathUndirected.WellFormed g)
    {p : List ℕ} (hl : (0 :: p).getLast? = some 0) (ha : (0 :: p).IsChain (near (forward g)))
    (hb : p.length ≤ g.1 + 1) (hm : ∀ i < g.1 + 1, i ∈ 0 :: p) :
    HamiltonianPathUndirectedFeasible g := by
  have hp : p.getLast? = some 0 := by
    cases p with
    | nil => simpa using hm 1 (Nat.succ_lt_succ hw.1)
    | cons => exact hl
  have perm := ((List.nodup_range (n := g.1 + 1)).subperm (l₂ := p) (by
    intro i hi
    rcases List.mem_cons.mp (hm i (List.mem_range.mp hi)) with rfl | h
    · exact List.mem_of_getLast? hp
    · exact h)).perm_of_length_le (by simpa using hb)
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hp
  rw [List.range_succ_eq_map] at perm
  have hperm := (perm.trans (List.perm_append_singleton 0 q)).cons_inv
  have hn (i) (hi : i ∈ q) : i ≠ 0 := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hi)
    exact Nat.succ_ne_zero _
  refine path_iff_perm.mpr ⟨q.map Nat.pred, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using hperm.map Nat.pred
  · have hq := (List.isChain_append.mp ha.of_cons).1
    have step {x y : ℕ} (hx : x ∈ q) (h : (x, y) ∈ forward g) : (x.pred, y.pred) ∈ g.2 := by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, _, he⟩ := List.mem_map.mp h
        exact (hn _ hx (Prod.mk.inj he).1.symm).elim
      · obtain ⟨⟨i, j⟩, hij, he⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hij
    rw [List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    have h := List.isChain_iff_getElem.mp hq i hi
    exact h.imp (step (List.getElem_mem _)) (step (List.getElem_mem _))

private theorem contract {g : Input} (hw : HamiltonianPathUndirected.WellFormed g)
    (hc : RuralPostmanFeasible (target g)) : HamiltonianPathUndirectedFeasible g := by
  obtain ⟨v, w, hm, hb⟩ := hc
  rw [cost_eq ((target_wf hw.1).mpr hw)] at hb
  have hits (i) (hi : i < g.1 + 1) : mark i ∈ w.edges.map (Sym2.map Fin.val) :=
    hm (link (i, i)) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  let z := enter g 0 (Nat.zero_le _)
  have hz : z ∈ w.support := by
    obtain ⟨⟨a, b⟩, he, ha⟩ := List.mem_map.mp (hits 0 (Nat.succ_pos _))
    refine mem_support_iff_exists_mem_edges.mpr (.inr ⟨_, he, ?_⟩)
    change s(a.val, b.val) = s(1, 0) at ha
    rw [Sym2.mem_iff]
    rcases Sym2.eq_iff.mp ha with h | h
    · exact .inr (Fin.ext h.2.symm)
    · exact .inl (Fin.ext h.1.symm)
  obtain ⟨p, d, hl, ha, he, hd⟩ := compress (w.rotate z hz)
  simp only [show z.val / 2 = 0 by simp [z, enter]] at hl ha hd
  have hcov (i) (hi : i < g.1 + 1) : i ∈ d ∧ i ∈ 0 :: p :=
    hd i (((w.rotate_edges z hz).perm.map (Sym2.map Fin.val)).mem_iff.mpr (hits i hi))
  have hdlen := ((List.nodup_range (n := g.1 + 1)).subperm (l₂ := d)
    (fun i h => (hcov i (List.mem_range.mp h)).1)).length_le
  rw [List.length_range] at hdlen
  rw [length_rotate] at he
  change w.length ≤ 2 * (g.1 + 1) at hb
  exact remove_hub hw hl ha (by omega) (fun i hi => (hcov i hi).2)

/-! ### Polynomial time on the binary encoding -/

-- All vertices after the first are endpoints of listed edges. This bounds the ranges we
-- enumerate even though the vertex count itself is in binary.
private theorem count_bound {g : Input} (hp : HamiltonianPathUndirectedFeasible g) :
    g.1 ≤ 2 * g.2.length + 1 := by
  obtain ⟨p, perm, ha⟩ := path_iff_perm.mp hp
  have hd := perm.nodup List.nodup_range
  have hl : p.length = g.1 := by simpa using perm.length_eq.symm
  let ends := g.2.map Prod.fst ++ g.2.map Prod.snd
  have sub (a : ℕ) (l : List ℕ) (h : (a :: l).IsChain (near g.2)) : l ⊆ ends := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      apply List.cons_subset.mpr
      refine ⟨?_, ih b h.of_cons⟩
      rcases h.rel with he | he
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), he, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨(b, a), he, rfl⟩)
  cases p with
  | nil => simp at hl; omega
  | cons a l =>
    have hb := ((List.nodup_cons.mp hd).2.subperm (sub a l ha)).length_le
    simp only [ends, List.length_append, List.length_map, List.length_cons] at hb hl
    omega

private def count (g : Input) : ℕ := if 2 * g.2.length + 1 < g.1 then 0 else g.1

private def bad : RuralPostmanInstance := (0, [], [], 0)

private def output (g : Input) : RuralPostmanInstance :=
  if count g = 0 then bad else target (count g, g.2)

private theorem polyDouble : PolyRaw (fun n : ℕ => 2 * n) :=
  (PolyRaw.pair (PolyRaw.const 2) PolyRaw.id).comp BinaryNatArith.natMul_raw

private theorem polyCount : PolyRaw count := by
  have hb : PolyRaw (fun g : Input => 2 * g.2.length + 1) :=
    ((PolyRaw.snd.comp PolyRaw.length).comp polyDouble).comp PolyRaw.succ
  exact (PolyRaw.ite ((hb.pair PolyRaw.fst).comp PolyRaw.natLt)
    (PolyRaw.const 0) PolyRaw.fst).congr fun g => by simp [count]

private theorem polyOutput : PolyRaw output := by
  have hsize (g : Input) : count g ≤ 2 * (bitEncode g).length + 1 := by
    have h := PolyRaw.length_le_encode_list g.2
    rw [PolyRaw.encode_prod, List.length_append]
    unfold count
    split <;> omega
  have hn := polyCount.comp PolyRaw.succ
  have hr := polyCount.range (2 * Polynomial.X + 1) (fun g => by simpa using hsize g)
  have hr' := hn.range (2 * Polynomial.X + 1 + 1) (fun g => by
    simpa using Nat.succ_le_succ (hsize g))
  have hf : PolyRaw (fun g : Input => forward (count g, g.2)) :=
    PolyRaw.append (PolyRaw.listMap (f := fun _ i => (0, i + 1)) hr
      ((PolyRaw.const 0).pair (PolyRaw.snd.comp PolyRaw.succ)))
      (PolyRaw.listMap (h := fun g : Input => g.2) (f := fun _ e => (e.1 + 1, e.2 + 1))
        PolyRaw.snd (((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.succ).pair
          ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.succ)))
  have ha : PolyRaw (fun g : Input => arcs (count g, g.2)) :=
    PolyRaw.append (PolyRaw.listMap (f := fun _ i => (i, i)) hr' (PolyRaw.snd.pair PolyRaw.snd))
      (hf.append (PolyRaw.listMap (f := fun _ e => e.swap) hf
        ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.fst))))
  have hw : PolyRaw (fun e : Pair => ((link e).1, (link e).2, 1)) :=
    ((PolyRaw.fst.comp polyDouble).comp PolyRaw.succ).pair
      ((PolyRaw.snd.comp polyDouble).pair (PolyRaw.const 1))
  have hl : PolyRaw (fun i => link (i, i)) := (polyDouble.comp PolyRaw.succ).pair polyDouble
  have ht : PolyRaw (fun g : Input => target (count g, g.2)) :=
    (hn.comp polyDouble).pair ((PolyRaw.listMap
      (f := fun _ e => ((link e).1, (link e).2, 1)) ha (PolyRaw.snd.comp hw)).pair
        ((PolyRaw.listMap (f := fun _ i => link (i, i)) hr' (PolyRaw.snd.comp hl)).pair
          (hn.comp polyDouble)))
  exact (PolyRaw.ite ((polyCount.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.const bad) ht).congr fun g => by simp [output]

private theorem bad_rejected : ruralPostmanUnitLengthsDec (bitEncode bad) = false := by
  simp [ruralPostmanUnitLengthsDec, WellFormed, RuralPostman.WellFormed, bad]

private theorem reduction : PolyManyOneRed hamiltonianPathUndirectedDec
    ruralPostmanUnitLengthsDec := by
  have hc : PolyCanonical Input := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine ⟨_, (PolyRaw.decodeElim hc hd polyOutput bad).comp polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, hamiltonianPathUndirectedDec]
  cases hx : bitDecode (α := Input) x with
  | none => exact bad_rejected.symm
  | some g =>
    classical
    change decide _ = ruralPostmanUnitLengthsDec (bitEncode (output g))
    by_cases hn : count g = 0
    · rw [output, ite_eq_left hn, bad_rejected, decide_eq_false_iff_not]
      rintro ⟨hw, hp⟩
      rw [count, ite_eq_right (not_lt.mpr (count_bound hp))] at hn
      exact hw.1.ne' hn
    have he : count g = g.1 := by
      unfold count at hn ⊢
      split <;> simp_all
    have hg : 0 < g.1 := Nat.pos_of_ne_zero (he ▸ hn)
    rw [output, ite_eq_right hn, he, ruralPostmanUnitLengthsDec, bitDecode_bitEncode,
      Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, target_wf hg]
    exact ⟨fun ⟨hw, hp⟩ => ⟨hw, expand hw hp⟩, fun ⟨hw, hc⟩ => ⟨hw, contract hw hc⟩⟩

/-- **RURAL POSTMAN is NP-complete with unit lengths.** Source: Garey and Johnson (1979),
[ND27], comment; Lenstra and Rinnooy Kan (1976). -/
public theorem ruralPostmanUnitLengths_npComplete :
    ruralPostmanUnitLengthsDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L ruralPostmanUnitLengthsDec := by
  exact ⟨membership, NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    (HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans reduction)⟩

end MetaMathlibExt.Complexity.NPComplete.RuralPostmanUnitLengths
