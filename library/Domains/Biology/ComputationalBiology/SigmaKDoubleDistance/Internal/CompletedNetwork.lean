/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Network
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.PolygonSystem
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completing the network to a port permutation

For polygons of `N ≥ 4` switches, one copy of the network of a cubic graph has as many free
out-slots as free in-slots. Two copies are completed to a port permutation: the free slots are
paired in list order, and each pair is joined, in both copies at once, by a path of filler switches.
Both out-slots of a filler switch lead to the next one, except at the last one, whose two out-slots
lead back into the two copies. The first and the last adjacency of such a path have `k ≥ 2`, so the
potential stays consistent and no new adjacency has `k = 1`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget

/-- The nodes of one copy of the network, listed. -/
def Cubic.nodes1 (G : Cubic) (N : ℕ) : List Node :=
  (List.range G.nv).flatMap (fun v => (List.range N).map (Node.J v)) ++
  (List.range G.nv).flatMap (fun v => (List.range 3).flatMap fun s =>
    (List.range (last N s - 3)).map fun t => Node.C v s (t + 2)) ++
  (List.range G.ne).flatMap (fun e => [Node.M e 0, Node.M e 1])

/-- The slots of one copy: each node with slot `0` and with slot `1`. -/
def Cubic.slots1 (G : Cubic) (N : ℕ) : List (Node × ℕ) :=
  (G.nodes1 N).flatMap fun u => [(u, 0), (u, 1)]

/-- The free out-slots of one copy, listed. -/
def Cubic.freeOut (G : Cubic) (N : ℕ) : List (Node × ℕ) :=
  (G.slots1 N).filter fun x => G.rOut N x.1 x.2 = none

/-- The free in-slots of one copy, listed. -/
def Cubic.freeIn (G : Cubic) (N : ℕ) : List (Node × ℕ) :=
  (G.slots1 N).filter fun x => G.rIn N x.1 x.2 = none

/-- The `p`-th free out-slot of one copy. -/
def Cubic.px (G : Cubic) (N p : ℕ) : Node × ℕ := (G.freeOut N).getD p (.J 0 0, 0)

/-- The `p`-th free in-slot of one copy. -/
def Cubic.py (G : Cubic) (N p : ℕ) : Node × ℕ := (G.freeIn N).getD p (.J 0 0, 0)

/-- The number `k` of the last adjacencies of the `p`-th filler path. -/
def Cubic.pK (G : Cubic) (N p : ℕ) : ℕ := 2 + (phi N (G.px N p).1 - phi N (G.py N p).1).toNat + 2

/-- The number of steps of the `p`-th filler path. -/
def Cubic.pF (G : Cubic) (N p : ℕ) : ℕ :=
  (phi N (G.py N p).1 - phi N (G.px N p).1 + N * (2 + G.pK N p)).toNat

/-- The switches of the completed network. -/
inductive CNode
  /-- The node `u` of copy `e` of the network. -/
  | real (e : ℕ) (u : Node)
  /-- Switch `j` of the `p`-th filler path. -/
  | fill (p j : ℕ)
  deriving DecidableEq

/-- The nodes of the completed network, listed: two copies of the network and the filler paths. -/
def Cubic.cnodes (G : Cubic) (N : ℕ) : List CNode :=
  (G.nodes1 N).map (CNode.real 0) ++ (G.nodes1 N).map (CNode.real 1) ++
  (List.range (G.freeOut N).length).flatMap fun p =>
    (List.range (G.pF N p - 1)).map (CNode.fill p)

/-- The map of the completed network from out-slots to in-slots. For `N ≥ 4` and consistent tables
it is a port permutation. -/
def Cubic.cnx (G : Cubic) (N : ℕ) : CNode → ℕ → CNode × ℕ
  | .real e u, c => match G.rOut N u c with
    | some (w, d, _) => (.real e w, d)
    | none => (.fill ((G.freeOut N).idxOf (u, c)) 0, e)
  | .fill p j, c => if j + 2 < G.pF N p then (.fill p (j + 1), c)
    else (.real c (G.py N p).1, (G.py N p).2)

/-- The map of the completed network from in-slots to out-slots. For `N ≥ 4` and consistent tables
it is the inverse of `cnx`. -/
def Cubic.cpv (G : Cubic) (N : ℕ) : CNode → ℕ → CNode × ℕ
  | .real e u, d => match G.rIn N u d with
    | some (u', c) => (.real e u', c)
    | none => (.fill ((G.freeIn N).idxOf (u, d)) (G.pF N ((G.freeIn N).idxOf (u, d)) - 2), e)
  | .fill p j, c => if j = 0 then (.real c (G.px N p).1, (G.px N p).2) else (.fill p (j - 1), c)

/-- The potential of a node of the completed network. -/
def Cubic.cphi (G : Cubic) (N : ℕ) : CNode → ℤ
  | .real _ u => phi N u
  | .fill p j => phi N (G.px N p).1 + 1 - 2 * N + j

/-- The number `k` of the adjacency at an out-slot of the completed network. -/
def Cubic.ck (G : Cubic) (N : ℕ) : CNode → ℕ → ℕ
  | .real _ u, c => match G.rOut N u c with
    | some (_, _, k) => k
    | none => 2
  | .fill p j, _ => if j + 2 < G.pF N p then 0 else G.pK N p

section Lists

variable {G : Cubic} {N : ℕ}

private theorem mem_nodes1 {u : Node} : u ∈ G.nodes1 N ↔ G.Valid N u := by
  cases u with
  | J v j =>
    simp only [Cubic.nodes1, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, Cubic.Valid]
    constructor
    · rintro ((⟨a, ha, b, hb, h⟩ | ⟨a, -, b, -, c, -, h⟩) | ⟨a, -, h | h⟩)
      · simp only [Node.J.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ha, hb⟩
      all_goals exact Node.noConfusion h
    · rintro ⟨hv, hj⟩; exact .inl (.inl ⟨v, hv, j, hj, rfl⟩)
  | C v s t =>
    simp only [Cubic.nodes1, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, Cubic.Valid]
    constructor
    · rintro ((⟨a, -, b, -, h⟩ | ⟨a, ha, b, hb, c, hc, h⟩) | ⟨a, -, h | h⟩)
      · exact Node.noConfusion h
      · simp only [Node.C.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨ha, hb, by omega, by omega⟩
      all_goals exact Node.noConfusion h
    · rintro ⟨hv, hs, ht, ht'⟩
      exact .inl (.inr ⟨v, hv, s, hs, t - 2, by omega, by congr 1; omega⟩)
  | M e t =>
    simp only [Cubic.nodes1, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, Cubic.Valid]
    constructor
    · rintro ((⟨a, -, b, -, h⟩ | ⟨a, -, b, -, c, -, h⟩) | ⟨a, ha, h | h⟩)
      · exact Node.noConfusion h
      · exact Node.noConfusion h
      · simp only [Node.M.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ha, by omega⟩
      · simp only [Node.M.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ha, by omega⟩
    · rintro ⟨he, ht⟩
      refine .inr ⟨e, he, ?_⟩
      interval_cases t
      · exact .inl rfl
      · exact .inr rfl

private theorem nodes1_nodup : (G.nodes1 N).Nodup := by
  unfold Cubic.nodes1
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · refine List.nodup_flatMap.mpr ⟨fun v _ => (List.nodup_range).map (fun a b h => by
      simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    simp only [Node.J.injEq] at h; exact hab h.1.symm
  · refine List.nodup_flatMap.mpr ⟨fun v _ => List.nodup_flatMap.mpr ⟨fun s _ =>
      (List.nodup_range).map (fun a b h => by simp only [Node.C.injEq] at h; omega), ?_⟩, ?_⟩
    · refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
      intro a b _ _ hab
      simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
      simp only [Node.C.injEq] at h; exact hab h.2.1.symm
    · refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
      intro a b _ _ hab
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map,
        List.mem_range]
      rintro _ ⟨s, -, x, -, rfl⟩ ⟨s', -, y, -, h⟩
      simp only [Node.C.injEq] at h; exact hab h.1.symm
  · simp only [List.disjoint_left, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ ⟨v, -, j, -, rfl⟩ ⟨v', -, s, -, t, -, h⟩
    exact Node.noConfusion h
  · refine List.nodup_flatMap.mpr ⟨fun e _ => by simp, ?_⟩
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) (h | h) <;> simp only [Node.M.injEq] at h <;> exact hab h.1
  · simp only [List.disjoint_left, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (⟨v, -, j, -, rfl⟩ | ⟨v, -, s, -, t, -, rfl⟩) ⟨e, -, h | h⟩ <;>
      exact Node.noConfusion h

private theorem mem_slots1 {u : Node} {c : ℕ} : (u, c) ∈ G.slots1 N ↔ G.Valid N u ∧ c < 2 := by
  simp only [Cubic.slots1, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, mem_nodes1]
  constructor
  · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨ha, by omega⟩
  · rintro ⟨hu, hc⟩
    refine ⟨u, hu, ?_⟩
    interval_cases c <;> simp

private theorem slots1_nodup : (G.slots1 N).Nodup := by
  unfold Cubic.slots1
  refine List.nodup_flatMap.mpr ⟨fun u _ => by simp, ?_⟩
  refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ nodes1_nodup
  intro a b _ _ hab
  simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) (h | h) <;> simp only [Prod.mk.injEq] at h <;> exact hab h.1

/-- The listed free out-slots are the slots `0` and `1` of nodes of the network at which the
out-table is `none`. -/
theorem mem_freeOut {x : Node × ℕ} :
    x ∈ G.freeOut N ↔ G.Valid N x.1 ∧ x.2 < 2 ∧ G.rOut N x.1 x.2 = none := by
  obtain ⟨u, c⟩ := x
  simp only [Cubic.freeOut, List.mem_filter, mem_slots1, decide_eq_true_eq, and_assoc]

/-- The listed free in-slots are the slots `0` and `1` of nodes of the network at which the in-table
is `none`. -/
theorem mem_freeIn {x : Node × ℕ} :
    x ∈ G.freeIn N ↔ G.Valid N x.1 ∧ x.2 < 2 ∧ G.rIn N x.1 x.2 = none := by
  obtain ⟨u, c⟩ := x
  simp only [Cubic.freeIn, List.mem_filter, mem_slots1, decide_eq_true_eq, and_assoc]

end Lists

section Count

variable {G : Cubic} {N : ℕ}

/-- The in-slot reached from an out-slot that is not free. -/
private def Cubic.fwdSlot (G : Cubic) (N : ℕ) (x : Node × ℕ) : Node × ℕ :=
  match G.rOut N x.1 x.2 with
  | some (w, d, _) => (w, d)
  | none => x

/-- The out-slot that leads to an in-slot that is not free. -/
private def Cubic.bwdSlot (G : Cubic) (N : ℕ) (x : Node × ℕ) : Node × ℕ :=
  match G.rIn N x.1 x.2 with
  | some (u, c) => (u, c)
  | none => x

/-- **One copy has as many free out-slots as free in-slots**, for `N ≥ 4` and consistent tables. -/
theorem length_freeOut (hN : 4 ≤ N) (hG : G.Ok) :
    (G.freeOut N).length = (G.freeIn N).length := by
  classical
  have h1 := List.length_eq_length_filter_add (l := G.slots1 N) (fun x => G.rOut N x.1 x.2 = none)
  have h2 := List.length_eq_length_filter_add (l := G.slots1 N) (fun x => G.rIn N x.1 x.2 = none)
  have hu : ((G.slots1 N).filter fun x => !decide (G.rOut N x.1 x.2 = none)).length =
      ((G.slots1 N).filter fun x => !decide (G.rIn N x.1 x.2 = none)).length := by
    rw [← List.toFinset_card_of_nodup (slots1_nodup.filter _),
      ← List.toFinset_card_of_nodup (slots1_nodup.filter _)]
    apply Finset.card_bij' (fun x _ => G.fwdSlot N x) (fun x _ => G.bwdSlot N x)
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        at hx ⊢
      obtain ⟨u, c⟩ := x
      rw [mem_slots1] at hx
      obtain ⟨⟨hv, hc⟩, hne⟩ := hx
      obtain ⟨⟨w, d, k⟩, hw⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨hw', hd, hin⟩ := rOut_rIn hN hG hv hc hw
      simp only [Cubic.fwdSlot, hw]
      exact ⟨mem_slots1.mpr ⟨hw', hd⟩, by rw [hin]; simp⟩
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        at hx ⊢
      obtain ⟨w, d⟩ := x
      rw [mem_slots1] at hx
      obtain ⟨⟨hw, hd⟩, hne⟩ := hx
      obtain ⟨⟨u, c⟩, hu⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨hu', hc, k, hout⟩ := rIn_rOut hN hG hw hd hu
      simp only [Cubic.bwdSlot, hu]
      exact ⟨mem_slots1.mpr ⟨hu', hc⟩, by rw [hout]; simp⟩
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        at hx
      obtain ⟨u, c⟩ := x
      rw [mem_slots1] at hx
      obtain ⟨⟨hv, hc⟩, hne⟩ := hx
      obtain ⟨⟨w, d, k⟩, hw⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨-, -, hin⟩ := rOut_rIn hN hG hv hc hw
      simp only [Cubic.fwdSlot, hw, Cubic.bwdSlot, hin]
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        at hx
      obtain ⟨w, d⟩ := x
      rw [mem_slots1] at hx
      obtain ⟨⟨hw, hd⟩, hne⟩ := hx
      obtain ⟨⟨u, c⟩, hu⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨-, -, k, hout⟩ := rIn_rOut hN hG hw hd hu
      simp only [Cubic.bwdSlot, hu, Cubic.fwdSlot, hout]
  unfold Cubic.freeOut Cubic.freeIn
  omega

end Count

section Pairs

variable {G : Cubic} {N : ℕ}

private theorem freeOut_nodup : (G.freeOut N).Nodup := slots1_nodup.filter _

private theorem freeIn_nodup : (G.freeIn N).Nodup := slots1_nodup.filter _

/-- The `p`-th free out-slot is a free out-slot, when there are more than `p` of them. -/
theorem px_mem {p : ℕ} (hp : p < (G.freeOut N).length) : G.px N p ∈ G.freeOut N := by
  unfold Cubic.px; rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp

/-- The `p`-th free in-slot is a free in-slot, when there are more than `p` of them. -/
theorem py_mem {p : ℕ} (hp : p < (G.freeIn N).length) : G.py N p ∈ G.freeIn N := by
  unfold Cubic.py; rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp

private theorem idxOf_px {p : ℕ} (hp : p < (G.freeOut N).length) :
    (G.freeOut N).idxOf (G.px N p) = p := idxOf_getD freeOut_nodup hp

private theorem idxOf_py {p : ℕ} (hp : p < (G.freeIn N).length) :
    (G.freeIn N).idxOf (G.py N p) = p := idxOf_getD freeIn_nodup hp

private theorem px_idxOf {x : Node × ℕ} (hx : x ∈ G.freeOut N) :
    G.px N ((G.freeOut N).idxOf x) = x := getD_idxOf hx

private theorem py_idxOf {x : Node × ℕ} (hx : x ∈ G.freeIn N) :
    G.py N ((G.freeIn N).idxOf x) = x := getD_idxOf hx

private theorem pF_spec (hN : 4 ≤ N) (p : ℕ) : ((G.pF N p : ℕ) : ℤ) =
    phi N (G.py N p).1 - phi N (G.px N p).1 + N * (2 + G.pK N p) ∧ 4 * N ≤ G.pF N p := by
  unfold Cubic.pF Cubic.pK
  set a := phi N (G.px N p).1
  set b := phi N (G.py N p).1
  have h0 : (0 : ℤ) ≤ (a - b).toNat := by positivity
  have h1 : a - b ≤ ((a - b).toNat : ℤ) := Int.self_le_toNat (a - b)
  have hN' : (4 : ℤ) ≤ N := by exact_mod_cast hN
  have hpos : (4 * N : ℤ) ≤ b - a + N * (2 + (2 + ((a - b).toNat : ℤ) + 2)) := by
    nlinarith
  push_cast
  refine ⟨Int.toNat_of_nonneg (by linarith), ?_⟩
  have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ b - a + N * (2 + (2 + ((a - b).toNat : ℤ) + 2)) by
    linarith)
  omega

end Pairs

section CNodes

variable {G : Cubic} {N : ℕ}

private theorem mem_cnodes_real {e : ℕ} {u : Node} :
    CNode.real e u ∈ G.cnodes N ↔ e < 2 ∧ G.Valid N u := by
  simp only [Cubic.cnodes, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    CNode.real.injEq, mem_nodes1, reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) <;> exact ⟨by omega, ha⟩
  · rintro ⟨he, hu⟩
    interval_cases e
    · exact .inl ⟨u, hu, rfl, rfl⟩
    · exact .inr ⟨u, hu, rfl, rfl⟩

private theorem mem_cnodes_fill {p j : ℕ} :
    CNode.fill p j ∈ G.cnodes N ↔ p < (G.freeOut N).length ∧ j + 1 < G.pF N p := by
  simp only [Cubic.cnodes, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    reduceCtorEq, and_false, exists_false, false_or, CNode.fill.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, by omega⟩
  · rintro ⟨hp, hj⟩; exact ⟨p, hp, j, by omega, rfl, rfl⟩

private theorem cnodes_nodup : (G.cnodes N).Nodup := by
  unfold Cubic.cnodes
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · exact nodes1_nodup.map (fun a b h => by simpa using h)
  · exact nodes1_nodup.map (fun a b h => by simpa using h)
  · simp only [List.disjoint_left, List.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    simp at h
  · refine List.nodup_flatMap.mpr ⟨fun p _ => List.nodup_range.map (fun a b h => by
      simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    simp only [CNode.fill.injEq] at h
    exact hab h.1.symm
  · simp only [List.disjoint_left, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range]
    rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) ⟨p, -, j, -, h⟩ <;> simp at h

end CNodes

section Perm

variable {G : Cubic} {N : ℕ}

private theorem cnx_mem (hN : 4 ≤ N) (hG : G.Ok) {x : CNode} (hx : x ∈ G.cnodes N) {c : ℕ}
    (hc : c < 2) :
    (G.cnx N x c).1 ∈ G.cnodes N ∧ (G.cnx N x c).2 < 2 := by
  cases x with
  | real e u =>
    obtain ⟨he, hu⟩ := mem_cnodes_real.mp hx
    simp only [Cubic.cnx]
    cases h : G.rOut N u c with
    | some r =>
      obtain ⟨w, d, k⟩ := r
      obtain ⟨hw, hd, -⟩ := rOut_rIn hN hG hu hc h
      exact ⟨mem_cnodes_real.mpr ⟨he, hw⟩, hd⟩
    | none =>
      have hm : (u, c) ∈ G.freeOut N := mem_freeOut.mpr ⟨hu, hc, h⟩
      refine ⟨mem_cnodes_fill.mpr ⟨List.idxOf_lt_length_iff.mpr hm, ?_⟩, he⟩
      have := (pF_spec (G := G) hN ((G.freeOut N).idxOf (u, c))).2; omega
  | fill p j =>
    obtain ⟨hp, hj⟩ := mem_cnodes_fill.mp hx
    simp only [Cubic.cnx]
    split_ifs with h
    · exact ⟨mem_cnodes_fill.mpr ⟨hp, h⟩, hc⟩
    · have hp' : p < (G.freeIn N).length := by rw [← length_freeOut hN hG]; exact hp
      have hy := mem_freeIn.mp (py_mem hp')
      exact ⟨mem_cnodes_real.mpr ⟨hc, hy.1⟩, hy.2.1⟩

private theorem cpv_mem (hN : 4 ≤ N) (hG : G.Ok) {x : CNode} (hx : x ∈ G.cnodes N) {c : ℕ}
    (hc : c < 2) :
    (G.cpv N x c).1 ∈ G.cnodes N ∧ (G.cpv N x c).2 < 2 := by
  cases x with
  | real e u =>
    obtain ⟨he, hu⟩ := mem_cnodes_real.mp hx
    simp only [Cubic.cpv]
    cases h : G.rIn N u c with
    | some r =>
      obtain ⟨u', c'⟩ := r
      obtain ⟨hu', hc', -⟩ := rIn_rOut hN hG hu hc h
      exact ⟨mem_cnodes_real.mpr ⟨he, hu'⟩, hc'⟩
    | none =>
      have hm : (u, c) ∈ G.freeIn N := mem_freeIn.mpr ⟨hu, hc, h⟩
      have hp := List.idxOf_lt_length_iff.mpr hm
      rw [← length_freeOut hN hG] at hp
      refine ⟨mem_cnodes_fill.mpr ⟨hp, ?_⟩, he⟩
      have := (pF_spec (G := G) hN ((G.freeIn N).idxOf (u, c))).2; omega
  | fill p j =>
    obtain ⟨hp, hj⟩ := mem_cnodes_fill.mp hx
    simp only [Cubic.cpv]
    split_ifs with h
    · have hx' := mem_freeOut.mp (px_mem hp)
      exact ⟨mem_cnodes_real.mpr ⟨hc, hx'.1⟩, hx'.2.1⟩
    · exact ⟨mem_cnodes_fill.mpr ⟨hp, by omega⟩, hc⟩

private theorem cpv_cnx (hN : 4 ≤ N) (hG : G.Ok) {x : CNode} (hx : x ∈ G.cnodes N) {c : ℕ}
    (hc : c < 2) :
    G.cpv N (G.cnx N x c).1 (G.cnx N x c).2 = (x, c) := by
  cases x with
  | real e u =>
    obtain ⟨he, hu⟩ := mem_cnodes_real.mp hx
    cases h : G.rOut N u c with
    | some r =>
      obtain ⟨w, d, k⟩ := r
      obtain ⟨-, -, hin⟩ := rOut_rIn hN hG hu hc h
      simp only [Cubic.cnx, h, Cubic.cpv, hin]
    | none =>
      have hm : (u, c) ∈ G.freeOut N := mem_freeOut.mpr ⟨hu, hc, h⟩
      simp only [Cubic.cnx, h, Cubic.cpv, ite_true, px_idxOf hm]
  | fill p j =>
    obtain ⟨hp, hj⟩ := mem_cnodes_fill.mp hx
    by_cases h : j + 2 < G.pF N p
    · simp only [Cubic.cnx, h, ite_true, Cubic.cpv, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel]
    · have hp' : p < (G.freeIn N).length := by rw [← length_freeOut hN hG]; exact hp
      have hy := mem_freeIn.mp (py_mem hp')
      simp only [Cubic.cnx, h, ite_false, Cubic.cpv, hy.2.2, Prod.mk.eta, idxOf_py hp']
      congr 2; omega

private theorem cnx_cpv (hN : 4 ≤ N) (hG : G.Ok) {x : CNode} (hx : x ∈ G.cnodes N) {c : ℕ}
    (hc : c < 2) :
    G.cnx N (G.cpv N x c).1 (G.cpv N x c).2 = (x, c) := by
  cases x with
  | real e u =>
    obtain ⟨he, hu⟩ := mem_cnodes_real.mp hx
    cases h : G.rIn N u c with
    | some r =>
      obtain ⟨u', c'⟩ := r
      obtain ⟨-, -, k, hout⟩ := rIn_rOut hN hG hu hc h
      simp only [Cubic.cpv, h, Cubic.cnx, hout]
    | none =>
      have hm : (u, c) ∈ G.freeIn N := mem_freeIn.mpr ⟨hu, hc, h⟩
      have := (pF_spec (G := G) hN ((G.freeIn N).idxOf (u, c))).2
      simp only [Cubic.cpv, h, Cubic.cnx, show ¬ (G.pF N ((G.freeIn N).idxOf (u, c)) - 2 + 2 <
        G.pF N ((G.freeIn N).idxOf (u, c))) by omega, ite_false, py_idxOf hm]
  | fill p j =>
    obtain ⟨hp, hj⟩ := mem_cnodes_fill.mp hx
    by_cases h : j = 0
    · subst h
      have hx' := mem_freeOut.mp (px_mem hp)
      simp only [Cubic.cpv, ite_true, Cubic.cnx, hx'.2.2, Prod.mk.eta, idxOf_px hp]
    · simp only [Cubic.cpv, h, ite_false, Cubic.cnx, show j - 1 + 2 < G.pF N p by omega,
        ite_true, show j - 1 + 1 = j by omega]

end Perm

section System

variable {G : Cubic} {m : ℕ}

private theorem cphi_cnx (hm : 3 ≤ m) {x : CNode} (hx : x ∈ G.cnodes (m + 1)) {c : ℕ}
    (hc : c < 2) : G.cphi (m + 1) (G.cnx (m + 1) x c).1 =
      G.cphi (m + 1) x + 1 - (m + 1 : ℕ) * G.ck (m + 1) x c := by
  have hN : 4 ≤ m + 1 := by omega
  cases x with
  | real e u =>
    obtain ⟨he, hu⟩ := mem_cnodes_real.mp hx
    cases h : G.rOut (m + 1) u c with
    | some r =>
      obtain ⟨w, d, k⟩ := r
      simp only [Cubic.cnx, h, Cubic.cphi, Cubic.ck]
      exact rOut_phi hN hu h
    | none =>
      have hm' : (u, c) ∈ G.freeOut (m + 1) := mem_freeOut.mpr ⟨hu, hc, h⟩
      simp only [Cubic.cnx, h, Cubic.cphi, Cubic.ck, px_idxOf hm']
      push_cast; ring
  | fill p j =>
    obtain ⟨hp, hj⟩ := mem_cnodes_fill.mp hx
    by_cases h : j + 2 < G.pF (m + 1) p
    · simp only [Cubic.cnx, h, ite_true, Cubic.cphi, Cubic.ck]
      push_cast; ring
    · have hsp := pF_spec (G := G) hN p
      simp only [Cubic.cnx, h, ite_false, Cubic.cphi, Cubic.ck]
      have hjj : (j : ℤ) = (G.pF (m + 1) p : ℤ) - 2 := by omega
      rw [hjj, hsp.1]
      push_cast; ring

/-- The switches of the polygons of the completed network: `P` names a copy of the network, a vertex
and one of its `19` polygons. -/
def Cubic.csqs (G : Cubic) (m : ℕ) (P : Fin 2 × Fin G.nv × Fin 19) (j : Fin (m + 1)) : CNode :=
  .real P.1 (G.pSq (m + 1) P.2.1 P.2.2 j)

/-- The out-slots by which the polygons of the completed network leave their switches. -/
def Cubic.coutc (G : Cubic) (m : ℕ) (P : Fin 2 × Fin G.nv × Fin 19) (j : Fin (m + 1)) : ℕ :=
  G.pOut (m + 1) P.2.1 P.2.2 j

private theorem fin_succ_val (hm : 1 ≤ m) (j : Fin (m + 1)) :
    (j + 1).val = (j.val + 1) % (m + 1) := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]

/-- **The completed network is a polygon system.** For `m ≥ 3` and consistent tables, the listed
nodes with the port permutation, its inverse, the potential and `k` form a polygon system, whose
routes are the `19` polygons of each vertex in each of the two copies. -/
theorem polySystemL (hm : 3 ≤ m) (hG : G.Ok) :
    PolySystemL CNode (G.cnodes (m + 1)) m (G.cnx (m + 1)) (G.cpv (m + 1)) (G.cphi (m + 1))
      (G.ck (m + 1)) (Fin 2 × Fin G.nv × Fin 19) (G.csqs m) (G.coutc m) where
  nodup := cnodes_nodup
  nx_mem x hx c hc := cnx_mem (by omega) hG hx hc
  pv_mem x hx c hc := cpv_mem (by omega) hG hx hc
  left x hx c hc := cpv_cnx (by omega) hG hx hc
  right x hx c hc := cnx_cpv (by omega) hG hx hc
  pot x hx c hc := cphi_cnx hm hx hc
  sqs_mem P j := mem_cnodes_real.mpr ⟨P.1.isLt, pSq_valid (by omega) hG P.2.1.isLt P.2.2.isLt
    j.isLt⟩
  outc_lt P j := pOut_lt P.2.2.isLt
  next P j := by
    obtain ⟨d, hd⟩ := pStep (G := G) (N := m + 1) (by omega) hG P.2.1.isLt P.2.2.isLt j.isLt
    simp only [Cubic.csqs, Cubic.coutc, Cubic.cnx, hd, fin_succ_val (by omega) j]
  inj P i j h := by
    simp only [Cubic.csqs, CNode.real.injEq] at h
    exact Fin.ext (pSq_inj (by omega) P.2.2.isLt i.isLt j.isLt h.2)
  k_out P j := by
    obtain ⟨d, hd⟩ := pStep (G := G) (N := m + 1) (by omega) hG P.2.1.isLt P.2.2.isLt j.isLt
    simp only [Cubic.csqs, Cubic.coutc, Cubic.ck, hd]
    congr 1
    apply propext
    rw [Fin.ext_iff, Fin.val_last]
    omega
  wrap x hx c hc hk := by
    cases x with
    | real e u =>
      obtain ⟨he, hu⟩ := mem_cnodes_real.mp hx
      cases h : G.rOut (m + 1) u c with
      | some r =>
        obtain ⟨w, d, k⟩ := r
        simp only [Cubic.ck, h] at hk
        subst hk
        obtain ⟨v, q, hv, hq, h1, h2⟩ := wrap_closes (by omega) hG hu hc h
        rw [Nat.add_sub_cancel] at h1 h2
        refine ⟨(⟨e, he⟩, ⟨v, hv⟩, ⟨q, hq⟩), ?_, ?_⟩
        · simp only [Cubic.csqs, Fin.val_last, h1]
        · simp only [Cubic.coutc, Fin.val_last, h2]
      | none => simp [Cubic.ck, h] at hk
    | fill p j =>
      simp only [Cubic.ck] at hk
      split_ifs at hk
      unfold Cubic.pK at hk
      omega
  det P := by
    obtain ⟨⟨e, he⟩, ⟨v, hv⟩, ⟨q, hq⟩⟩ := P
    by_cases hb : Backward q
    · left
      intro i x hx c hc hk hn
      cases x with
      | real e' u =>
        obtain ⟨he', hu⟩ := mem_cnodes_real.mp hx
        cases h : G.rOut (m + 1) u c with
        | none => simp [Cubic.ck, h] at hk
        | some r =>
          obtain ⟨w, d, k⟩ := r
          simp only [Cubic.ck, h] at hk
          subst hk
          simp only [Cubic.cnx, h, Cubic.csqs, CNode.real.injEq] at hn
          obtain ⟨rfl, rfl⟩ := hn
          obtain ⟨h1, h2⟩ := back_det (by omega) hG hq hb (by simp) (by simp) hu hc h
          refine ⟨?_, ?_⟩
          · simp only [Cubic.csqs, h1, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
          · simp only [Cubic.coutc, h2, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
      | fill p j =>
        simp only [Cubic.ck] at hk
        split_ifs at hk with h
        · simp only [Cubic.cnx, h, ite_true, Cubic.csqs] at hn
          exact CNode.noConfusion hn
        · unfold Cubic.pK at hk; omega
    · right
      refine ⟨by omega, fun i c hc hk => ?_⟩
      have hq0 : q ≠ 0 := fun h => hb (.inl h)
      have hq5 : (q - 1) % 6 = 5 := by
        by_contra h; exact hb (.inr (by omega))
      have hqe : q = 1 + 6 * ((q - 1) / 6) + 5 := by omega
      have hs : (q - 1) / 6 < 3 := by omega
      simp only [Cubic.ck, Cubic.csqs, Fin.val_castSucc] at hk
      simp only [Cubic.coutc, Fin.val_castSucc]
      cases h : G.rOut (m + 1) (G.pSq (m + 1) v q i) c with
      | none => rw [h] at hk; simp at hk
      | some r =>
        obtain ⟨w, d, k⟩ := r
        rw [h] at hk
        simp only at hk
        subst hk
        rw [hqe] at h ⊢
        exact fwd_det (by omega) hs (by omega) hc h

end System

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget
