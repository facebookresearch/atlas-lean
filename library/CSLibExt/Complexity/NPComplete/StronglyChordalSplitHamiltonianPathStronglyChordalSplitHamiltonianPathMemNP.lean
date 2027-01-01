/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs
import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.SplitObstructions

/-!
# HAMILTONIAN PATH on strongly chordal split graphs belongs to NP

`stronglyChordalSplitHamiltonianPath_mem_NP` uses a Hamiltonian path and a split partition
as part of the certificate. In a split graph, an even cycle of length at least six without
an odd chord must alternate between the two parts. Such a cycle induces a cycle in the graph
of crossing edges, and conversely any induced cycle of length at least six there has no odd
chord in the original graph.

The rest of the certificate lets the chordal bipartite pathwidth verifier check the crossing
graph. A single bag containing every vertex meets the chosen width bound. The Hamiltonian
path bounds the vertex count in terms of the edge list, so the path and partition have
polynomial-size encodings even though the input gives the vertex count in binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

section Cycle

open SimpleGraph

/-- Consecutive indices, including the closing edge. -/
private def Next (k i j : ℕ) : Prop :=
  j = i + 1 ∨ (j = 0 ∧ i + 1 = k)

private theorem cycle_adj_iff {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔ Next k i j ∨ Next k j i := by
  have step (a b : Fin k) :
      (k - a.val + b.val) % k = 1 ↔ Next k a b := by
    unfold Next
    have ha := a.isLt
    have hb := b.isLt
    by_cases hab : a.val ≤ b.val
    · rw [show k - a.val + b.val = b.val - a.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub, step, step]
  tauto

private theorem cyclic_walk {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → V) (hf : Function.Injective f)
    (he : ∀ i j : Fin k, Next k i j → G.Adj (f i) (f j)) :
    ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = k ∧
      ∀ i : Fin k, c.getVert i = f i := by
  let ix (i : Fin (k + 1)) : Fin k := ⟨i.val % k, Nat.mod_lt _ (by omega)⟩
  let l := List.ofFn (fun i => f (ix i))
  have hl : l.length = k + 1 := List.length_ofFn
  have hn : l ≠ [] := fun h => by simp [h] at hl
  have helem (i : ℕ) (hi : i < l.length) :
      l[i] = f ⟨i % k, Nat.mod_lt _ (by omega)⟩ := List.getElem_ofFn hi
  have hchain : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [helem, helem]
    apply he
    unfold Next
    have hi' : i < k := by omega
    dsimp only
    rw [Nat.mod_eq_of_lt hi']
    by_cases hj : i + 1 < k
    · exact Or.inl (Nat.mod_eq_of_lt hj)
    · have heq : i + 1 = k := by omega
      exact Or.inr ⟨by simp [heq], heq⟩
  have hhead : l.head hn = f ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem, helem]
    simp
  have hlast : l.getLast hn = f ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem, helem, hl, Nat.add_sub_cancel]
    exact congrArg f (Fin.ext (Nat.mod_self k))
  let p := Walk.ofSupport l hn hchain
  let c := p.copy rfl (hlast.trans hhead.symm)
  have hc_len : c.length = k := by
    simp [c, p, Walk.length_ofSupport, hl]
  have hc_sup : c.support = l := by simp [c, p, Walk.support_ofSupport]
  have hc_nil : ¬ c.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨_, c, ?_, hc_len, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def,
      c.support_tail_of_not_nil hc_nil, hc_sup]
    refine ⟨List.nodup_iff_injective_getElem.mpr ?_, by omega⟩
    intro i j hij
    apply Fin.ext
    have hbound (t : Fin l.tail.length) : t.val < k := by
      have ht : t.val < l.length - 1 := by simpa only [List.length_tail] using t.isLt
      omega
    simp only [List.getElem_tail, helem] at hij
    have hmod := congrArg Fin.val (hf hij)
    change (i.val + 1) % k = (j.val + 1) % k at hmod
    have hi := hbound i
    have hj := hbound j
    by_cases hi' : i.val + 1 < k <;> by_cases hj' : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod
      omega
    · rw [Nat.mod_eq_of_lt hi', show j.val + 1 = k by omega, Nat.mod_self] at hmod
      omega
    · rw [Nat.mod_eq_of_lt hj', show i.val + 1 = k by omega, Nat.mod_self] at hmod
      omega
    · omega
  · intro i
    have hi : i.val ≤ c.length := by have := i.isLt; omega
    rw [c.getVert_eq_support_getElem hi]
    simp only [hc_sup, helem]
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem cycle_vertices_injective {V : Type} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length => c.getVert i) := by
  have hn : c.support.dropLast.Nodup := c.tail_support_perm_dropLast_support.nodup_iff.mp
    ((c.support_tail_of_not_nil hc.not_nil) ▸ hc.isPath_tail.support_nodup)
  intro i j hij
  have hs : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, c.length_support]
    omega
  apply Fin.ext
  have hi : i.val < c.support.dropLast.length := hs.symm ▸ i.isLt
  have hj : j.val < c.support.dropLast.length := hs.symm ▸ j.isLt
  have he : c.support.dropLast[i.val]'hi = c.support.dropLast[j.val]'hj := by
    rw [List.getElem_dropLast, List.getElem_dropLast,
      ← c.getVert_eq_support_getElem i.isLt.le, ← c.getVert_eq_support_getElem j.isLt.le]
    exact hij
  exact hn.getElem_inj_iff.mp he

private theorem walk_next {V : Type} {G : SimpleGraph V} {v : V} (c : G.Walk v v)
    {i j : Fin c.length} (h : Next c.length i j) : G.Adj (c.getVert i) (c.getVert j) := by
  have he := c.adj_getVert_succ i.isLt
  rcases h with h | ⟨h, h'⟩
  · rwa [← h] at he
  · have hj : c.getVert j = v := by rw [h, c.getVert_zero]
    simpa only [h', c.getVert_length, hj] using he

private theorem odd_chord_of_gap {V : Type} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (i j : Fin c.length) (hp : i.val % 2 ≠ j.val % 2)
    (hn : ¬ (cycleGraph c.length).Adj i j) (hk : 6 ≤ c.length) (he : Even c.length)
    (ha : G.Adj (c.getVert i) (c.getVert j)) : HasOddChord c := by
  rw [cycle_adj_iff (by omega)] at hn
  unfold Next at hn
  have hpar := Nat.even_iff.mp he
  rcases lt_or_ge i.val j.val with h | h
  · exact ⟨i, j, h, j.isLt, by simpa [Nat.odd_iff] using (show (j.val - i.val) % 2 = 1 by omega),
      by omega, by have := j.isLt; omega, ha⟩
  · exact ⟨j, i, by omega, i.isLt,
      by simpa [Nat.odd_iff] using (show (i.val - j.val) % 2 = 1 by omega),
      by omega, by have := i.isLt; omega, ha.symm⟩

private theorem no_induced_cycle_of_split {V : Type} [Finite V] {G : SimpleGraph V}
    {C : Set V} (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ) :
    ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  have hf := splitPartition_iff_forbidden_induced.mp ⟨C, hC, hI⟩
  intro k hk
  rcases eq_or_ne k 4 with rfl | h4
  · exact hf.2.1
  rcases eq_or_ne k 5 with rfl | h5
  · exact hf.2.2
  rintro ⟨f⟩
  have edge {i j : Fin k} (h : Next k i j) : G.Adj (f i) (f j) :=
    f.map_rel_iff.mpr ((cycle_adj_iff (by omega) i j).mpr (Or.inl h))
  have cover {i j : Fin k} (h : Next k i j) : f i ∈ C ∨ f j ∈ C := by
    by_contra! hh
    have he := edge h
    exact hI hh.1 hh.2 he.ne he
  have h01 := cover (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Or.inl rfl)
  have h34 := cover (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) (Or.inl rfl)
  have impossible (i j : Fin k) (hi : i.val ≤ 1) (hj : 3 ≤ j.val ∧ j.val ≤ 4)
      (hci : f i ∈ C) (hcj : f j ∈ C) : False := by
    have he := hC hci hcj (fun h => by have := congrArg Fin.val (f.injective h); omega)
    have hh := (cycle_adj_iff (by omega) i j).mp (f.map_rel_iff.mp he)
    unfold Next at hh
    omega
  rcases h01 with h | h <;> rcases h34 with h' | h' <;>
    exact impossible _ _ (by norm_num) (by norm_num) h h'

private theorem alternates {V : Type} {G : SimpleGraph V} {C : Set V}
    (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) (hk : 6 ≤ c.length)
    (he : Even c.length) (hno : ¬ HasOddChord c) :
    ∀ i j : Fin c.length, Next c.length i j → (c.getVert i ∈ C ↔ c.getVert j ∉ C) := by
  intro i j h
  have hEdge := walk_next c h
  constructor
  · intro hi hj
    let u : Fin c.length := ⟨(i.val + 3) % c.length, Nat.mod_lt _ (by omega)⟩
    let w : Fin c.length := ⟨(i.val + 4) % c.length, Nat.mod_lt _ (by omega)⟩
    have huv : (i.val + 3 < c.length ∧ u.val = i.val + 3) ∨
        (c.length ≤ i.val + 3 ∧ u.val = i.val + 3 - c.length) := by
      change (_ ∧ (i.val + 3) % c.length = _) ∨ (_ ∧ (i.val + 3) % c.length = _)
      by_cases hlt : i.val + 3 < c.length
      · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
      · exact Or.inr ⟨by omega, (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt
          (by have := i.isLt; omega))⟩
    have hwv : (i.val + 4 < c.length ∧ w.val = i.val + 4) ∨
        (c.length ≤ i.val + 4 ∧ w.val = i.val + 4 - c.length) := by
      change (_ ∧ (i.val + 4) % c.length = _) ∨ (_ ∧ (i.val + 4) % c.length = _)
      by_cases hlt : i.val + 4 < c.length
      · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
      · exact Or.inr ⟨by omega, (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt
          (by have := i.isLt; omega))⟩
    have hu := u.isLt
    have hw := w.isLt
    have hi' := i.isLt
    have hj' := j.isLt
    have huw : Next c.length u w := by unfold Next; omega
    have hei : ¬ (cycleGraph c.length).Adj i u := by
      rw [cycle_adj_iff (by omega)]
      unfold Next
      omega
    have hej : ¬ (cycleGraph c.length).Adj j w := by
      rw [cycle_adj_iff (by omega)]
      unfold Next at h ⊢
      omega
    have hp := Nat.even_iff.mp he
    have hcu : c.getVert u ∉ C := by
      intro hmem
      have hne : i ≠ u := fun e => by have := congrArg Fin.val e; omega
      exact hno (odd_chord_of_gap i u (by omega) hei hk he
        (hC hi hmem ((cycle_vertices_injective hc).ne hne)))
    have hcw : c.getVert w ∉ C := by
      intro hmem
      have hne : j ≠ w := fun e => by
        have := congrArg Fin.val e
        unfold Next at h
        omega
      exact hno (odd_chord_of_gap j w (by unfold Next at h; omega) hej hk he
        (hC hj hmem ((cycle_vertices_injective hc).ne hne)))
    have he' := walk_next c huw
    exact hI hcu hcw he'.ne he'
  · intro hj
    by_contra hi
    exact hI hi hj hEdge.ne hEdge

private theorem parity_of_alternation {k : ℕ} {P : Fin k → Prop}
    (h : ∀ i j : Fin k, Next k i j → (P i ↔ ¬ P j)) (i j : Fin k) :
    (P i ↔ P j) ↔ i.val % 2 = j.val % 2 := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have base (m : ℕ) (hm : m < k) : P ⟨m, hm⟩ ↔
      (P ⟨0, hk⟩ ↔ m % 2 = 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp := h ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Or.inl rfl)
      have hi := ih (by omega)
      have hm' : (m + 1) % 2 = 0 ↔ ¬ m % 2 = 0 := by omega
      rw [hm']
      tauto
  have hi := base i.val i.isLt
  have hj := base j.val j.isLt
  have hp : (i.val % 2 = j.val % 2) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by omega
  rw [hp]
  tauto

private theorem even_of_alternation {k : ℕ} (hk : 3 ≤ k) {P : Fin k → Prop}
    (h : ∀ i j : Fin k, Next k i j → (P i ↔ ¬ P j)) : Even k := by
  let a : Fin k := ⟨k - 1, by omega⟩
  let b : Fin k := ⟨0, by omega⟩
  have hnext : Next k a b := Or.inr ⟨rfl, by dsimp [a]; omega⟩
  have hl := h a b hnext
  have hp := parity_of_alternation h a b
  have hh : a.val % 2 ≠ b.val % 2 := fun he => by have := hp.mpr he; tauto
  change (k - 1) % 2 ≠ 0 % 2 at hh
  exact Nat.even_iff.mpr (by omega)

private theorem stronglyChordal_iff_cross {V : Type} [Finite V]
    {G H : SimpleGraph V} {C : Set V} (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ)
    (hcross : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ (u ∈ C ↔ v ∉ C)) :
    IsStronglyChordal G ↔ ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained H := by
  constructor
  · intro hs k hk
    rintro ⟨f⟩
    have hstep (i j : Fin k) (h : Next k i j) :=
      (hcross _ _).mp (f.map_rel_iff.mpr ((cycle_adj_iff (by omega) i j).mpr (Or.inl h)))
    have ht (i j : Fin k) (h : Next k i j) : f i ∈ C ↔ f j ∉ C := (hstep i j h).2
    obtain ⟨v, c, hc, hlen, hget⟩ := cyclic_walk (by omega) f f.injective
      (fun i j h => (hstep i j h).1)
    obtain ⟨i, j, hij, hj, ho, hd, hb, ha⟩ :=
      hs.2 v c hc (hlen ▸ even_of_alternation (by omega) ht) (hlen ▸ hk)
    let a : Fin k := ⟨i, by omega⟩
    let b : Fin k := ⟨j, by omega⟩
    have hp := parity_of_alternation ht a b
    have ho' := Nat.odd_iff.mp ho
    have hsides : f a ∈ C ↔ f b ∉ C := by
      have hne : a.val % 2 ≠ b.val % 2 := by dsimp [a, b]; omega
      have hnot := mt hp.mp hne
      tauto
    have ha' : G.Adj (f a) (f b) := by
      rw [← hget a, ← hget b]
      exact ha
    have hd' := f.map_rel_iff.mp ((hcross _ _).mpr ⟨ha', hsides⟩)
    rw [cycle_adj_iff (by omega)] at hd'
    unfold Next at hd'
    dsimp [a, b] at hd'
    omega
  · intro hs
    refine ⟨no_induced_cycle_of_split hC hI, ?_⟩
    intro v c hc he hk
    by_contra hno
    have halt := alternates hC hI hc hk he hno
    apply hs c.length hk
    refine ⟨{ toFun := fun i => c.getVert i
              inj' := cycle_vertices_injective hc
              map_rel_iff' := ?_ }⟩
    intro i j
    constructor
    · intro h
      by_contra hn
      obtain ⟨hg, hp⟩ := (hcross _ _).mp h
      have hpar := parity_of_alternation halt i j
      exact hno (odd_chord_of_gap i j (fun e => by have := hpar.mpr e; tauto) hn hk he hg)
    · intro h
      rcases (cycle_adj_iff (by omega) i j).mp h with h | h
      · exact (hcross _ _).mpr ⟨walk_next c h, halt i j h⟩
      · exact ((hcross _ _).mpr ⟨walk_next c h, halt j i h⟩).symm

end Cycle

section Certificate

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open PolyRaw
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyFromRaw polyLengthLe polySize)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Data := HamiltonianPathUndirectedInstance × List ℕ × List ℕ × Bits

private theorem raw_all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => (l a).all fun b => f (a, b)) := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd)
    (1 : Polynomial ℕ) (fun b (bs : List Bool) => by rw [PolyRaw.encode_bool]; simp)
  have hs : ∀ (bs : List Bool) (b : Bool), bs.foldl Bool.and b = (b && bs.all id) := by
    intro bs
    induction bs with
    | nil => simp
    | cons d bs ih => intro b; simp [ih, Bool.and_assoc]
  have hmap := PolyRaw.listMap (f := fun a b => f (a, b)) hl hf
  refine ((PolyRaw.pair (PolyRaw.const true) hmap).comp hfold).congr fun a => ?_
  simp [hs, List.all_map]

private theorem raw_any {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => (l a).any fun b => f (a, b)) := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp Bool.or PolyRaw.fst PolyRaw.snd)
    (1 : Polynomial ℕ) (fun b (bs : List Bool) => by rw [PolyRaw.encode_bool]; simp)
  have hs : ∀ (bs : List Bool) (b : Bool), bs.foldl Bool.or b = (b || bs.any id) := by
    intro bs
    induction bs with
    | nil => simp
    | cons d bs ih => intro b; simp [ih, Bool.or_assoc]
  have hmap := PolyRaw.listMap (f := fun a b => f (a, b)) hl hf
  refine ((PolyRaw.pair (PolyRaw.const false) hmap).comp hfold).congr fun a => ?_
  simp [hs, List.any_map]

private theorem raw_not {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : PolyRaw f) :
    PolyRaw (fun a => !(f a)) :=
  (PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false))

private theorem raw_tail {α : Type} [BitstringEncoding α] :
    PolyRaw (List.tail : List α → List α) := by
  refine ⟨afterFrame, polyAfterFrame, ?_⟩
  rintro (_ | ⟨a, l⟩)
  · rfl
  · rw [PolyRaw.encode_cons, afterFrame_delimit, List.tail_cons]

private def edgeEq (e f : Edge) : Bool := decide (e.1 = f.1) && decide (e.2 = f.2)

private theorem edgeEq_eq (e f : Edge) : edgeEq e f = true ↔ e = f := by
  simp [edgeEq, Prod.ext_iff]

private theorem raw_edgeEq : PolyRaw (fun p : Edge × Edge => edgeEq p.1 p.2) :=
  boolOp Bool.and ((pair (fst.comp fst) (snd.comp fst)).comp natEq)
    ((pair (fst.comp snd) (snd.comp snd)).comp natEq)

private def edgeMem (es : List Edge) (e : Edge) : Bool := es.any (edgeEq e)

private theorem edgeMem_eq (es : List Edge) (e : Edge) : edgeMem es e = true ↔ e ∈ es := by
  simp only [edgeMem, List.any_eq_true, edgeEq_eq]
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨e, h, rfl⟩⟩

private theorem raw_edgeMem : PolyRaw (fun p : List Edge × Edge => edgeMem p.1 p.2) :=
  raw_any fst ((pair (fst.comp snd) snd).comp raw_edgeEq)

private def near (es : List Edge) (u v : ℕ) : Bool :=
  !decide (u = v) && (edgeMem es (u, v) || edgeMem es (v, u))

private theorem near_eq {i : HamiltonianPathUndirectedInstance} (u v : Fin i.1) :
    near i.2 u v = true ↔ (Graph i).Adj u v := by
  change _ ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2)
  simp [near, edgeMem_eq, Fin.ext_iff]

private theorem raw_near : PolyRaw (fun p : List Edge × ℕ × ℕ => near p.1 p.2.1 p.2.2) := by
  exact boolOp Bool.and (raw_not (snd.comp natEq))
    (boolOp Bool.or ((pair fst snd).comp raw_edgeMem)
      ((pair fst (snd.comp (pair snd fst))).comp raw_edgeMem))

private def distinct {α : Type} (eqB : α → α → Bool) (l : List α) : Bool :=
  l.zipIdx.all fun a => l.zipIdx.all fun b => decide (a.2 = b.2) || !eqB a.1 b.1

private theorem distinct_eq {α : Type} {eqB : α → α → Bool}
    (he : ∀ a b, eqB a b = true ↔ a = b) (l : List α) :
    distinct eqB l = true ↔ l.Nodup := by
  simp only [distinct, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, he, List.nodup_iff_injective_getElem]
  constructor
  · intro hd i j hij
    have hi : (l[i], i.val) ∈ l.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
    have hj : (l[j], j.val) ∈ l.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
    exact Fin.ext ((hd _ hi _ hj).resolve_right (by simpa using hij))
  · intro hd a ha b hb
    obtain ⟨hi, hia⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)
    obtain ⟨hj, hjb⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)
    by_cases h : a.1 = b.1
    · have he : (⟨a.2, hi⟩ : Fin l.length) = ⟨b.2, hj⟩ :=
        hd (hia.trans (h.trans hjb.symm))
      exact Or.inl (congrArg Fin.val he)
    · exact Or.inr h

private theorem raw_distinct {α : Type} [BitstringEncoding α] {eqB : α → α → Bool}
    (he : PolyRaw (fun p : α × α => eqB p.1 p.2)) : PolyRaw (distinct eqB) := by
  unfold distinct
  apply raw_all (f := fun p => p.1.zipIdx.all
    fun b => decide (p.2.2 = b.2) || !eqB p.2.1 b.1) zipIdx
  apply raw_all (α := List α × (α × ℕ)) (β := α × ℕ)
    (f := fun p => decide (p.1.2.2 = p.2.2) || !eqB p.1.2.1 p.2.1)
    (fst.comp zipIdx)
  exact boolOp Bool.or ((pair (fst.comp snd |>.comp snd) (snd.comp snd)).comp natEq)
    (raw_not ((pair (fst.comp snd |>.comp fst) (snd.comp fst)).comp he))

private def hasVertex (C : List ℕ) (u : ℕ) : Bool := C.any fun v => decide (u = v)

private theorem hasVertex_eq (C : List ℕ) (u : ℕ) : hasVertex C u = true ↔ u ∈ C := by
  simp only [hasVertex, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨u, h, rfl⟩⟩

private theorem raw_hasVertex : PolyRaw (fun p : List ℕ × ℕ => hasVertex p.1 p.2) :=
  raw_any fst ((pair (fst.comp snd) snd).comp natEq)

private def validEdge (i : HamiltonianPathUndirectedInstance) (e : Edge) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    !edgeMem i.2 (e.2, e.1)

private def validInput (i : HamiltonianPathUndirectedInstance) : Bool :=
  decide (0 < i.1) && distinct edgeEq i.2 && i.2.all (validEdge i)

private theorem validInput_eq (i : HamiltonianPathUndirectedInstance) :
    validInput i = true ↔ HamiltonianPathUndirected.WellFormed i := by
  simp [validInput, validEdge, HamiltonianPathUndirected.WellFormed,
    distinct_eq edgeEq_eq, Bool.and_eq_true, List.all_eq_true, ← Bool.not_eq_true,
    edgeMem_eq, and_assoc]

private theorem raw_validInput : PolyRaw validInput := by
  apply boolOp Bool.and (boolOp Bool.and ((pair (const 0) fst).comp natLt)
    (snd.comp (raw_distinct raw_edgeEq)))
  apply raw_all (f := fun p => validEdge p.1 p.2) snd
  have n : PolyRaw (fun p : HamiltonianPathUndirectedInstance × Edge => p.1.1) := fst.comp fst
  have u : PolyRaw (fun p : HamiltonianPathUndirectedInstance × Edge => p.2.1) := snd.comp fst
  have v : PolyRaw (fun p : HamiltonianPathUndirectedInstance × Edge => p.2.2) := snd.comp snd
  exact boolOp Bool.and (boolOp Bool.and (boolOp Bool.and ((pair u n).comp natLt)
    ((pair v n).comp natLt)) (raw_not (snd.comp natEq)))
    (raw_not ((pair (fst.comp snd) (pair v u)).comp raw_edgeMem))

private def pathOK (i : HamiltonianPathUndirectedInstance) (p : List ℕ) : Bool :=
  decide (p.length = i.1) && distinct (fun u v => decide (u = v)) p &&
    p.all (fun u => decide (u < i.1)) &&
    (p.zip p.tail).all fun e => near i.2 e.1 e.2

private theorem all_zip_tail {α : Type} (f : α → α → Bool) (l : List α) :
    (l.zip l.tail).all (fun e => f e.1 e.2) = true ↔
      l.IsChain (fun a b => f a b = true) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simpa [List.isChain_cons_cons, Bool.and_eq_true] using
        (and_congr (Iff.rfl : f a b = true ↔ f a b = true) ih)

private theorem raw_pathOK :
    PolyRaw (fun p : HamiltonianPathUndirectedInstance × List ℕ => pathOK p.1 p.2) := by
  apply boolOp Bool.and
  · apply boolOp Bool.and
    · exact boolOp Bool.and ((pair (snd.comp length) (fst.comp fst)).comp natEq)
        (snd.comp (raw_distinct natEq))
    · exact raw_all snd ((pair snd (fst.comp (fst.comp fst))).comp natLt)
  · apply raw_all (α := HamiltonianPathUndirectedInstance × List ℕ) (β := Edge)
      (f := fun p => near p.1.1.2 p.2.1 p.2.2)
      ((pair snd (snd.comp raw_tail)).comp zip)
    exact ((pair (fst.comp (fst.comp snd)) snd).comp raw_near)

private theorem path_spec {i : HamiltonianPathUndirectedInstance} {p : List ℕ} :
    pathOK i p = true ↔ p.length = i.1 ∧ p.Nodup ∧ (∀ u ∈ p, u < i.1) ∧
      p.IsChain (fun a b => near i.2 a b = true) := by
  rw [pathOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, all_zip_tail]
  simp only [distinct_eq (eqB := fun u v : ℕ => decide (u = v))
    (fun _ _ => decide_eq_true_iff), decide_eq_true_eq, List.all_eq_true, and_assoc]

private theorem path_info {i : HamiltonianPathUndirectedInstance} {p : List ℕ}
    (h : pathOK i p = true) :
    p.length = i.1 ∧ p.Nodup ∧ (∀ u ∈ p, u < i.1) ∧
      p.IsChain (fun a b => near i.2 a b = true) :=
  path_spec.mp h

private theorem pathOK_iff {i : HamiltonianPathUndirectedInstance} {p : List (Fin i.1)} :
    pathOK i (p.map Fin.val) = true ↔ p.length = i.1 ∧ p.Nodup ∧ p.IsChain (Graph i).Adj := by
  rw [path_spec, List.isChain_map, List.length_map, List.nodup_map_iff Fin.val_injective]
  simp [near_eq]

private theorem path_of_check {i : HamiltonianPathUndirectedInstance} {p : List ℕ}
    (h : pathOK i p = true) :
    HamiltonianPathUndirectedFeasible i ∧ ∀ v : Fin i.1, v.val ∈ p := by
  let q : List (Fin i.1) := p.attach.map fun v => ⟨v.val, (path_info h).2.2.1 _ v.property⟩
  have hq : q.map Fin.val = p := by simp [q, List.map_map, Function.comp_def]
  obtain ⟨hl, hn, hc⟩ := (pathOK_iff (i := i) (p := q)).mp (by simpa only [hq] using h)
  have hfull : q.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [List.toFinset_card_of_nodup hn, hl])
  have hm (v : Fin i.1) : v ∈ q := by
    have : v ∈ q.toFinset := hfull ▸ Finset.mem_univ v
    simpa using this
  exact ⟨⟨q, hn, hl, hm, List.isChain_iff_getElem.mp hc⟩,
    fun v => hq ▸ List.mem_map_of_mem (hm v)⟩

private def splitPair (es : List Edge) (C : List ℕ) (e : Edge) : Bool :=
  if hasVertex C e.1 == hasVertex C e.2 then
    if hasVertex C e.1 then decide (e.1 = e.2) || near es e.1 e.2
    else !(near es e.1 e.2)
  else true

private def splitOK (es : List Edge) (C p : List ℕ) : Bool :=
  p.all fun u => p.all fun v => splitPair es C (u, v)

private theorem raw_splitPair :
    PolyRaw (fun p : List Edge × List ℕ × Edge => splitPair p.1 p.2.1 p.2.2) := by
  have c : PolyRaw (fun p : List Edge × List ℕ × Edge => p.2.1) := snd.comp fst
  have e : PolyRaw (fun p : List Edge × List ℕ × Edge => p.2.2) := snd.comp snd
  have u := (pair c (e.comp fst)).comp raw_hasVertex
  have v := (pair c (e.comp snd)).comp raw_hasVertex
  have a := (pair fst e).comp raw_near
  exact ite (boolOp BEq.beq u v)
    (ite u (boolOp Bool.or (e.comp natEq) a) (raw_not a)) (const true)

private theorem raw_splitOK :
    PolyRaw (fun p : List Edge × List ℕ × List ℕ => splitOK p.1 p.2.1 p.2.2) := by
  unfold splitOK
  apply raw_all (f := fun p => p.1.2.2.all fun v => splitPair p.1.1 p.1.2.1 (p.2, v))
    (snd.comp snd)
  apply raw_all (f := fun p => splitPair p.1.1.1 p.1.1.2.1 (p.1.2, p.2))
    (fst.comp (snd.comp snd))
  exact (pair (fst.comp (fst.comp fst)) (pair (fst.comp (fst.comp (snd.comp fst)))
    (pair (fst.comp snd) snd))).comp raw_splitPair

private theorem splitOK_iff {i : HamiltonianPathUndirectedInstance} {C p : List ℕ}
    (hb : ∀ u ∈ p, u < i.1) (hm : ∀ u : Fin i.1, u.val ∈ p) :
    splitOK i.2 C p = true ↔
      (Graph i).IsClique {v | v.val ∈ C} ∧ (Graph i).IsIndepSet {v | v.val ∈ C}ᶜ := by
  rw [splitOK, List.all_eq_true]
  simp only [List.all_eq_true]
  have point (u v : Fin i.1) :
      splitPair i.2 C (u.val, v.val) = true ↔
        (u.val ∈ C → v.val ∈ C → u ≠ v → (Graph i).Adj u v) ∧
        (u.val ∉ C → v.val ∉ C → ¬ (Graph i).Adj u v) := by
    rw [← hasVertex_eq C u.val, ← hasVertex_eq C v.val]
    cases hu : hasVertex C u.val <;> cases hv : hasVertex C v.val <;>
      simp [splitPair, hu, hv, ← Bool.not_eq_true, near_eq, Fin.ext_iff]
    tauto
  constructor
  · intro h
    exact ⟨fun u hu v hv huv => ((point u v).mp (h _ (hm u) _ (hm v))).1 hu hv huv,
      fun u hu v hv _ => ((point u v).mp (h _ (hm u) _ (hm v))).2 hu hv⟩
  · rintro ⟨hc, hi⟩ u hu v hv
    let x : Fin i.1 := ⟨u, hb u hu⟩
    let y : Fin i.1 := ⟨v, hb v hv⟩
    exact (point x y).mpr ⟨fun hx hy hne => hc hx hy hne,
      fun hx hy hxy => hi hx hy hxy.ne hxy⟩

private def crossEdges (es : List Edge) (C : List ℕ) : List Edge :=
  es.filter fun e => hasVertex C e.1 != hasVertex C e.2

private theorem raw_crossEdges :
    PolyRaw (fun p : List Edge × List ℕ => crossEdges p.1 p.2) := by
  apply (listFlatMap (f := fun p e =>
    if hasVertex p.2 e.1 != hasVertex p.2 e.2 then [e] else []) fst ?_).congr
  · intro p
    unfold crossEdges
    induction p.1 with
    | nil => rfl
    | cons e es ih =>
      cases h : hasVertex p.2 e.1 != hasVertex p.2 e.2 <;>
        simp only [List.flatMap_cons, List.filter_cons, ih, h, Bool.false_eq_true, ite_false,
          ite_true, List.nil_append, List.singleton_append]
  · have u : PolyRaw (fun p : (List Edge × List ℕ) × Edge => hasVertex p.1.2 p.2.1) :=
      (pair (fst.comp snd) (snd.comp fst)).comp raw_hasVertex
    have v : PolyRaw (fun p : (List Edge × List ℕ) × Edge => hasVertex p.1.2 p.2.2) :=
      (pair (fst.comp snd) (snd.comp snd)).comp raw_hasVertex
    exact ite (boolOp bne u v) (singleton snd) nil

private def crossInput (i : HamiltonianPathUndirectedInstance) (C : List ℕ) :
    PathwidthChordalGraphs.PathwidthChordalGraphsInstance :=
  (i.1, crossEdges i.2 C, i.1)

private theorem raw_crossInput :
    PolyRaw (fun d : Data => bitEncode (crossInput d.1 d.2.2.1)) := by
  have n : PolyRaw (fun d : Data => d.1.1) := fst.comp fst
  have ec : PolyRaw (fun d : Data => crossEdges d.1.2 d.2.2.1) :=
    (pair (fst.comp snd) (snd.comp (snd.comp fst))).comp raw_crossEdges
  have henc : PolyRaw (bitEncode (α := PathwidthChordalGraphs.PathwidthChordalGraphsInstance)) :=
    ⟨bitEncode (α := Bits), polyEncode, fun _ => rfl⟩
  exact (pair n (pair ec n)).comp henc

private theorem cross_adj (i : HamiltonianPathUndirectedInstance) (C : List ℕ)
    (u v : Fin i.1) :
    (PathwidthChordalGraphs.Graph (crossInput i C)).Adj u v ↔
      (Graph i).Adj u v ∧ (u.val ∈ C ↔ v.val ∉ C) := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ crossEdges i.2 C ∨
      (v.val, u.val) ∈ crossEdges i.2 C)) ↔
    (u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2)) ∧ _
  rw [← hasVertex_eq C u.val, ← hasVertex_eq C v.val]
  cases hu : hasVertex C u.val <;> cases hv : hasVertex C v.val <;>
    simp [crossEdges, List.mem_filter, hu, hv]

private theorem cross_dec_iff {i : HamiltonianPathUndirectedInstance} {C : List ℕ}
    (hw : HamiltonianPathUndirected.WellFormed i)
    (hc : (Graph i).IsClique {v | v.val ∈ C})
    (hi : (Graph i).IsIndepSet {v | v.val ∈ C}ᶜ) :
    PathwidthChordalBipartite.pathwidthChordalBipartiteDec (bitEncode (crossInput i C)) = true ↔
      IsStronglyChordal (Graph i) := by
  classical
  have hsub : (crossEdges i.2 C).Sublist i.2 := List.filter_sublist
  have hw' : (crossEdges i.2 C).Nodup ∧ ∀ e ∈ crossEdges i.2 C,
      e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ crossEdges i.2 C := by
    refine ⟨hw.2.1.sublist hsub, fun e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.2.2 e (hsub.subset he)
    exact ⟨h₁, h₂, h₃, fun hr => h₄ (hsub.subset hr)⟩
  have hb : (PathwidthChordalGraphs.Graph (crossInput i C)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val ∈ C then 1 else 0) ?_⟩
    intro u v huv
    have hside := ((cross_adj i C u v).mp huv).2
    by_cases hu : u.val ∈ C <;> by_cases hv : v.val ∈ C <;> simp_all
  have hp : PathwidthChordalGraphs.PathwidthChordalGraphsFeasible (crossInput i C) := by
    refine ⟨1, fun _ => Finset.univ, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v; exact ⟨0, Finset.mem_univ _⟩
    · intro u v _; exact ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
    · intros; exact Finset.mem_univ _
    · intro t
      change (Finset.univ : Finset (Fin i.1)).card ≤ i.1 + 1
      simp
  unfold PathwidthChordalBipartite.pathwidthChordalBipartiteDec
  rw [bitDecode_bitEncode]
  rw [decide_eq_true_iff, PathwidthChordalBipartite.WellFormed,
    stronglyChordal_iff_cross hc hi (cross_adj i C)]
  exact ⟨fun h => h.1.2.2.1, fun h => ⟨⟨hw', hb, h, hw.1⟩, hp⟩⟩

private def basicCheck (d : Data) : Bool :=
  validInput d.1 && pathOK d.1 d.2.1 && splitOK d.1.2 d.2.2.1 d.2.1

private theorem raw_basicCheck : PolyRaw basicCheck :=
  boolOp Bool.and (boolOp Bool.and (fst.comp raw_validInput)
    ((pair fst (snd.comp fst)).comp raw_pathOK))
    ((pair (fst.comp snd) (pair (snd.comp (snd.comp fst)) (snd.comp fst))).comp raw_splitOK)

private def readData (q : Bits × Bits) : Option Data :=
  bitDecode (delimit q.1 ++ q.2)

private theorem readData_iff {x w : Bits} {d : Data} :
    readData (x, w) = some d ↔ bitDecode x = some d.1 ∧ bitDecode w = some d.2 := by
  cases d
  change (bitDecode (delimit x ++ w) = some (_, _)) ↔ _
  rw [GraphColoring.Verification.Top.decode_delimit_append]
  cases bitDecode (α := HamiltonianPathUndirectedInstance) x <;>
    cases bitDecode (α := List ℕ × List ℕ × Bits) w <;> simp

private def check (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let d := readData q
  let y := d.elim [] fun a => bitEncode (crossInput a.1 a.2.2.1)
  let w := d.elim [] fun a => a.2.2.2
  d.elim false basicCheck && decide (w.length ≤ p.eval y.length) && R (y, w)

private theorem poly_check (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (check p R) := by
  let hN := polyCanonical_nat
  let hE := polyCanonical_list (polyCanonical_prod hN hN)
  let hB := polyCanonical_list polyCanonical_bool
  let hL := polyCanonical_list hN
  have hcan : PolyCanonical Data :=
    polyCanonical_prod (polyCanonical_prod hN hE)
      (polyCanonical_prod hL (polyCanonical_prod hL hB))
  let dN := polyDecodable_nat
  let dE := polyDecodable_list (polyDecodable_prod dN dN)
  let dB := polyDecodable_list polyDecodable_bool
  let dL := polyDecodable_list dN
  have hdec : PolyDecodable Data :=
    polyDecodable_prod (polyDecodable_prod dN dE)
      (polyDecodable_prod dL (polyDecodable_prod dL dB))
  have hc := raw_basicCheck.decodeElim hcan hdec false
  have hy := raw_crossInput.decodeElim hcan hdec []
  have hw := (snd.comp (snd.comp snd) : PolyRaw (fun d : Data => d.2.2.2)).decodeElim hcan hdec []
  have hbound := (polyPair (hy.comp (polySize p)) hw).comp polyLengthLe
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hc hbound)
    ((polyPair hy hw).comp hR)
  have hj : IsPolyTime (fun q : Bits × Bits => delimit q.1 ++ q.2) := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    refine polyFromRaw (polyAppend ((polyFirstFrame.comp hu).comp polyDelimit)
      (polyAfterFrame.comp hu)) ?_
    rintro ⟨x, w⟩
    simp [Function.comp_def, PolyRaw.encode_pair, unframeBits_encode]
  convert hj.comp h using 1
  funext q
  let d := readData q
  let y := d.elim [] fun a => bitEncode (crossInput a.1 a.2.2.1)
  let w := d.elim [] fun a => a.2.2.2
  have hlen : (List.replicate (p.eval y.length) false).length = p.eval y.length :=
    List.length_replicate
  exact congrArg (fun n => d.elim false basicCheck && decide (w.length ≤ n) && R (y, w))
    hlen.symm

private theorem path_count {i : HamiltonianPathUndirectedInstance} {p : List ℕ}
    (h : pathOK i p = true) : i.1 ≤ 2 * i.2.length + 1 := by
  obtain ⟨hl, hn, -, hc⟩ := path_info h
  let ends := i.2.flatMap fun e => [e.1, e.2]
  have hlen : ends.length = 2 * i.2.length := by
    simp [ends, List.length_flatMap, Nat.mul_comm]
  have hsub : p.tail ⊆ ends := by
    intro v hv
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hv
    have hj' : j + 1 < p.length := by rw [List.length_tail] at hj; omega
    have ha := List.isChain_iff_getElem.mp hc j hj'
    have hval : p[j + 1] = v := by rwa [List.getElem_tail] at he
    rw [hval] at ha
    simp only [near, Bool.and_eq_true, Bool.or_eq_true, edgeMem_eq] at ha
    rcases ha.2 with h | h
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  have := hn.tail.length_le_of_subset hsub
  rw [List.length_tail, hlen, hl] at this
  omega

open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private theorem decoded_size {x : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode x = some i) : i.1.size ≤ x.length + 1 ∧ i.2.length ≤ x.length := by
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
  have hn : i.1.size ≤ a.length + 1 := by
    change some (Computability.decodeNat a) = some i.1 at ha
    simpa only [← Option.some.inj ha] using size_decodeNat_le a
  have hm := sum_le_of_decode (fun _ : Edge => 1) (fun w e he => by
    obtain ⟨u, v, rfl, _, _⟩ := decoded_pair_parts he
    simp only [List.length_append, length_delimit]
    omega) hb
  have hsum (l : List Edge) : (l.map fun _ => (1 : ℕ)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [Nat.add_comm]
  rw [hsum] at hm
  simp only [List.length_append, length_delimit]
  exact ⟨by omega, by omega⟩

private noncomputable def crossBound : Polynomial ℕ :=
  Polynomial.C 12 * (Polynomial.X + 1) ^ 2

private theorem cross_size {x : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode x = some i) (hw : HamiltonianPathUndirected.WellFormed i) (C : List ℕ) :
    (bitEncode (crossInput i C)).length ≤ crossBound.eval x.length := by
  obtain ⟨hn, hm⟩ := decoded_size hx
  have hs : (crossEdges i.2 C).Sublist i.2 := List.filter_sublist
  have he := length_encode_list_le (crossEdges i.2 C) (3 * (x.length + 1) + 1)
    (fun e he => by
      have hv := hw.2.2 e (hs.subset he)
      have hu' := (Nat.size_le_size hv.1.le).trans hn
      have hv' := (Nat.size_le_size hv.2.1.le).trans hn
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega)
  have h := he.trans (Nat.mul_le_mul_right _ (hs.length_le.trans hm))
  change (delimit (bitEncode i.1) ++ (delimit (bitEncode (crossEdges i.2 C)) ++
    bitEncode i.1)).length ≤ _
  simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode,
    crossBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private theorem vertex_list_size {x : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode x = some i) {path : List ℕ} (hp : pathOK i path = true)
    {l : List ℕ} (hl : l.length ≤ i.1) (hv : ∀ u ∈ l, u < i.1) :
    (bitEncode l).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hm⟩ := decoded_size hx
  have hn' := path_count hp
  have hL : l.length ≤ 2 * x.length + 1 := by omega
  have he := length_encode_list_le l (x.length + 1) (fun u hu => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (hv u hu).le).trans hn)
  have h := he.trans (Nat.mul_le_mul_right _ hL)
  nlinarith

private noncomputable def certBound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 26 * (Polynomial.X + 1) ^ 2 + Polynomial.C 3 * p.comp crossBound

private theorem cert_size {x w : Bits} {i : HamiltonianPathUndirectedInstance}
    {path C : List ℕ} (hx : bitDecode x = some i) (hp : pathOK i path = true)
    (hw : HamiltonianPathUndirected.WellFormed i) (hCl : C.length ≤ i.1)
    (hCv : ∀ u ∈ C, u < i.1) (p : Polynomial ℕ)
    (hw' : w.length ≤ p.eval (bitEncode (crossInput i C)).length) :
    (bitEncode (path, C, w)).length ≤ (certBound p).eval x.length := by
  have hs := path_info hp
  have hpath := vertex_list_size hx hp hs.1.le hs.2.2.1
  have hC := vertex_list_size hx hp hCl hCv
  have hW := hw'.trans (MetaMathlibExt.TM2Composition.eval_mono p (cross_size hx hw C))
  change (delimit (bitEncode path) ++ (delimit (bitEncode C) ++ bitEncode w)).length ≤ _
  simp only [List.length_append, length_delimit, length_bitEncode_bits, certBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
  have hsq : 1 ≤ (x.length + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  omega

/-- **HAMILTONIAN PATH on strongly chordal split graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem stronglyChordalSplitHamiltonianPath_mem_NP :
    stronglyChordalSplitHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, R, hR, hspec⟩ := PathwidthChordalBipartite.pathwidthChordalBipartite_mem_NP
  refine ⟨certBound p, check p R, poly_check p hR, fun x => ?_⟩
  constructor
  · intro hx
    cases hdec : bitDecode (α := HamiltonianPathUndirectedInstance) x with
    | none => simp [stronglyChordalSplitHamiltonianPathDec, hdec] at hx
    | some i =>
      have h : WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
        simpa [stronglyChordalSplitHamiltonianPathDec, hdec] using hx
      obtain ⟨⟨hw, ⟨C, hc, hi⟩, hstrong⟩, ⟨path, hnd, hlen, hfull, hchain⟩⟩ := h
      let vs := path.map Fin.val
      let cs := C.toList.map Fin.val
      have hC (u : Fin i.1) : u.val ∈ cs ↔ u ∈ C := by
        simp only [cs, List.mem_map, Finset.mem_toList, Fin.val_inj]
        aesop
      have hp : pathOK i vs = true :=
        pathOK_iff.mpr ⟨hlen, hnd, List.isChain_iff_getElem.mpr hchain⟩
      have hm (u : Fin i.1) : u.val ∈ vs := List.mem_map_of_mem (hfull u)
      have hc' : (Graph i).IsClique {v | v.val ∈ cs} := fun u hu v hv =>
        hc ((hC u).mp hu) ((hC v).mp hv)
      have hi' : (Graph i).IsIndepSet {v | v.val ∈ cs}ᶜ := fun u hu v hv =>
        hi (by simpa [hC u] using hu) (by simpa [hC v] using hv)
      have hY := (cross_dec_iff hw hc' hi').mpr hstrong
      obtain ⟨w, hw', haccept⟩ := (hspec _).mp hY
      have hdata : readData (x, bitEncode (vs, cs, w)) = some (i, vs, cs, w) :=
        readData_iff.mpr ⟨hdec, bitDecode_bitEncode _⟩
      have hsplit := (splitOK_iff (path_info hp).2.2.1 hm).mpr ⟨hc', hi'⟩
      refine ⟨bitEncode (vs, cs, w), cert_size hdec hp hw ?_ ?_ p hw', ?_⟩
      · simpa [cs] using (Finset.card_le_univ C)
      · intro u hu
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
        exact v.isLt
      · simp [check, hdata, basicCheck, (validInput_eq i).mpr hw, hp, hsplit, hw', haccept]
  · rintro ⟨w, -, h⟩
    cases hd : readData (x, w) with
    | none => simp [check, hd] at h
    | some d =>
      obtain ⟨i, path, cs, sub⟩ := d
      obtain ⟨hx, _⟩ := readData_iff.mp hd
      simp only [check, hd, Option.elim_some, basicCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hw, hp⟩, hs⟩, hbound⟩, hR'⟩ := h
      have hw' := (validInput_eq i).mp hw
      obtain ⟨hf, hmem⟩ := path_of_check hp
      obtain ⟨hc, hi⟩ := (splitOK_iff (path_info hp).2.2.1 hmem).mp hs
      have hstrong := (cross_dec_iff hw' hc hi).mp ((hspec _).mpr ⟨sub, hbound, hR'⟩)
      let C := Finset.univ.filter fun v : Fin i.1 => v.val ∈ cs
      have hC : (↑C : Set (Fin i.1)) = {v | v.val ∈ cs} := by ext v; simp [C]
      have hsplit : DominatingSetSplitGraphs.IsSplitGraph (Graph i) := by
        refine ⟨C, hC ▸ hc, ?_⟩
        simpa [Finset.coe_compl, hC] using hi
      simp [stronglyChordalSplitHamiltonianPathDec, hx, WellFormed, hw', hsplit, hstrong, hf]

end Certificate

end MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath
