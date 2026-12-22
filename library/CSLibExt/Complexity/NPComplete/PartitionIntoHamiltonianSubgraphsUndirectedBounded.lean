/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.OfFn

/-!
# SAT reduces to bounded partition into undirected Hamiltonian subgraphs

Use the directed HAMPATH instances produced by `reduceHam`. Close the path by an arc from
its sink to its source and split each vertex into an entry, a middle vertex and an exit.
The middle vertex forces traversal of the three vertices in order, up to reversing the tour.
The bound is one, including when the directed path has just one vertex: its split graph is a
triangle. The construction only emits internal edges at tails of arcs; a missing tail would
leave an isolated middle vertex, and cannot occur on a closed spanning walk.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

open Cslib.Complexity Cslib.Complexity.Karp Equiv.Perm
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

private abbrev Edge := ℕ × ℕ

-- The first two passes use the tail twice, the last connects the exit to the next entry.
private def wire (a b : ℕ) (cross : Bool) (e : Edge) : Edge :=
  (3 * e.1 + a, 3 * (if cross then e.2 else e.1) + b)

private def edges (es : List Edge) : List Edge :=
  (es.map (wire 0 1 false)).dedup ++ (es.map (wire 1 2 false)).dedup ++
    (es.map (wire 2 0 true)).dedup

private def splitGraph (n : ℕ) (es : List Edge) :
    PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance := (3 * n, edges es, 1)

private theorem mem_edges {es : List Edge} {x y : ℕ} :
    (x, y) ∈ edges es ↔ ∃ u v, (u, v) ∈ es ∧
      ((x = 3 * u ∧ y = 3 * u + 1) ∨ (x = 3 * u + 1 ∧ y = 3 * u + 2) ∨
        (x = 3 * u + 2 ∧ y = 3 * v)) := by
  simp only [edges, List.mem_append, List.mem_dedup, List.mem_map, Prod.exists, wire,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Prod.mk.injEq]
  grind

private theorem phase {es : List Edge} {x y : ℕ} (h : (x, y) ∈ edges es) :
    (x % 3 = 0 ∧ y % 3 = 1) ∨ (x % 3 = 1 ∧ y % 3 = 2) ∨ (x % 3 = 2 ∧ y % 3 = 0) := by
  obtain ⟨u, v, -, h⟩ := mem_edges.mp h
  omega

private theorem edges_nodup (es : List Edge) : (edges es).Nodup := by
  simp only [edges, List.nodup_append, List.nodup_dedup, List.mem_append, List.mem_dedup,
    List.mem_map, wire, ne_eq]
  constructor
  · refine ⟨trivial, trivial, ?_⟩
    rintro _ ⟨e, -, rfl⟩ _ ⟨f, -, rfl⟩ h
    have := congrArg Prod.fst h
    dsimp at this
    omega
  · refine ⟨trivial, ?_⟩
    rintro _ (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) _ ⟨f, -, rfl⟩ h <;>
      have := congrArg Prod.fst h <;> dsimp at this <;> omega

private theorem split_wf {n : ℕ} {es : List Edge}
    (h : ∀ u v, (u, v) ∈ es → u < n ∧ v < n) : WellFormed (splitGraph n es) := by
  refine ⟨⟨edges_nodup es, ?_⟩, Nat.zero_lt_one⟩
  rintro ⟨x, y⟩ he
  change (x, y) ∈ edges es at he
  change x < 3 * n ∧ y < 3 * n ∧ x ≠ y ∧ (y, x) ∉ edges es
  have hp := phase he
  obtain ⟨u, v, huv, hw⟩ := mem_edges.mp he
  obtain ⟨hu, hv⟩ := h u v huv
  refine ⟨by omega, by omega, by omega, fun hy => ?_⟩
  have := phase hy
  omega

/-! ### From a directed path to a single cycle -/

private def nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)⟩

private theorem nextIndex_val {n : ℕ} (i : Fin n) :
    (nextIndex i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  dsimp only [nextIndex]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

private theorem tour_feasible {n : ℕ} {es : List Edge} (hn : 0 < n)
    (q : Fin (3 * n) → Fin (3 * n)) (hq : Function.Injective q)
    (hadj : ∀ i, ((q i).val, (q (nextIndex i)).val) ∈ edges es) :
    PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible (splitGraph n es) := by
  let l := List.ofFn q
  have hl : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [l, List.getElem_ofFn] at hij
    have h := congrArg Fin.val (hq hij)
    exact Fin.ext h
  have hcyc := List.isCycle_formPerm hl (by simp only [l, List.length_ofFn]; omega)
  have step (i : Fin (3 * n)) : l.formPerm (q i) = q (nextIndex i) := by
    have h := List.formPerm_apply_getElem l hl i.val (by simp [l])
    simpa [l, nextIndex] using h
  have arc (x : Fin (3 * n)) : (x.val, (l.formPerm x).val) ∈ edges es := by
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hq x
    rw [step]
    exact hadj i
  change ∃ σ : Equiv.Perm (Fin (3 * n)),
    (∀ x, (edgeGraph (3 * n) (edges es)).Adj x (σ x) ∧ σ (σ x) ≠ x) ∧
      σ.cycleFactorsFinset.card ≤ 1
  refine ⟨l.formPerm, ?_, by simp [hcyc.cycleFactorsFinset_eq_singleton]⟩
  intro x
  have hp := phase (arc x)
  constructor
  · apply (SimpleGraph.fromRel_adj _ _ _).2
    exact ⟨fun h => by have := congrArg Fin.val h; omega, Or.inl (arc x)⟩
  · intro h
    have hp' := phase (arc (l.formPerm x))
    rw [h] at hp'
    omega

private theorem expand_tour {n : ℕ} {es : List Edge} (hn : 0 < n)
    (f : Fin n → ℕ) (hf : Function.Injective f) (hb : ∀ i, f i < n)
    (he : ∀ i, (f i, f (nextIndex i)) ∈ es) :
    PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible (splitGraph n es) := by
  let pos (i : Fin (3 * n)) : Fin n := ⟨i.val / 3, by omega⟩
  let q (i : Fin (3 * n)) : Fin (3 * n) := ⟨3 * f (pos i) + i.val % 3, by
    have := hb (pos i)
    omega⟩
  refine tour_feasible hn q ?_ ?_
  · intro i j h
    have hval := congrArg Fin.val h
    change 3 * f (pos i) + i.val % 3 = 3 * f (pos j) + j.val % 3 at hval
    have hpos := congrArg Fin.val (hf (show f (pos i) = f (pos j) by omega))
    change i.val / 3 = j.val / 3 at hpos
    exact Fin.ext (by omega)
  · intro i
    refine mem_edges.mpr ⟨_, _, he (pos i), ?_⟩
    have hv := nextIndex_val i
    have hw := nextIndex_val (pos i)
    change (nextIndex (pos i)).val = if i.val / 3 + 1 < n then i.val / 3 + 1 else 0 at hw
    by_cases h : i.val % 3 = 2
    · have e : pos (nextIndex i) = nextIndex (pos i) := by
        apply Fin.ext
        change (nextIndex i).val / 3 = _
        split at hv <;> split at hw <;> omega
      right; right
      dsimp only [q]
      rw [e]
      split at hv <;> omega
    · have e : pos (nextIndex i) = pos i := by
        apply Fin.ext
        change (nextIndex i).val / 3 = i.val / 3
        split at hv <;> omega
      dsimp only [q]
      rw [e]
      split at hv <;> omega

private theorem forward {n s t : ℕ} {es : List Edge} {p : List ℕ} (hn : 0 < n)
    (hp : IsHamPath n es s t p) :
    PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible
      (splitGraph n ((t, s) :: es)) := by
  obtain ⟨hd, hl, hb, hs, ht, hc⟩ := hp
  subst n
  refine expand_tour hn p.get (List.nodup_iff_injective_get.mp hd)
    (fun i => hb _ (List.get_mem _ _)) ?_
  intro i
  simp only [List.get_eq_getElem, List.mem_cons]
  by_cases h : i.val + 1 < p.length
  · right
    have e : nextIndex i = ⟨i.val + 1, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [e]
    exact (List.isChain_iff_getElem.mp hc i.val h).1
  · left
    have hi : i.val = p.length - 1 := by omega
    have hj : (nextIndex i).val = 0 := by rw [nextIndex_val, ite_eq_right h]
    rw [List.head?_eq_some_head (by grind), List.head_eq_getElem] at hs
    rw [List.getLast?_eq_some_getLast (by grind), List.getLast_eq_getElem] at ht
    simp only [Option.some.injEq] at hs ht
    exact Prod.ext (by simpa only [hi] using ht) (by simpa only [hj] using hs)

/-! ### Reading the directed path back -/

private def entry {n : ℕ} (u : Fin n) : Fin (3 * n) := ⟨3 * u.val, by omega⟩
private def middle {n : ℕ} (u : Fin n) : Fin (3 * n) := ⟨3 * u.val + 1, by omega⟩
private def outV {n : ℕ} (u : Fin n) : Fin (3 * n) := ⟨3 * u.val + 2, by omega⟩

private def Tour {n : ℕ} (es : List Edge) (σ : Equiv.Perm (Fin (3 * n))) : Prop :=
  ∀ x, (edgeGraph (3 * n) (edges es)).Adj x (σ x) ∧ σ (σ x) ≠ x

private theorem reverse_tour {n : ℕ} {es : List Edge} {σ : Equiv.Perm (Fin (3 * n))}
    (h : Tour es σ) : Tour es σ⁻¹ := by
  intro x
  refine ⟨by simpa using (h (σ⁻¹ x)).1.symm, ?_⟩
  intro e
  apply (h x).2
  simpa using (congrArg σ (congrArg σ e)).symm

private theorem middle_neighbor {n : ℕ} {es : List Edge} {u : Fin n} {x : Fin (3 * n)}
    (h : (edgeGraph (3 * n) (edges es)).Adj (middle u) x) : x = entry u ∨ x = outV u := by
  rw [edgeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ha | ha <;> obtain ⟨i, j, -, hw⟩ := mem_edges.mp ha <;>
    simp only [Fin.ext_iff, entry, outV, middle] at hw ⊢ <;> omega

-- The predecessor and successor of a middle vertex are distinct, hence exhaust its two neighbors.
private theorem direction {n : ℕ} {es : List Edge} {σ : Equiv.Perm (Fin (3 * n))}
    (h : Tour es σ) (u : Fin n) :
    (σ (entry u) = middle u ∧ σ (middle u) = outV u) ∨
    (σ (outV u) = middle u ∧ σ (middle u) = entry u) := by
  have h₁ := middle_neighbor (h (middle u)).1
  have h₂ := middle_neighbor (reverse_tour h (middle u)).1
  have h₃ := (h (middle u)).2
  have h₄ : σ (σ⁻¹ (middle u)) = middle u := by simp
  grind

-- After an exit-to-entry edge the next triple cannot be traversed backwards: its entry
-- already has a predecessor. Thus one choice of orientation at the source suffices.
private theorem advance {n : ℕ} {es : List Edge} {σ : Equiv.Perm (Fin (3 * n))}
    (h : Tour es σ) (u : Fin n) (hu : σ (entry u) = middle u) :
    ∃ v : Fin n, (u.val, v.val) ∈ es ∧ σ (σ (σ (entry u))) = entry v ∧
      σ (entry v) = middle v := by
  have ho : σ (middle u) = outV u := by
    rcases direction h u with h₁ | h₁
    · exact h₁.2
    · exact ((h (entry u)).2 (by rw [hu, h₁.2])).elim
  have hn : σ (outV u) ≠ middle u := by simpa only [ho] using (h (middle u)).2
  have ha := (h (outV u)).1
  rw [edgeGraph, SimpleGraph.fromRel_adj] at ha
  have hex : ∃ v : Fin n, (u.val, v.val) ∈ es ∧ σ (outV u) = entry v := by
    rcases ha.2 with he | he
    · obtain ⟨a, b, hab, hw⟩ := mem_edges.mp he
      change (3 * u.val + 2 = _ ∧ _) ∨ _ at hw
      have hu' : a = u.val := by dsimp only [outV] at hw; omega
      have hb : (σ (outV u)).val = 3 * b := by dsimp only [outV] at hw ⊢; omega
      exact ⟨⟨b, by omega⟩, hu' ▸ hab, Fin.ext hb⟩
    · obtain ⟨a, b, -, hw⟩ := mem_edges.mp he
      apply (hn _).elim
      apply Fin.ext
      dsimp only [outV, middle] at hw ⊢
      omega
  obtain ⟨v, hv, he⟩ := hex
  refine ⟨v, hv, by rw [hu, ho, he], ?_⟩
  rcases direction h v with hf | hr
  · exact hf.1
  · have := σ.injective (he.trans hr.2.symm)
    simp only [Fin.ext_iff, outV, middle] at this
    omega

private theorem read_path {n s t : ℕ} {es : List Edge} (hs : s < n) (ht : t < n)
    (sink : ∀ v, (t, v) ∉ es) {σ : Equiv.Perm (Fin (3 * n))}
    (h : Tour ((t, s) :: es) σ) (hc : σ.IsCycle)
    (start : σ (entry ⟨s, hs⟩) = middle ⟨s, hs⟩) : ∃ p, IsHamPath n es s t p := by
  -- Every third vertex is an entry. They are distinct up to the first return, so we visit
  -- the sink, and its sole outgoing arc to the source forces it to appear last.
  let z := entry (n := n) ⟨s, hs⟩
  let walk (i : ℕ) := (σ ^ (3 * i)) z
  have hon : σ.IsCycleOn (↑(Finset.univ : Finset (Fin (3 * n)))) := by
    have he : {x | σ x ≠ x} = (↑(Finset.univ : Finset (Fin (3 * n))) : Set _) := by
      ext x
      simp [(h x).1.ne.symm]
    rw [← he]
    exact hc.isCycleOn
  have inj {i j : ℕ} (hi : i < n) (hj : j < n) (e : walk i = walk j) : i = j := by
    have hpow := hon.injOn_pow_apply (Finset.mem_univ z) (x₁ := 3 * i) (x₂ := 3 * j)
    have hh := hpow (by simp; omega) (by simp; omega) e
    omega
  have step (i : ℕ) : walk (i + 1) = σ (σ (σ (walk i))) := by
    dsimp only [walk]
    rw [show 3 * (i + 1) = 1 + (1 + (1 + 3 * i)) by omega]
    simp [pow_add]
  have run (i : ℕ) : ∃ u : Fin n, walk i = entry u ∧ σ (entry u) = middle u := by
    induction i with
    | zero => exact ⟨⟨s, hs⟩, by simp [walk, z], start⟩
    | succ i ih =>
      obtain ⟨u, hu, hu'⟩ := ih
      obtain ⟨v, -, hv, hv'⟩ := advance h u hu'
      exact ⟨v, by rw [step, hu, hv], hv'⟩
  choose f hf hg using run
  have arc (i : ℕ) : ((f i).val, (f (i + 1)).val) ∈ (t, s) :: es := by
    obtain ⟨v, hv, e, -⟩ := advance h (f i) (hg i)
    have he := hf (i + 1)
    rw [step, hf, e] at he
    have he' : v = f (i + 1) := by simpa [entry, Fin.ext_iff] using he
    rwa [← he']
  have uniq {i j : ℕ} (hi : i < n) (hj : j < n) (e : (f i).val = (f j).val) : i = j :=
    inj hi hj (by rw [hf, hf, Fin.ext e])
  have hzero : (f 0).val = s := by
    have he := hf 0
    simpa [walk, z, entry, Fin.ext_iff] using he.symm
  let g (i : Fin n) := f i.val
  have hg' : Function.Injective g := fun i j e =>
    Fin.ext (uniq i.isLt j.isLt (congrArg Fin.val e))
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hg' ⟨t, ht⟩
  have hkt : (f k.val).val = t := congrArg Fin.val hk
  have last : (f (n - 1)).val = t := by
    have ha := arc k.val
    rw [hkt, List.mem_cons] at ha
    have hks := congrArg Prod.snd (ha.resolve_right (sink _))
    change (f (k.val + 1)).val = s at hks
    have : k.val = n - 1 := by
      by_contra he
      have := uniq (i := k.val + 1) (by omega) (show 0 < n by omega) (hks.trans hzero.symm)
      omega
    rwa [← this]
  let p := List.ofFn fun i : Fin n => (f i.val).val
  have hne : p ≠ [] := by simp [p]; omega
  refine ⟨p, ?_, List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [p, List.getElem_ofFn] at hij
    exact Fin.ext (uniq (by simpa [p] using i.isLt) (by simpa [p] using j.isLt) hij)
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (f i.val).isLt
  · rw [List.head?_eq_some_head hne, List.head_eq_getElem]
    simp [p, hzero]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp [p, last]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [p, List.length_ofFn, List.getElem_ofFn] at hi ⊢
    refine ⟨(List.mem_cons.mp (arc i)).resolve_left ?_, (f i).isLt, (f (i + 1)).isLt⟩
    intro he
    have he' : (f (i + 1)).val = s := congrArg Prod.snd he
    have := uniq hi (by omega : 0 < n) (he'.trans hzero.symm)
    omega

private theorem backward {n s t : ℕ} {es : List Edge} (hs : s < n) (ht : t < n)
    (sink : ∀ v, (t, v) ∉ es)
    (hf : PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible
      (splitGraph n ((t, s) :: es))) : ∃ p, IsHamPath n es s t p := by
  change ∃ σ : Equiv.Perm (Fin (3 * n)), Tour ((t, s) :: es) σ ∧
    σ.cycleFactorsFinset.card ≤ 1 at hf
  obtain ⟨σ, hσ, hcard⟩ := hf
  let u : Fin n := ⟨s, hs⟩
  have hn : σ.cycleFactorsFinset.Nonempty :=
    ⟨_, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hσ (entry u)).1.ne.symm)⟩
  obtain ⟨τ, he⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hn))
  have hc := (cycleFactorsFinset_eq_singleton_iff.mp he).1
  rcases direction hσ u with hu | hu
  · exact read_path hs ht sink hσ hc hu.1
  · exact read_path hs ht sink (reverse_tour hσ) hc.inv
      (by change σ⁻¹ (entry u) = middle u; rw [← hu.2]; simp)

/-! ### Polynomial-time production of each of the three edge lists

In the intermediate stream, an arc `(u,v)` is a frame containing a framed unary `u` and
an unframed unary `v`. One pass emits one kind of wire, retaining only the last occurrence
of each output edge. Three nested frames around the unread input pay for the output length,
so the bounded iteration theorem applies even on malformed loop states.
-/

open Computability Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Bits := List Bool
private def ones (n : ℕ) : Bits := List.replicate n true
private def payload (e : Edge) : Bits := delimit (ones e.1) ++ ones e.2
private def stream (es : List Edge) := ((es.map payload).map delimit).flatten
private def readEdge (x : Bits) : Edge := ((firstFrame x).length, (afterFrame x).length)

private theorem read_payload (e : Edge) : readEdge (payload e) = e := by
  simp [readEdge, payload, ones]

private theorem unframe (x : Bits) : firstFrame (delimit x) = x := by
  simpa only [List.append_nil] using firstFrame_delimit x []

private theorem polyIndex {f : Bits → Bits} (hf : IsPolyTime f) (a : ℕ) :
    IsPolyTime fun x => encodeNat (3 * (f x).length + a) := by
  have h := (polyAppend (polyAppend hf (polyAppend hf hf)) (polyConst (ones a))).comp
    (polyFramedLength.comp polyFirstFrame)
  convert h using 2 with x
  simp [ones, unframe, Nat.add_assoc, show ∀ m : ℕ, 3 * m = m + (m + m) by intro m; omega]

section Pass

variable (a b : ℕ) (cross : Bool)

private def readWire (x : Bits) := wire a b cross (readEdge x)

private theorem polyLeft {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (readWire a b cross (f x)).1 :=
  polyIndex (hf.comp polyFirstFrame) a

private theorem polyRight {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (readWire a b cross (f x)).2 := by
  cases cross
  · exact polyIndex (hf.comp polyFirstFrame) b
  · exact polyIndex (hf.comp polyAfterFrame) b

private def sameWire (x y : Bits) := decide (readWire a b cross x = readWire a b cross y)

private theorem polySameWire :
    IsPolyTime fun x => sameWire a b cross (firstFrame x) (afterFrame x) := by
  have h := IsPolyTime.combine Bool.and
    (polyNatEq (polyLeft a b cross polyFirstFrame) (polyLeft a b cross polyAfterFrame))
    (polyNatEq (polyRight a b cross polyFirstFrame) (polyRight a b cross polyAfterFrame))
  convert h using 2 with x
  simp [sameWire, Prod.ext_iff]

private theorem seen (e : Edge) (es : List Edge) :
    anyF (sameWire a b cross) (payload e) (stream es) = true ↔
      wire a b cross e ∈ es.map (wire a b cross) := by
  simp only [anyF, stream, undelimitBlocks_flatten_delimit, List.any_eq_true, sameWire,
    decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨x, ⟨f, hf, rfl⟩, he⟩
    exact ⟨f, hf, by simpa [readWire, read_payload] using he.symm⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨_, ⟨f, hf, rfl⟩, by simp [readWire, read_payload, he]⟩

private def state (xs acc : Bits) := delimit (delimit (delimit xs)) ++ acc
private def unread (s : Bits) := firstFrame (firstFrame (firstFrame s))

private def emit (x xs : Bits) : Bits :=
  if anyF (sameWire a b cross) x xs then [] else delimit (bitEncode (readWire a b cross x))

private def passStep (s : Bits) : Bits :=
  let xs := unread s
  let acc := afterFrame s
  if xs.isEmpty then state [] acc else
    state (afterFrame xs) (acc ++ emit a b cross (firstFrame xs) (afterFrame xs))

private theorem polyState {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => state (f x) (g x) :=
  polyPack ((hf.comp polyDelimit).comp polyDelimit) hg

private theorem polyStep : IsPolyTime (passStep a b cross) := by
  have hu : IsPolyTime unread := polyFirstFrame.comp (polyFirstFrame.comp polyFirstFrame)
  have hx := hu.comp polyFirstFrame
  have hr := hu.comp polyAfterFrame
  have he : IsPolyTime fun s => emit a b cross (firstFrame (unread s)) (afterFrame (unread s)) :=
    polyIte (polyAnyF (P := sameWire a b cross) (polySameWire a b cross) hx hr) (polyConst [])
      ((polyPack (polyLeft a b cross hx) (polyRight a b cross hx)).comp polyDelimit)
  exact polyIte (hu.comp polyIsEmpty) (polyState (polyConst []) polyAfterFrame)
    (polyState hr (polyAppend polyAfterFrame he))

private theorem length_emit (x xs : Bits) :
    (emit a b cross x xs).length ≤ 16 * x.length + (4 * a + 2 * b + 3) := by
  unfold emit
  split
  · simp
  let e := readWire a b cross x
  change (delimit (delimit (encodeNat e.1) ++ encodeNat e.2)).length ≤ _
  rw [length_delimit, List.length_append, length_delimit]
  have h₁ := EmitSS.encodeNat_length_le e.1
  have h₂ := EmitSS.encodeNat_length_le e.2
  have h₃ := length_frames x
  dsimp only [e, readWire, wire, readEdge] at h₁ h₂ ⊢
  cases cross <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₂ ⊢ <;> omega

private theorem length_step (s : Bits) :
    (passStep a b cross s).length ≤ s.length + (4 * a + 2 * b + 10) := by
  have h₁ := length_frames s
  have h₂ := length_frames (firstFrame s)
  have h₃ := length_frames (firstFrame (firstFrame s))
  have hu : 8 * (unread s).length + (afterFrame s).length ≤ s.length := by
    unfold unread
    omega
  have h₄ := length_frames (unread s)
  have h₅ := length_emit a b cross (firstFrame (unread s)) (afterFrame (unread s))
  simp only [passStep, state]
  split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega

private theorem step_nil (acc : Bits) : passStep a b cross (state [] acc) = state [] acc := by
  simp [passStep, unread, state, unframe]

private theorem step_cons (e : Edge) (es : List Edge) (acc : Bits) :
    passStep a b cross (state (stream (e :: es)) acc) =
      state (stream es) (acc ++ if wire a b cross e ∈ es.map (wire a b cross) then []
        else delimit (bitEncode (wire a b cross e))) := by
  have hs : stream (e :: es) = delimit (payload e) ++ stream es := rfl
  have hn : (stream (e :: es)).isEmpty = false := by
    rw [hs]
    cases payload e <;> rfl
  simp only [passStep, unread, state, firstFrame_delimit, afterFrame_delimit, unframe, hn,
    Bool.false_eq_true, ↓reduceIte]
  simp only [hs, firstFrame_delimit, afterFrame_delimit, emit, seen, readWire, read_payload]

private theorem iterate_pass (es : List Edge) (acc : Bits) (k : ℕ) (hk : es.length ≤ k) :
    (passStep a b cross)^[k] (state (stream es) acc) =
      state [] (acc ++ bitEncode (es.map (wire a b cross)).dedup) := by
  induction es generalizing k acc with
  | nil =>
    change (passStep a b cross)^[k] (state [] acc) = state [] (acc ++ [])
    rw [List.append_nil]
    exact Function.iterate_fixed (step_nil a b cross acc) k
  | cons e es ih =>
    simp only [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, step_cons, ih _ k (by omega), List.map_cons]
      by_cases h : wire a b cross e ∈ es.map (wire a b cross)
      · rw [List.dedup_cons_of_mem h, ite_eq_left h, List.append_nil]
      · rw [List.dedup_cons_of_notMem h, ite_eq_right h, bitEncode_cons, List.append_assoc]

private def pass (xs : Bits) :=
  afterFrame ((passStep a b cross)^[(bitEncode (state xs [])).length + 1] (state xs []))

private theorem polyPass {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => pass a b cross (f x) := by
  have hi := IsPolyTime.iterate (polyStep a b cross) (3 * (4 * a + 2 * b + 10)) fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step a b cross s
    omega
  exact ((polyState hf (polyConst [])).comp hi).comp polyAfterFrame

private theorem pass_stream (es : List Edge) :
    pass a b cross (stream es) = bitEncode (es.map (wire a b cross)).dedup := by
  have hs : es.length ≤ (stream es).length := by
    simpa only [List.length_map, stream] using length_le_length_flatten_delimit (es.map payload)
  unfold pass
  rw [iterate_pass]
  · simp [state]
  · rw [length_bitEncode_bits]
    simp only [state, length_delimit, List.length_append, List.length_nil]
    omega

end Pass

/-! ### Reading the unary PATH encoding and assembling the instance -/

-- States 0, 1 and 2 read s, t and n. States 3 and 4 alternate over the endpoints.
private def parseStep : Fin 5 → Bool → Fin 5 × Bits
  | 0, true => (0, [true, true])
  | 1, true => (1, [true, true])
  | 2, true => (2, [true, true])
  | 3, true => (3, [true, true, true, true])
  | 4, true => (4, [true, true])
  | 0, false => (1, [false])
  | 1, false => (2, [false])
  | 2, false => (3, [false])
  | 3, false => (4, [true, false])
  | 4, false => (3, [false])

private def parse (q : Fin 5) := scan parseStep (fun _ => []) q

private theorem parse_header (q : Fin 5) (h : q.val < 3) (n : ℕ) (r : Bits) :
    parse q (ones n ++ false :: r) = delimit (ones n) ++ parse (q + 1) r := by
  induction n with
  | zero => fin_cases q <;> first | rfl | simp at h
  | succ n ih =>
    rw [show ones (n + 1) = true :: ones n from List.replicate_succ ..]
    have he : parseStep q true = (q, [true, true]) := by
      fin_cases q <;> first | rfl | simp at h
    unfold parse at ih ⊢
    simp only [List.cons_append, scan, he, ih, delimit, List.nil_append]

private theorem parse_edge (u v : ℕ) (r : Bits) :
    parse 3 (ones u ++ false :: (ones v ++ false :: r)) =
      delimit (payload (u, v)) ++ parse 3 r := by
  have h (v : ℕ) : parse 4 (ones v ++ false :: r) = delimit (ones v) ++ parse 3 r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [show ones (v + 1) = true :: ones v from List.replicate_succ ..]
      change true :: true :: parse 4 (ones v ++ false :: r) = _
      rw [ih]
      rfl
  induction u with
  | zero =>
    change true :: false :: parse 4 (ones v ++ false :: r) = _
    rw [h]
    rfl
  | succ u ih =>
    rw [show ones (u + 1) = true :: ones u from List.replicate_succ ..]
    change true :: true :: true :: true :: parse 3 (ones u ++ false :: (ones v ++ false :: r)) = _
    rw [ih]
    simp [payload, ones, List.replicate_succ, delimit]

private theorem parse_path (s t n : ℕ) (es : List Edge) :
    parse 0 (Path.encodeP s t n es) =
      delimit (ones s) ++ (delimit (ones t) ++ (delimit (ones n) ++ stream es)) := by
  let raw (e : Edge) := ones e.1 ++ false :: (ones e.2 ++ [false])
  have h : parse 3 (es.flatMap raw) = stream es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons]
      unfold raw
      rw [List.append_assoc, List.cons_append, List.append_assoc, List.singleton_append,
        parse_edge, ih]
      rfl
  change parse 0 (ones s ++ false :: (ones t ++ false :: (ones n ++ false :: es.flatMap raw))) = _
  rw [parse_header 0 (by decide), show (0 + 1 : Fin 5) = 1 by decide,
    parse_header 1 (by decide), show (1 + 1 : Fin 5) = 2 by decide,
    parse_header 2 (by decide), show (2 + 1 : Fin 5) = 3 by decide, h]

private def closeStream (x : Bits) :=
  let p := parse 0 x
  delimit (delimit (firstFrame (afterFrame p)) ++ firstFrame p) ++
    afterFrame (afterFrame (afterFrame p))

private def translate (x : Bits) : Bits :=
  let size := firstFrame (afterFrame (afterFrame (parse 0 x)))
  let xs := closeStream x
  let ys := pass 0 1 false xs ++ pass 1 2 false xs ++ pass 2 0 true xs
  delimit (encodeNat (3 * size.length + 0)) ++ (delimit ys ++ encodeNat 1)

private theorem polyTranslate : IsPolyTime translate := by
  have hp : IsPolyTime (parse 0) := polyScan _ _ _
  have ht := hp.comp polyAfterFrame
  have hn := ht.comp polyAfterFrame
  have hx : IsPolyTime closeStream := polyPack
    (polyPack (ht.comp polyFirstFrame) (hp.comp polyFirstFrame)) (hn.comp polyAfterFrame)
  exact polyPack (polyIndex (hn.comp polyFirstFrame) 0)
    (polyPack (polyAppend (polyAppend (polyPass 0 1 false hx) (polyPass 1 2 false hx))
      (polyPass 2 0 true hx)) (polyConst (encodeNat 1)))

private theorem translate_path (s t n : ℕ) (es : List Edge) :
    translate (Path.encodeP s t n es) = bitEncode (splitGraph n ((t, s) :: es)) := by
  have h : closeStream (Path.encodeP s t n es) = stream ((t, s) :: es) := by
    simp only [closeStream, parse_path, firstFrame_delimit, afterFrame_delimit]
    rfl
  simp only [translate, parse_path, firstFrame_delimit, afterFrame_delimit, h, pass_stream,
    Nat.add_zero, show (ones n).length = n from List.length_replicate]
  have enc (m : ℕ) (l : List Edge) (k : ℕ) : bitEncode (m, l, k) =
      delimit (encodeNat m) ++ (delimit (bitEncode l) ++ encodeNat k) := rfl
  rw [splitGraph, enc]
  simp only [edges, bitEncode_eq_flatMap, List.flatMap_append]

/-! ### Correctness on the full image of the SAT reduction -/

private theorem translate_correct {s t n : ℕ} {es : List Edge} (hs : s < n) (ht : t < n)
    (ha : ∀ u v, (u, v) ∈ es → u < t ∧ v < n) :
    hamPathDec (Path.encodeP s t n es) =
      partitionIntoHamiltonianSubgraphsUndirectedBoundedDec
        (translate (Path.encodeP s t n es)) := by
  rw [translate_path, Bool.eq_iff_iff, hamPathDec_encodeP]
  have hw : WellFormed (splitGraph n ((t, s) :: es)) := by
    apply split_wf
    intro u v h
    rcases List.mem_cons.mp h with he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨ht, hs⟩
    · exact ⟨(ha _ _ he).1.trans ht, (ha _ _ he).2⟩
  simp only [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  exact ⟨fun ⟨_, hp⟩ => forward (by omega) hp,
    backward hs ht (fun v he => (Nat.lt_irrefl t) (ha t v he).1)⟩

private theorem diamond_bounds (φ : Cslib.CookLevin.CNF) (u v : ℕ)
    (he : (u, v) ∈ hamEdges φ) :
    u < hpT φ.length (hamVars φ).length ∧ v < hpT φ.length (hamVars φ).length + 1 := by
  obtain ⟨i, hi, h⟩ := hamEdges_cases he
  have hb := hpT_add_le (m := φ.length) hi
  have hm := le_hpT φ.length i
  simp only [hpR, hpT_succ] at h
  rcases h with h | h | ⟨l, hl, h⟩ | ⟨j, hj, h⟩ <;> omega

/-- **SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS for undirected graphs with a bound `K`
on the number of parts.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT13], comment, and [GT37]; Karp
(1972). -/
public theorem satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphsUndirectedBounded :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoHamiltonianSubgraphsUndirectedBoundedDec := by
  refine ⟨translate ∘ reduceHam, isPolyTime_reduceHam.comp polyTranslate, fun x => ?_⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, reduceHam]
  split
  · rename_i φ _
    exact translate_correct (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
      (Nat.lt_succ_self _) (diamond_bounds φ)
  · exact translate_correct (s := 0) (t := 0) (n := 2) (es := []) (by decide) (by decide)
      (by simp)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded
