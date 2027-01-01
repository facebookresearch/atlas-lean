/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MaxFlowMinCut
public import CSLibExt.Computability.Machines.WordRAM
public import MathlibExt.Combinatorics.SimpleGraph.Menger.SetLinkage
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Vertex separators by one split-network flow

For a simple graph on `Fin n` with decidable adjacency and arbitrary vertex sets `Z`, `A`, `B`,
we extract a smallest additional separator and side labels from the Edmonds–Karp residual cut.
Terminals can be removed, including vertices common to both terminal sets. We identify the
optimum with the maximum number of vertex-disjoint `A`–`B` paths after deleting `Z`.
The word-RAM definitions specify the input and the residual matrices to observe during a run;
they do not assert an instruction bound.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Graph.VertexSeparator

open Finset SimpleGraph StatMech.Combinatorics EdmondsKarp
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsSTCut)

variable {n : ℕ}

/-- The in-copy of a vertex of `Fin n`, in the first block of `n` slots. -/
def inlet (v : Fin n) : Fin (n + n + 2) := Fin.castAdd 2 (Fin.castAdd n v)

/-- The out-copy of a vertex of `Fin n`, in the second block of `n` slots. -/
def outlet (v : Fin n) : Fin (n + n + 2) := Fin.castAdd 2 (Fin.natAdd n v)

/-- The source following the two blocks of `n` slots. -/
def source (n : ℕ) : Fin (n + n + 2) := Fin.natAdd (n + n) (0 : Fin 2)

/-- The sink following the source in the network for `n` vertices. -/
def sink (n : ℕ) : Fin (n + n + 2) := Fin.natAdd (n + n) (1 : Fin 2)

variable (G : SimpleGraph (Fin n)) (Z A B : Finset (Fin n))

/-- For a simple graph `G` on `Fin n` and vertex sets `Z`, `A`, `B`, the large arcs `x → y`
join the source to surviving `A` in-copies, surviving `B` out-copies to the sink, and out-copies
to adjacent in-copies in both directions outside `Z`. -/
abbrev LargeArc (x y : Fin (n + n + 2)) : Prop :=
  (∃ a ∈ A \ Z, x = source n ∧ y = inlet a) ∨
  (∃ b ∈ B \ Z, x = outlet b ∧ y = sink n) ∨
  (∃ u v, u ∉ Z ∧ v ∉ Z ∧ G.Adj u v ∧ x = outlet u ∧ y = inlet v)

/-- Split capacities for a simple graph `G` on `Fin n` with decidable adjacency and vertex
sets `Z`, `A`, `B`. Each vertex outside `Z`, terminals included, contributes one unit from its
in-copy to its out-copy. Large arcs have capacity `n + 1` in place of infinity. Slots for `Z`
are isolated; unlisted arcs have capacity zero. -/
def capacity [adj : DecidableRel G.Adj] (x y : Fin (n + n + 2)) : ℕ :=
  (∑ v ∈ univ \ Z, if inlet v = x then if outlet v = y then 1 else 0 else 0) +
    if LargeArc G Z A B x y then n + 1 else 0

/-- Given deleted vertices `Z` and a set `S` of split nodes, select vertices outside `Z`
whose in-copy lies in `S` and whose out-copy does not. -/
def extract (S : Finset (Fin (n + n + 2))) : Finset (Fin n) :=
  (univ \ Z).filter fun v => inlet v ∈ S ∧ outlet v ∉ S

/-- The vertices of `Fin n` whose out-copy belongs to a given set `S` of split nodes. -/
def side (S : Finset (Fin (n + n + 2))) : Finset (Fin n) :=
  univ.filter fun v => outlet v ∈ S

/-- For a simple graph `G` on `Fin n` and sets `A`, `B`, `D`, `L`, the condition that membership
in `L`, restricted to vertices outside `D`, is true on `A`, false on `B` and constant across
each surviving edge. -/
def Labels (D L : Finset (Fin n)) : Prop :=
  (∀ a ∈ A \ D, a ∈ L) ∧ (∀ b ∈ B \ D, b ∉ L) ∧
    ∀ u v, u ∉ D → v ∉ D → G.Adj u v → (u ∈ L ↔ v ∈ L)

variable {G Z A B} {D L X : Finset (Fin n)} {S : Finset (Fin (n + n + 2))}

private theorem labels_of_separator (h : MfmIsABSeparator G A B D) : ∃ L, Labels G A B D L := by
  classical
  let R (v : Fin n) := ∃ a ∈ A, ∃ p : G.Walk a v, ∀ x ∈ p.support, x ∉ D
  have extend {u v} (e : G.Adj u v) (hv : v ∉ D) : R u → R v := by
    rintro ⟨a, ha, p, hp⟩
    refine ⟨a, ha, p.concat e, fun x hx => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hp _ hx
    · exact hv
  refine ⟨univ.filter R, ?_⟩
  simp only [Labels, mem_filter, mem_univ, true_and]
  refine ⟨fun a ha => ?_, fun b hb => ?_, fun u v hu hv e => ⟨extend e hv, extend e.symm hu⟩⟩
  · exact ⟨a, (mem_sdiff.mp ha).1, .nil, by simpa using (mem_sdiff.mp ha).2⟩
  · rintro ⟨a, ha, p, hp⟩
    obtain ⟨x, hx, hxD⟩ := h a b ha (mem_sdiff.mp hb).1 p
    exact hp x hx hxD

private theorem separator_of_labels (h : Labels G A B D L) : MfmIsABSeparator G A B D := by
  have propagate {u v} (p : G.Walk u v) (ha : ∀ x ∈ p.support, x ∉ D) : u ∈ L → v ∈ L := by
    induction p with
    | nil => exact id
    | @cons x y z e q ih =>
      have hq : ∀ v ∈ q.support, v ∉ D := fun v hv => ha v (by simp [hv])
      exact (ih hq) ∘ (h.2.2 x y (ha x (by simp)) (hq y q.start_mem_support) e).mp
  intro a b ha hb p
  by_contra! avoid
  exact h.2.1 b (mem_sdiff.mpr ⟨hb, avoid b p.end_mem_support⟩)
    (propagate p avoid (h.1 a (mem_sdiff.mpr ⟨ha, avoid a p.start_mem_support⟩)))

private theorem labels_of_closed (hcut : IsSTCut (source n) (sink n) S)
    (closed : ∀ x y, LargeArc G Z A B x y → x ∈ S → y ∈ S) :
    Labels G A B (Z ∪ extract Z S) (side S) := by
  have pass {v} (hv : v ∉ Z ∪ extract Z S) (hi : inlet v ∈ S) : outlet v ∈ S := by
    by_contra ho
    apply hv
    refine mem_union.mpr (or_iff_not_imp_left.mpr fun hz => ?_)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hz⟩, hi, ho⟩
  have edge {u v} (hu : u ∉ Z ∪ extract Z S) (hv : v ∉ Z ∪ extract Z S)
      (e : G.Adj u v) (ho : outlet u ∈ S) : outlet v ∈ S := by
    apply pass hv
    exact closed _ _ (.inr (.inr ⟨u, v, fun h => hu (mem_union_left _ h),
      fun h => hv (mem_union_left _ h), e, rfl, rfl⟩)) ho
  simp only [Labels, side, mem_filter, mem_univ, true_and]
  refine ⟨fun a ha => ?_, fun b hb ho => ?_, fun u v hu hv e => ⟨edge hu hv e, edge hv hu e.symm⟩⟩
  · obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    exact pass hn (closed _ _ (.inl ⟨a, mem_sdiff.mpr ⟨ha, fun h => hn (mem_union_left _ h)⟩,
      rfl, rfl⟩) hcut.1)
  · obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
    exact hcut.2 (closed _ _ (.inr (.inl ⟨b, mem_sdiff.mpr ⟨hb, fun h => hn (mem_union_left _ h)⟩,
      rfl, rfl⟩)) ho)

private theorem packing (h : MfmIsABSeparator G A B (Z ∪ X))
    (least : ∀ Y, Disjoint Y Z → MfmIsABSeparator G A B (Z ∪ Y) → X.card ≤ Y.card) :
    IsGreatest {k | Nonempty (MfmLinkage (G.induce {v | v ∉ Z})
      (A.subtype (· ∉ Z)) (B.subtype (· ∉ Z)) k)} X.card := by
  let U : Set (Fin n) := {v | v ∉ Z}
  constructor
  · apply mfm_exists_linkage
    intro Y hY
    let Y' := Y.map (Function.Embedding.subtype (· ∉ Z))
    have hd : Disjoint Y' Z := by
      apply Finset.disjoint_left.mpr
      intro v hv
      obtain ⟨u, -, rfl⟩ := mem_map.mp hv
      exact u.property
    have hs : MfmIsABSeparator G A B (Z ∪ Y') := by
      intro a b ha hb p
      by_cases hz : ∃ v ∈ p.support, v ∈ Z
      · obtain ⟨v, hv, hvz⟩ := hz
        exact ⟨v, hv, mem_union_left _ hvz⟩
      have hu : ∀ v ∈ p.support, v ∈ U := fun v hv hvz => hz ⟨v, hv, hvz⟩
      obtain ⟨v, hv, hvY⟩ := hY _ _ (mem_subtype.mpr ha) (mem_subtype.mpr hb) (p.induce U hu)
      rw [Walk.support_induce, List.mem_attachWith] at hv
      exact ⟨v.val, hv, mem_union_right _ (mem_map.mpr ⟨v, hvY, rfl⟩)⟩
    simpa [Y'] using least Y' hd hs
  · rintro k ⟨P⟩
    have hs : MfmIsABSeparator (G.induce U) (A.subtype (· ∉ Z)) (B.subtype (· ∉ Z))
        (X.subtype (· ∉ Z)) := by
      intro a b ha hb p
      let f : G.induce U →g G := (SimpleGraph.Embedding.induce U).toHom
      obtain ⟨x, hx, hxD⟩ := h (f a) (f b) (mem_subtype.mp ha) (mem_subtype.mp hb) (p.map f)
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact ⟨v, hv, mem_subtype.mpr ((mem_union.mp hxD).resolve_left v.property)⟩
    apply (mfm_card_le_separator P hs).trans
    rw [card_subtype]
    exact card_filter_le _ _

variable [adj : DecidableRel G.Adj]

private theorem capacity_of_closed
    (closed : ∀ x y, LargeArc G Z A B x y → x ∈ S → y ∈ S) :
    cutCapacity (capacity G Z A B) S = (extract Z S).card := by
  have entry (x) (hx : x ∈ S) (y) (hy : y ∈ univ \ S) :
      (capacity G Z A B x y : ℤ) =
        ∑ v ∈ univ \ Z, if inlet v = x then if outlet v = y then (1 : ℤ) else 0 else 0 := by
    have hn : ¬LargeArc G Z A B x y := fun e => (mem_sdiff.mp hy).2 (closed x y e hx)
    simp only [capacity, hn, ↓reduceIte, add_zero, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  unfold cutCapacity
  rw [sum_congr rfl (fun x hx => sum_congr rfl (entry x hx))]
  rw [sum_comm]
  simp_rw [sum_comm (s := S) (t := univ \ Z), sum_ite_eq]
  rw [sum_comm, extract, ← sum_boole]
  apply sum_congr rfl
  intro v _
  by_cases h : inlet v ∈ S <;> simp [h]

private theorem closed_of_capacity (small : cutCapacity (capacity G Z A B) S ≤ n)
    (x y) (e : LargeArc G Z A B x y) (hx : x ∈ S) : y ∈ S := by
  by_contra hy
  have le : (capacity G Z A B x y : ℤ) ≤ cutCapacity (capacity G Z A B) S := by
    unfold cutCapacity
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => Int.natCast_nonneg _) hx)
    exact single_le_sum (fun _ _ => Int.natCast_nonneg _) (mem_sdiff.mpr ⟨mem_univ _, hy⟩)
  simp only [capacity, e, ↓reduceIte] at le
  omega

private theorem cut_of_separator (h : MfmIsABSeparator G A B (Z ∪ X)) :
    ∃ T, IsSTCut (source n) (sink n) T ∧ cutCapacity (capacity G Z A B) T ≤ X.card := by
  classical
  obtain ⟨L, ha, hb, hedge⟩ := labels_of_separator h
  let T := univ.filter fun x : Fin (n + n + 2) =>
    Sum.elim (fun i => Sum.elim (fun v => v ∈ X ∨ v ∈ L) (fun v => v ∉ X ∧ v ∈ L)
      (finSumFinEquiv.symm i)) (· = 0) (finSumFinEquiv.symm x)
  have hi (v) : inlet v ∈ T ↔ v ∈ X ∨ v ∈ L := by simp [T, inlet]
  have ho (v) : outlet v ∈ T ↔ v ∉ X ∧ v ∈ L := by
    simp only [T, outlet, mem_filter, mem_univ, true_and, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  refine ⟨T, ⟨by simp [source, T], by simp [sink, T]⟩, ?_⟩
  have closed : ∀ x y, LargeArc G Z A B x y → x ∈ T → y ∈ T := by
    rintro x y (⟨a, hA, rfl, rfl⟩ | ⟨b, hB, rfl, rfl⟩ | ⟨u, v, hu, hv, e, rfl, rfl⟩) hx
    · apply (hi a).mpr
      obtain ⟨ha', hz⟩ := mem_sdiff.mp hA
      exact or_iff_not_imp_left.mpr fun hn => ha a (mem_sdiff.mpr ⟨ha', by simp [hz, hn]⟩)
    · obtain ⟨hn, hl⟩ := (ho b).mp hx
      obtain ⟨hB, hz⟩ := mem_sdiff.mp hB
      exact (hb b (mem_sdiff.mpr ⟨hB, by simp [hz, hn]⟩) hl).elim
    · obtain ⟨hn, hl⟩ := (ho u).mp hx
      exact (hi v).mpr (or_iff_not_imp_left.mpr fun hv' =>
        (hedge u v (by simp [hu, hn]) (by simp [hv, hv']) e).mp hl)
  rw [capacity_of_closed closed]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨-, hvi, hvo⟩ := mem_filter.mp hv
  by_contra hn
  exact hvo ((ho v).mpr ⟨hn, ((hi v).mp hvi).resolve_left hn⟩)

variable (G Z A B)

/-- For a simple graph `G` on `Fin n` with decidable adjacency and sets `Z`, `A`, `B`, a
split-node set `S` certifies the optimum iff it is a minimum source–sink cut of capacity `|X|`,
where `X` is extracted from `S`, and the following hold. `X` avoids `Z`; deleting `Z ∪ X`
separates each surviving `A` vertex from each surviving `B` vertex. No smaller set outside `Z`
meets all `A`–`B` walks together with `Z`. Membership of the out-copy in `S` gives valid side
labels off `Z ∪ X`. Finally `|X|` is the greatest number of pairwise vertex-disjoint paths
from `A` to `B` in the graph induced outside `Z`, counting singleton paths. -/
def IsOptimal (S : Finset (Fin (n + n + 2))) : Prop :=
  let X := extract Z S
  let c := capacity G Z A B
  IsSTCut (source n) (sink n) S ∧
    (∀ T, IsSTCut (source n) (sink n) T → cutCapacity c S ≤ cutCapacity c T) ∧
    cutCapacity c S = X.card ∧ Disjoint X Z ∧
    (∀ a ∈ A \ (Z ∪ X), ∀ b ∈ B \ (Z ∪ X), IsSTVertexCut G a b (Z ∪ X)) ∧
    (∀ Y, Disjoint Y Z → MfmIsABSeparator G A B (Z ∪ Y) → X.card ≤ Y.card) ∧
    Labels G A B (Z ∪ X) (side S) ∧
    IsGreatest {k | Nonempty (MfmLinkage (G.induce {v | v ∉ Z})
      (A.subtype (· ∉ Z)) (B.subtype (· ∉ Z)) k)} X.card

/-- For every simple graph `G` on `Fin n` with decidable adjacency and arbitrary sets `Z`, `A`,
`B`, one Edmonds–Karp flow on the split network yields a minimum cut. Its crossing unit arcs
give a smallest set outside `Z` which together with `Z` separates `A` from `B`. Its size is
the cut capacity and the maximum number of vertex-disjoint `A`–`B` paths outside `Z`. The
out-copies label the two sides off the removed vertices. No disjointness of the input sets is
required and common terminals allow paths of length zero.

Source: ATLAS, *Minimum vertex separators by vertex splitting*, statement and proof sketch.
The finite capacity bound and the side-label rule are proved here. -/
theorem residualCut_spec :
    let c := capacity G Z A B
    IsOptimal G Z A B (residualCut c (edmondsKarp c (source n) (sink n)) (source n)) := by
  let c := capacity G Z A B
  let S := residualCut c (edmondsKarp c (source n) (sink n)) (source n)
  have ne : source n ≠ sink n := by simp [source, sink]
  have hc : IsSTCut (source n) (sink n) S := MaxFlowMinCut.isSTCut_residualCut c ne
  have minCut (T) (hT : IsSTCut (source n) (sink n) T) : cutCapacity c S ≤ cutCapacity c T := by
    rw [show cutCapacity c S = _ from (edmondsKarp_minCut c ne).symm]
    exact flowValue_le_cutCapacity c _ _ _ (edmondsKarp_feasible c _ _) T hT.1 hT.2
  have bound (Y) (hY : MfmIsABSeparator G A B (Z ∪ Y)) : cutCapacity c S ≤ Y.card := by
    obtain ⟨T, hT, hle⟩ := cut_of_separator hY
    exact (minCut T hT).trans hle
  have small : cutCapacity c S ≤ n := by
    have hall : MfmIsABSeparator G A B (Z ∪ univ) := fun a _ _ _ p =>
      ⟨a, p.start_mem_support, mem_union_right _ (mem_univ _)⟩
    simpa using bound univ hall
  have closed := closed_of_capacity (G := G) (Z := Z) (A := A) (B := B) (S := S) small
  have eq := capacity_of_closed closed
  have labels := labels_of_closed hc closed
  have sep := separator_of_labels labels
  have least : ∀ Y, Disjoint Y Z → MfmIsABSeparator G A B (Z ∪ Y) → (extract Z S).card ≤ Y.card :=
    fun Y _ hY => Int.ofNat_le.mp (eq.ge.trans (bound Y hY))
  have hd : Disjoint (extract Z S) Z :=
    Finset.disjoint_left.mpr fun _ hv => (mem_sdiff.mp (mem_filter.mp hv).1).2
  refine ⟨hc, minCut, eq, hd, ?_, least, labels, packing sep least⟩
  intro a ha b hb
  obtain ⟨ha, ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
  exact (isSTVertexCut_iff_walkSeparator G _ _ _).mpr ⟨ha', hb', sep a b ha hb⟩

open Cslib.Computability.Machines

/-- Dense input for a simple graph `G` on `Fin n` with decidable adjacency and sets `Z`, `A`,
`B`: `n`, then their three membership vectors in that order, then the row-major adjacency
matrix. Each entry takes one `w`-bit word; the size and the zero/one flags wrap modulo `2^w`. -/
def input (w : ℕ) : Fin (n + (n + (n + n * n)) + 1) → BitVec w :=
  let flags (X : Finset (Fin n)) (v : Fin n) : BitVec w := if v ∈ X then 1 else 0
  let matrix (i : Fin (n * n)) : BitVec w := if G.Adj i.divNat i.modNat then 1 else 0
  Fin.cons (BitVec.ofNat w n) (Fin.append (flags Z) (Fin.append (flags A)
    (Fin.append (flags B) matrix)))

/-- A state with `cells` words of width `w` has an in-bounds cell at natural address `a` whose
unsigned value equals the integer `z` exactly, without reducing `z` modulo the word range. -/
def Stores {w cells : ℕ} (σ : WordRAM.State w cells) (a : ℕ) (z : ℤ) : Prop :=
  ∃ h : a < cells, ((σ.mem ⟨a, h⟩).toNat : ℤ) = z

/-- For a word-RAM program `P`, input of `len` words of width `w`, `cells` memory cells and
step budget `t`, this records a dense augmentation trace for natural capacities `c` on `Fin m`,
source `s`, sink `d` and final flow matrix `f`. At strictly increasing instruction counts at
most `t`, memory beginning at address zero contains the row-major residual matrix for the zero
flow and after each successive flow-changing Edmonds–Karp step up to `f`. The counter and
registers start at zero, and memory starts with `data` padded with zeros or truncated to
`cells`. This predicate alone does not require a halt or optimality of `f`.

Source: The initial state follows `Cslib.Computability.Machines.WordRAM.RunsIn`; the prefix
steps follow `WordRAM.runExact` without its final halt check. -/
def DenseTrace {len w m : ℕ} (P : List WordRAM.Instruction) (data : Fin len → BitVec w)
    (cells t : ℕ) (c : Fin m → Fin m → ℕ) (s d : Fin m) (f : Flow m) : Prop :=
  let start : WordRAM.State w cells := {
    pc := 0
    reg := fun _ => 0
    mem := fun a => if h : a.val < len then data ⟨a.val, h⟩ else 0 }
  let next (state : Option (WordRAM.State w cells)) := do
    let σ ← state
    WordRAM.step (← P[σ.pc]?) σ
  let F (i : ℕ) := (EdmondsKarp.step c s d)^[i] (zeroFlow m)
  ∃ (k : ℕ) (time : Fin (k + 1) → Fin (t + 1)), StrictMono time ∧ F k = f ∧
    (∀ i < k, F (i + 1) ≠ F i) ∧
    ∀ i, ∃ σ, next^[(time i).val] (some start) = some σ ∧
      ∀ u v : Fin m, Stores σ (u.val * m + v.val) (residualAmount c (F i.val) u v)

end Cslib.Algorithms.Lean.Graph.VertexSeparator
