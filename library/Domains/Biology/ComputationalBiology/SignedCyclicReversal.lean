/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Signed cyclic reversal distance and Euler genus

A signed cyclic permutation determines an embedding scheme of a graph with two vertices
and parallel edges. A face is a component of the boundary formed by joining the sides of
edge bands to the intervening arcs at the vertices. The Euler-genus lower bound concerns
cyclic, not linear, reversals.

Color the gaps of the positive identity distinctly, then follow a sorting path backwards.
A rotation or flip preserves a closed sequence of colors. A reversal preserves it after
identifying the two colors at the ends of its block. The surviving colors descend to faces,
so a path of length `k` leaves at least `n - k` faces.

## References

* [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
  distance* (GD 2023, pp. 95–109)][fuladi2023degenerate].
* [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
  distance* (§§2.1–2.4 and §4.1)][fuladiDegenerateV3].
-/

namespace WantedExt.Biology.ComputationalBiology.SignedCyclicReversal

open Cslib.Bioinformatics.Rearrangement.SortingByReversals (srevBlock)

@[expose] public section

/-- A representative of a signed cyclic order on `n` labels. `order` sends positions to labels,
and `negative` specifies the sign of a label, not of a position. Reading starts at position zero;
choosing a different start gives a representative of the same cyclic order. -/
structure SignedOrder (n : ℕ) where
  order : Equiv.Perm (Fin n)
  negative : Fin n → Bool

namespace SignedOrder

variable {n : ℕ}

/-- Signed labels `1, …, n` in the order given by the representative. -/
def word (p : SignedOrder n) : List ℤ :=
  List.ofFn fun i : Fin n =>
    let j := p.order i
    let a : ℤ := (j.val : ℤ) + 1
    if p.negative j then -a else a

/-- The positive identity order: `1, …, n` in that cyclic order, all with positive sign. -/
def identity (n : ℕ) : SignedOrder n := ⟨1, fun _ => false⟩

/-- `q` is a change of the starting position of `p`, or of its flip. A flip reverses the
cyclic order and negates all signs. -/
def IsEquivalent (p q : SignedOrder n) : Prop :=
  ∃ k : ℕ, q.word = p.word.rotate k ∨
    q.word = (p.word.reverse.map fun x => -x).rotate k

/-- A single signed cyclic reversal. Choose a starting position so the nonempty interval
can be written as an ordinary inclusive block, reverse and negate it, then forget the cut.
A rotation is not itself counted as a reversal. -/
def ReversalStep (p q : SignedOrder n) : Prop :=
  ∃ (k i j l : ℕ),
    i ≤ j ∧ j < (p.word.rotate k).length ∧
      q.word = (srevBlock (p.word.rotate k) i j).rotate l

/-- A path of precisely `k` cyclic reversals, beginning at `p` up to rotation and flip and
ending at the positive identity up to rotation and flip. -/
def HasSortingPath (p : SignedOrder n) (k : ℕ) : Prop :=
  ∃ path : Fin (k + 1) → SignedOrder n,
    p.IsEquivalent (path 0) ∧ (identity n).IsEquivalent (path (Fin.last k)) ∧
      ∀ i : Fin k, (path i.castSucc).ReversalStep (path i.succ)

/-- Cyclic reversal distance to the positive identity: the least length of a sorting path,
with value infinity if there is no path. Endpoints may be flipped at no cost. -/
noncomputable def reversalDistance (p : SignedOrder n) : ℕ∞ :=
  sInf {d | ∃ k : ℕ, d = (k : ℕ∞) ∧ p.HasSortingPath k}

/-- An endpoint of one side of an edge band: vertex, edge label, and whether that endpoint
is after the edge in the local cyclic order. -/
abbrev BoundaryEnd (n : ℕ) := Bool × Fin n × Bool

/-- Rotation of the incident edges: the positive identity order at the first vertex
(`false`) and the mirror of the input cyclic order at the second (`true`). -/
def rotation (p : SignedOrder n) (vertex : Bool) : Equiv.Perm (Fin n) :=
  if vertex then (p.order.symm.trans (finRotate n).symm).trans p.order else finRotate n

/-- Follow an edge-band side to its other endpoint. An untwisted band pairs opposite local
sides at its ends; a negative signature reverses that pairing. -/
def acrossBand (p : SignedOrder n) : BoundaryEnd n → BoundaryEnd n
  | (vertex, edge, after) => (!vertex, edge, if p.negative edge then after else !after)

/-- Follow a boundary arc at a vertex: the side after an edge meets the side before its
successor, and the side before an edge meets the side after its predecessor. -/
def aroundVertex (p : SignedOrder n) : BoundaryEnd n → BoundaryEnd n
  | (vertex, edge, after) =>
      if after then (vertex, p.rotation vertex edge, false)
      else (vertex, (p.rotation vertex).symm edge, true)

/-- The unoriented facial boundaries are equivalence classes of band-side endpoints under
joining across bands and around vertices. Counting classes counts each face once, not once
for each direction of travel. -/
def Face (p : SignedOrder n) : Type :=
  Quot fun a b : BoundaryEnd n => b = p.acrossBand a ∨ b = p.aroundVertex a

/-- Number of faces in the two-vertex signed embedding scheme. -/
noncomputable def faceCount (p : SignedOrder n) : ℕ := Nat.card p.Face

/-- Euler genus of the connected two-vertex embedding scheme when `n > 0`:
`2 - 2 + n - faceCount`, the nonnegative difference of edges and faces. -/
noncomputable def eulerGenus (p : SignedOrder n) : ℕ := n - p.faceCount

end SignedOrder

end

namespace SignedOrder

open Cslib.Bioinformatics.Rearrangement.SortingByReversals (pi_split)

variable {n : ℕ} {α β : Type*}

-- A signed letter x runs from f (-x) to f x. A trace matches these colors at each join.
private def Trace (f : ℤ → α) (w : List ℤ) (a b : α) : Prop :=
  a :: w.map f = w.map (fun x => f (-x)) ++ [b]

private lemma trace_cons (f : ℤ → α) (x : ℤ) (w : List ℤ) (a b : α) :
    Trace f (x :: w) a b ↔ a = f (-x) ∧ Trace f w (f x) b := by
  simp [Trace]

private lemma trace_append (f : ℤ → α) (u v : List ℤ) (a b : α) :
    Trace f (u ++ v) a b ↔ ∃ m, Trace f u a m ∧ Trace f v m b := by
  induction u generalizing a with
  | nil => simp [Trace]
  | cons x u ih => simp [trace_cons, ih, and_assoc, exists_and_left]

private def flipWord (w : List ℤ) := w.reverse.map fun x => -x

private lemma trace_flip (f : ℤ → α) (w : List ℤ) (a b : α) :
    Trace f (flipWord w) a b ↔ Trace f w b a := by
  induction w generalizing a b with
  | nil => simp [Trace, flipWord, eq_comm]
  | cons x w ih =>
    change Trace f ((x :: w).reverse.map _) a b ↔ _
    rw [List.reverse_cons, List.map_append, trace_append, trace_cons]
    change (∃ m, Trace f (flipWord w) a m ∧ Trace f [-x] m b) ↔ _
    simp_rw [ih]
    simp [Trace, eq_comm, and_comm]

private lemma trace_map {f : ℤ → α} {w : List ℤ} {a b : α} (h : Trace f w a b) (g : α → β) :
    Trace (g ∘ f) w (g a) (g b) := by
  simpa [Trace, List.map_append, List.map_map, Function.comp_def] using congrArg (List.map g) h

private def Closed (f : ℤ → α) (w : List ℤ) := ∃ a, Trace f w a a

private lemma closed_swap (f : ℤ → α) (u v : List ℤ) : Closed f (u ++ v) ↔ Closed f (v ++ u) := by
  simp only [Closed, trace_append]
  exact ⟨fun ⟨a, b, hu, hv⟩ => ⟨b, a, hv, hu⟩, fun ⟨b, a, hv, hu⟩ => ⟨a, b, hu, hv⟩⟩

private lemma closed_rotate (f : ℤ → α) (w : List ℤ) (k : ℕ) :
    Closed f (w.rotate k) ↔ Closed f w := by
  rw [List.rotate_eq_drop_append_take_mod, closed_swap, List.take_append_drop]

private lemma closed_equivalent {p q : SignedOrder n} (h : p.IsEquivalent q) (f : ℤ → α) :
    Closed f q.word ↔ Closed f p.word := by
  obtain ⟨k, h | h⟩ := h
  · rw [h, closed_rotate]
  · rw [h, closed_rotate]
    exact exists_congr fun a => trace_flip f p.word a a

-- Read a closed trace at each position, including the join from the last letter to the first.
private lemma closed_ofFn [Nonempty α] (f : ℤ → α) (g : Fin (n + 1) → ℤ) :
    Closed f (List.ofFn g) ↔ ∀ i, f (g i) = f (-g (finRotate _ i)) := by
  have list_iff (w : List ℤ) : Closed f w ↔ w.map f = (w.map fun x => f (-x)).rotate 1 := by
    cases w with
    | nil => simp [Closed, Trace]
    | cons x w => simp [Closed, Trace]
  rw [list_iff]
  have idx (i : Fin (n + 1)) : (finRotate _ i).val = (i.val + 1) % (n + 1) := by
    rw [finRotate_apply, Fin.val_add]
    simp [Nat.add_mod_mod]
  constructor
  · intro h i
    have e := List.getElem_of_eq h (i := i.val) (by simpa using i.isLt)
    simpa only [List.getElem_map, List.getElem_ofFn, List.getElem_rotate, List.length_map,
      List.length_ofFn, ← idx i] using e
  · intro h
    apply List.ext_getElem (by simp)
    intro k hk _
    let i : Fin (n + 1) := ⟨k, by simpa using hk⟩
    have hi : finRotate _ i = ⟨(k + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (idx i)
    simpa only [hi, List.getElem_map, List.getElem_ofFn, List.getElem_rotate, List.length_map,
      List.length_ofFn, i] using h i

private def label (i : Fin n) : ℤ := (i.val : ℤ) + 1

private def letter (p : SignedOrder n) (i : Fin n) : ℤ :=
  if p.negative i then -label i else label i

-- The gap reached on leaving a positive letter lies after its label in the reference order;
-- leaving a negative letter reaches the preceding gap instead.
private def gap (n : ℕ) (x : ℤ) : Fin (n + 1) :=
  let i : Fin (n + 1) := Fin.ofNat _ (x.natAbs - 1)
  if 0 < x then i else (finRotate _).symm i

private lemma gap_label (i : Fin (n + 1)) : gap n (label i) = i := by
  have h : 0 < label i := by unfold label; omega
  have habs : (label i).natAbs = i.val + 1 := rfl
  simp [gap, h, habs, Fin.ofNat_eq_cast]

private lemma gap_neg_label (i : Fin (n + 1)) : gap n (-label i) = (finRotate _).symm i := by
  have h : ¬label i < 0 := by unfold label; omega
  have habs : (label i).natAbs = i.val + 1 := rfl
  simp [gap, h, habs, Fin.ofNat_eq_cast]

private lemma closed_identity (c : Fin (n + 1) → Fin (n + 1)) :
    Closed (c ∘ gap n) (identity (n + 1)).word := by
  change Closed (c ∘ gap n) (List.ofFn label)
  apply (closed_ofFn _ _).2
  intro i
  simp only [Function.comp_apply, gap_label, gap_neg_label, Equiv.symm_apply_apply]

-- Read a boundary endpoint in the reference orientation. Crossing a band preserves this
-- letter; walking around a vertex preserves its color by cyclic adjacency.
private def endpoint (p : SignedOrder n) : BoundaryEnd n → ℤ
  | (false, e, true) => label e
  | (false, e, false) => -label e
  | (true, e, true) => -letter p e
  | (true, e, false) => letter p e

private lemma endpoint_band (p : SignedOrder n) (v : BoundaryEnd n) :
    endpoint p v = endpoint p (p.acrossBand v) := by
  obtain ⟨b, e, s⟩ := v
  cases b <;> cases s <;> cases h : p.negative e <;> simp [endpoint, acrossBand, letter, h]

private lemma color_around (p : SignedOrder (n + 1)) (c : Fin (n + 1) → Fin (n + 1))
    (h : Closed (c ∘ gap n) p.word) (v : BoundaryEnd (n + 1)) :
    c (gap n (endpoint p v)) = c (gap n (endpoint p (p.aroundVertex v))) := by
  let f := c ∘ gap n
  have adj := (closed_ofFn f (letter p ∘ p.order)).1 h
  obtain ⟨b, e, s⟩ := v
  cases b <;> cases s
  · change c (gap n (-label e)) = c (gap n (label ((finRotate _).symm e)))
    rw [gap_neg_label, gap_label]
  · change c (gap n (label e)) = c (gap n (-label (finRotate _ e)))
    rw [gap_neg_label, gap_label, Equiv.symm_apply_apply]
  · change f (letter p e) = f (-letter p (p.order (finRotate _ (p.order.symm e))))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using adj (p.order.symm e)
  · change f (-letter p e) = f (letter p (p.order ((finRotate _).symm (p.order.symm e))))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (adj ((finRotate _).symm (p.order.symm e))).symm

private def colors (c : Fin n → Fin n) : Finset (Fin n) := Finset.univ.image c

private lemma colors_le_faces (p : SignedOrder (n + 1)) (c : Fin (n + 1) → Fin (n + 1))
    (h : Closed (c ∘ gap n) p.word) : (colors c).card ≤ p.faceCount := by
  let paint (v : BoundaryEnd (n + 1)) : ↥(colors c) :=
    ⟨c (gap n (endpoint p v)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  let descend : p.Face → ↥(colors c) := Quot.lift paint (by
    intro a b hab
    apply Subtype.ext
    rcases hab with rfl | rfl
    · exact congrArg (c ∘ gap n) (endpoint_band p a)
    · exact color_around p c h a)
  have onto : Function.Surjective descend := by
    rintro ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨Quot.mk _ (false, i, true), Subtype.ext ?_⟩
    exact congrArg c (gap_label i)
  let : Finite p.Face := inferInstanceAs (Finite (Quot _))
  calc
    (colors c).card = Nat.card ↥(colors c) := by simp [Nat.card_eq_fintype_card]
    _ ≤ p.faceCount := Nat.card_le_card_of_surjective descend onto

private def merge (a b x : Fin n) : Fin n := if x = a then b else x

private lemma colors_merge (a b : Fin n) (c : Fin n → Fin n) :
    (colors c).card ≤ (colors (merge a b ∘ c)).card + 1 := by
  apply le_trans (Finset.card_le_card (t := insert a (colors (merge a b ∘ c))) ?_)
    (Finset.card_insert_le _ _)
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  by_cases h : c i = a
  · exact Finset.mem_insert.mpr (Or.inl h)
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ite_eq_right h⟩

-- The trace on the reversed block goes from b to a instead of from a to b.
-- Identifying just those two colors lets it meet the unchanged prefix and suffix again.
private lemma undo_block (f : ℤ → Fin n) (u v w : List ℤ)
    (h : Closed f (u ++ flipWord v ++ w)) :
    ∃ a b, Closed (merge a b ∘ f) (u ++ v ++ w) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨b, huv, hw⟩ := (trace_append _ _ _ _ _).1 hs
  obtain ⟨a, hu, hv⟩ := (trace_append _ _ _ _ _).1 huv
  let g := merge a b
  have hab : g a = g b := by simp [g, merge]
  have rev := trace_map ((trace_flip _ _ _ _).1 hv) g
  refine ⟨a, b, g s, (trace_append _ _ _ _ _).2 ⟨g b, ?_, trace_map hw g⟩⟩
  exact (trace_append _ _ _ _ _).2 ⟨g a, trace_map hu g, by simpa only [hab] using rev⟩

-- After k steps back from the identity, at least n + 1 - k gap colors still occur.
private def HasColors (p : SignedOrder (n + 1)) (k : ℕ) : Prop :=
  ∃ c : Fin (n + 1) → Fin (n + 1), Closed (c ∘ gap n) p.word ∧ n + 1 ≤ (colors c).card + k

private lemma colors_step {p q : SignedOrder (n + 1)} {k : ℕ} (step : p.ReversalStep q)
    (hq : HasColors q k) : HasColors p (k + 1) := by
  obtain ⟨r, i, j, l, hij, hj, heq⟩ := step
  obtain ⟨c, hc, hcard⟩ := hq
  rw [heq, closed_rotate] at hc
  let w := p.word.rotate r
  obtain ⟨a, b, h⟩ := undo_block (c ∘ gap n) (w.take i) ((w.drop i).take (j + 1 - i))
    (w.drop (j + 1)) hc
  rw [pi_split w i j hij hj] at h
  refine ⟨merge a b ∘ c, (closed_rotate _ _ r).1 h, ?_⟩
  have hc' := colors_merge a b c
  omega

private lemma colors_path {k : ℕ} (path : Fin (k + 1) → SignedOrder (n + 1))
    (last : (identity _).IsEquivalent (path (Fin.last k)))
    (steps : ∀ i : Fin k, (path i.castSucc).ReversalStep (path i.succ)) :
    HasColors (path 0) k := by
  induction k with
  | zero =>
    refine ⟨id, (closed_equivalent last _).2 (closed_identity id), ?_⟩
    simp [colors]
  | succ k ih =>
    have tail := ih (fun i => path i.succ) last (fun i => steps i.succ)
    exact colors_step (steps 0) tail

public section

/-- **Euler-genus lower bound for signed cyclic reversal distance**. For a signed cyclic
permutation on a nonempty set of labels, the Euler genus of its two-vertex embedding scheme
is at most the minimum number of signed cyclic reversals needed to reach the positive
identity. The initial and final orders may be replaced by their flips.

Source: Fuladi, Hubard and de Mesmay, *Degenerate crossing number and signed reversal
distance*, GD 2023, LNCS 14465, 95–109; authors' version arXiv:2308.10666v3, §4.1,
“The Bafna–Pevzner inequality from Euler’s formula”. -/
theorem eulerGenus_le_reversalDistance (p : SignedOrder (n + 1)) :
    (p.eulerGenus : ℕ∞) ≤ p.reversalDistance := by
  apply le_sInf
  rintro _ ⟨k, rfl, path, first, last, steps⟩
  obtain ⟨c, hc, hk⟩ := colors_path path last steps
  have hf := colors_le_faces p c ((closed_equivalent first _).1 hc)
  exact_mod_cast (show p.eulerGenus ≤ k by unfold eulerGenus; omega)

end

end SignedOrder

end WantedExt.Biology.ComputationalBiology.SignedCyclicReversal
