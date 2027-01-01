/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# RNA shape decomposition: contraction

If paired blocks have equal widths and successive vertices never have successive partners in
reverse order (`NoBackstep`), contracting the expansion recovers the prescribed blocks.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.GenusZero (sigma_sigma)

/-! ### Maximal runs of parallel chords -/

open MetaMathlibExt Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Runs
variable {n : ℕ}

/-- The sum of both endpoint positions. -/
def level (s : PartialChordDiagram n) (i : Fin n) := (i : ℕ) + (s.val i : ℕ)

/-- The closed backbone interval between two vertices, in either order. -/
def segment (i j k : Fin n) := (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i)

/-- The endpoint sum is constant on the interval joining these two vertices. -/
def Run (s : PartialChordDiagram n) (i j : Fin n) := ∀ k, segment i j k → level s k = level s i

private lemma eq_level {s : PartialChordDiagram n} {i j : Fin n} (h : Run s i j) :
    level s j = level s i := h j (by unfold segment; omega)

/-- Membership in a common run is symmetric. -/
lemma run_symm {s : PartialChordDiagram n} {i j : Fin n} (h : Run s i j) : Run s j i :=
  fun k hk => (h k (Or.symm hk)).trans (eq_level h).symm

/-- Overlapping contiguous runs of the same level join to a single run. -/
lemma run_trans {s : PartialChordDiagram n} {i j k : Fin n} (h : Run s i j) (h' : Run s j k) :
    Run s i k := by
  intro x hx
  by_cases hi : segment i j x
  · exact h x hi
  · exact (h' x (by unfold segment at *; omega)).trans (eq_level h)

/-- Equivalence by membership in the same contiguous level run. -/
def runSetoid (s : PartialChordDiagram n) : Setoid (Fin n) where
  r := Run s
  iseqv := {
    refl := fun i k hk => by
      obtain rfl : k = i := by unfold segment at hk; omega
      rfl
    symm := fun h => run_symm h
    trans := fun h h' => run_trans h h' }

/-- Pairing carries a run into its opposite run. -/
lemma partner_run {s : PartialChordDiagram n} {i j : Fin n} (h : Run s i j) :
    Run s (s.1 i) (s.1 j) := by
  intro u hu
  have hL := eq_level h
  unfold level at hL
  have hu' := hu
  unfold segment at hu'
  simp only [Fin.le_def] at hu'
  let v : Fin n := ⟨(i : ℕ) + s.1 i - u, by have hi := i.isLt; have hj := j.isLt; omega⟩
  have hv : segment i j v := by
    simp only [segment, Fin.le_def, v]
    omega
  have hev := h v hv
  unfold level at hev
  have hvval : (v : ℕ) = (i : ℕ) + s.1 i - u := rfl
  have hmate : s.1 v = u := by apply Fin.ext; omega
  have hinv : s.1 u = v := by rw [← hmate, sigma_sigma]
  simp only [level, sigma_sigma, hinv, v]
  omega

/-- The permutation pairs the blocks, reversing the vertex order inside each block. -/
lemma reverse_on_run {s : PartialChordDiagram n} {i j : Fin n} (h : Run s i j) :
    s.1 i ≤ s.1 j ↔ j ≤ i := by
  have hL := eq_level h
  unfold level at hL
  simp only [Fin.le_def]
  omega

/-- The paired block of a maximal contiguous ladder side. -/
def blockMate (s : PartialChordDiagram n) : Equiv.Perm (Quotient (runSetoid s)) :=
  let f : Quotient (runSetoid s) → Quotient (runSetoid s) := Quotient.map' s.val (fun _ _ h =>
    partner_run h)
  (show Function.Involutive f by
    intro q
    induction q using Quotient.inductionOn with
    | h i => exact congrArg (Quotient.mk (runSetoid s)) (sigma_sigma s i)).toPerm _

open Classical in
/-- The set of positions in a specified run. -/
noncomputable def vertices (s : PartialChordDiagram n) (q : Quotient (runSetoid s)) : Finset (Fin
    n) :=
  univ.filter fun i => Quotient.mk (runSetoid s) i = q

/-- Membership in a run is equality of quotient labels. -/
lemma mem_vertices {s : PartialChordDiagram n} {q : Quotient (runSetoid s)} {i : Fin n} :
    i ∈ vertices s q ↔ Quotient.mk (runSetoid s) i = q := by classical simp [vertices]

/-- Every block contains at least one vertex. -/
lemma inhabitedBlock (s : PartialChordDiagram n) (q : Quotient (runSetoid s)) :
    (vertices s q).Nonempty := by
  induction q using Quotient.inductionOn with
  | h i => exact ⟨i, mem_vertices.mpr rfl⟩

/-- The leftmost vertex of a run. -/
noncomputable def first (s : PartialChordDiagram n) (q : Quotient (runSetoid s)) :=
  (vertices s q).min' (inhabitedBlock s q)

/-- The rightmost vertex of a run. -/
noncomputable def last (s : PartialChordDiagram n) (q : Quotient (runSetoid s)) :=
  (vertices s q).max' (inhabitedBlock s q)

private lemma reflect_first (s : PartialChordDiagram n) (q : Quotient (runSetoid s)) :
    s.1 (first s q) = last s (blockMate s q) := by
  have hf : first s q ∈ vertices s q := min'_mem ..
  have he : Quotient.mk (runSetoid s) (first s q) = q := mem_vertices.mp hf
  have hin : s.1 (first s q) ∈ vertices s (blockMate s q) :=
    mem_vertices.mpr (congrArg (blockMate s) he)
  apply le_antisymm (le_max' _ _ hin)
  apply max'_le
  intro j hj
  have hj' := congrArg (blockMate s) (mem_vertices.mp hj)
  have hinv : blockMate s (blockMate s q) = q := by
    induction q using Quotient.inductionOn with
    | h i => exact congrArg (Quotient.mk _) (sigma_sigma s i)
  rw [hinv] at hj'
  have hr : Run s (first s q) (s.1 j) := Quotient.exact (he.trans hj'.symm)
  have hle := min'_le (vertices s q) (s.1 j) (mem_vertices.mpr hj')
  have hrev := (reverse_on_run (run_symm hr)).mpr hle
  rwa [sigma_sigma] at hrev

/-- The original pairing is recovered from the ordered blocks and their partner labels: match
vertices in reverse order in the two intervals. -/
theorem recover_partner (s : PartialChordDiagram n) (i : Fin n) :
    (s.1 i : ℕ) = (first s (Quotient.mk _ i) : ℕ) +
      (last s (blockMate s (Quotient.mk _ i)) : ℕ) - i := by
  let q := Quotient.mk (runSetoid s) i
  have hf : Quotient.mk (runSetoid s) (first s q) = q := mem_vertices.mp (min'_mem ..)
  have hr : Run s (first s q) i := Quotient.exact hf
  have hl := eq_level hr
  unfold level at hl
  rw [reflect_first] at hl
  change _ = (first s q : ℕ) + (last s (blockMate s q) : ℕ) - i
  omega

/-- The quotient of the backbone into contiguous level runs. -/
abbrev Block (s : PartialChordDiagram n) := Quotient (runSetoid s)
/-- The run containing the specified vertex. -/
def blk (s : PartialChordDiagram n) (i : Fin n) : Block s := Quotient.mk _ i

/-- The leftmost representative belongs to its own block. -/
lemma first_blk (s : PartialChordDiagram n) (q : Block s) : blk s (first s q) = q :=
  mem_vertices.mp (min'_mem ..)
private lemma last_blk (s : PartialChordDiagram n) (q : Block s) : blk s (last s q) = q :=
  mem_vertices.mp (max'_mem ..)
private lemma endpoints (s : PartialChordDiagram n) (i : Fin n) :
    first s (blk s i) ≤ i ∧ i ≤ last s (blk s i) :=
  ⟨min'_le _ _ (mem_vertices.mpr rfl), le_max' _ _ (mem_vertices.mpr rfl)⟩

private lemma blockMate_inv (s : PartialChordDiagram n) (q : Block s) : blockMate s (blockMate s q)
    = q := by
  induction q using Quotient.inductionOn with | h i => exact congrArg (blk s) (sigma_sigma s i)

private lemma reflect_last (s : PartialChordDiagram n) (q : Block s) :
    s.1 (last s q) = first s (blockMate s q) := by
  have he := congrArg s.1 (reflect_first s (blockMate s q))
  rwa [sigma_sigma, blockMate_inv, eq_comm] at he

/-- A run is precisely the interval between its extremal positions. -/
lemma block_interval {s : PartialChordDiagram n} {q : Block s} {i : Fin n} :
    blk s i = q ↔ first s q ≤ i ∧ i ≤ last s q := by
  constructor
  · rintro rfl
    exact endpoints s i
  · rintro ⟨h₁, h₂⟩
    have hr : Run s (first s q) (last s q) := Quotient.exact ((first_blk ..).trans (last_blk
      ..).symm)
    have hi : Run s (first s q) i := fun k hk => hr k (by unfold segment at *; omega)
    exact (Quotient.sound hi).symm.trans (first_blk s q)

private lemma blocks_separated {s : PartialChordDiagram n} {q p : Block s} (h : first s q < first s
    p) :
    last s q < first s p := by
  by_contra! hh
  have he := block_interval.mpr ⟨h.le, hh⟩
  rw [first_blk] at he
  rw [he] at h
  exact (lt_irrefl _ h)

/-- Adjacent blocks, ordered from left to right. -/
def Adj (s : PartialChordDiagram n) (q p : Block s) :=
  first s q < first s p ∧ ¬ ∃ b, first s q < first s b ∧ first s b < first s p

/-- Adjacent runs meet at consecutive backbone positions. -/
lemma adj_endpoints {s : PartialChordDiagram n} {q p : Block s} (h : Adj s q p) :
    (last s q : ℕ) + 1 = first s p := by
  have hsep := blocks_separated h.1
  have hn := (first s p).isLt
  let k : Fin n := ⟨last s q + 1, by omega⟩
  have hk : (k : ℕ) = last s q + 1 := rfl
  have hb := endpoints s k
  have hfk := (block_interval.mp (first_blk s q)).2
  have hne : first s (blk s k) ≠ first s q := by
    intro he
    have hbe := congrArg (blk s) he
    rw [first_blk, first_blk] at hbe
    rw [hbe] at hb
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb' := blocks_separated hlt
    omega
  · have hlim := h.2
    by_contra hval
    apply hlim
    exact ⟨blk s k, hgt, by omega⟩

/-- Two successive blocks cannot have successive partners in reverse order: their boundary
vertices would have the same level, so belong to a single run. -/
theorem not_adj_mates {s : PartialChordDiagram n} {q p : Block s} (h : Adj s q p) :
    ¬ Adj s (blockMate s p) (blockMate s q) := by
  intro h'
  have hab := adj_endpoints h
  have hba := adj_endpoints h'
  have hl : level s (last s q) = level s (first s p) := by
    rw [level, level, reflect_last, reflect_first]
    omega
  have hr : Run s (last s q) (first s p) := by
    intro k hk
    have he : k = last s q ∨ k = first s p := by unfold segment at hk; omega
    rcases he with rfl | rfl <;> first | rfl | exact hl.symm
  have he : blk s (last s q) = blk s (first s p) := Quotient.sound hr
  rw [last_blk, first_blk] at he
  exact h.1.ne (congrArg (first s) he)

/-- Every arc has an endpoint different from its own in its interior; in particular there is
no fixed vertex and no short arc. -/
def NoLeaf (s : PartialChordDiagram n) := ∀ i, ∃ k, i < k ∧ k < s.1 i ∨ s.1 i < k ∧ k < i

/-- A self-paired run would have a fixed vertex or a short central arc. -/
lemma mate_ne_self {s : PartialChordDiagram n} (h : NoLeaf s) (q : Block s) : blockMate s q ≠ q :=
    by
  induction q using Quotient.inductionOn with
  | h i =>
    intro he
    have hr : Run s i (s.1 i) := Quotient.exact he.symm
    let k : Fin n := ⟨((i : ℕ) + s.1 i) / 2, by have h₁ := i.isLt; have h₂ := (s.1 i).isLt; omega⟩
    have hv : (k : ℕ) = ((i : ℕ) + s.1 i) / 2 := rfl
    have hl := hr k (by unfold segment; omega)
    unfold level at hl
    obtain ⟨a, ha⟩ := h k
    omega

/-- Adjacent paired runs would share a short arc at their boundary. -/
lemma mate_not_adj {s : PartialChordDiagram n} (h : NoLeaf s) (q : Block s) : ¬ Adj s q (blockMate
    s q) := by
  intro ha
  have he := adj_endpoints ha
  rw [← reflect_last] at he
  obtain ⟨a, ha'⟩ := h (last s q)
  omega

open Classical in
/-- The first vertex of each run. -/
noncomputable def reps (s : PartialChordDiagram n) := univ.filter fun i => first s (blk s i) = i

/-- The leftmost vertex of a given block occurs among the chosen representatives. -/
lemma rep_mem (s : PartialChordDiagram n) (q : Block s) : first s q ∈ reps s := by
  classical
  simp [reps, first_blk]

/-- Number the runs in order of their leftmost vertices. -/
noncomputable def blockIndex (s : PartialChordDiagram n) : Block s ≃ Fin (reps s).card :=
  let E : Block s ≃ ↥(reps s) := {
    toFun := fun q => ⟨first s q, rep_mem s q⟩
    invFun := fun x => blk s x.val
    left_inv := first_blk s
    right_inv := fun x => Subtype.ext ((mem_filter.mp x.property).2) }
  E.trans ((reps s).orderIsoOfFin rfl).toEquiv.symm

/-- Numbering the blocks respects their linear order. -/
lemma index_lt_iff {s : PartialChordDiagram n} {q p : Block s} :
    blockIndex s q < blockIndex s p ↔ first s q < first s p := by
  exact ((reps s).orderIsoOfFin rfl).symm.lt_iff_lt (x := ⟨first s q, rep_mem s q⟩)
    (y := ⟨first s p, rep_mem s p⟩)

/-- Consecutive block indices specify adjacent runs. -/
lemma idx_adj {s : PartialChordDiagram n} {q p : Block s}
    (hs : (blockIndex s q : ℕ) + 1 = blockIndex s p) : Adj s q p := by
  refine ⟨index_lt_iff.mp (by omega), ?_⟩
  rintro ⟨b, hb, hb'⟩
  have h₁ := index_lt_iff.mpr hb
  have h₂ := index_lt_iff.mpr hb'
  omega

/-- Collapse every maximal stack using the order of the first vertices of the blocks. -/
noncomputable def collapse (s : PartialChordDiagram n) : PartialChordDiagram (reps s).card :=
  ⟨(blockIndex s).permCongr (blockMate s), by
    ext1 i
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      blockMate_inv, Equiv.apply_symm_apply, Equiv.Perm.one_apply]⟩

private lemma idx_collapse (s : PartialChordDiagram n) (i : Fin (reps s).card) :
    blockIndex s (blockMate s ((blockIndex s).symm i)) = (collapse s).1 i := rfl

/-- No run of a pruned diagram becomes an unpaired vertex on contraction. -/
lemma collapse_no_fixed {s : PartialChordDiagram n} (h : NoLeaf s) (i : Fin (reps s).card) :
    (collapse s).1 i ≠ i := by
  intro hf
  apply mate_ne_self h ((blockIndex s).symm i)
  apply (blockIndex s).injective
  rwa [idx_collapse, Equiv.apply_symm_apply]

/-- Contracting the runs of a pruned diagram introduces no short arc. -/
lemma collapse_no_short {s : PartialChordDiagram n} (h : NoLeaf s) :
    Domains.Biology.ComputationalBiology.TopologicalRNAStructures.HasMinArcLength 2 (collapse s) :=
      by
  intro i hi
  by_contra hn
  apply mate_not_adj h ((blockIndex s).symm i)
  apply idx_adj
  rw [Equiv.apply_symm_apply, idx_collapse]
  omega

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures in
/-- Contracting all maximal runs leaves no pair of stacked arcs. -/
lemma collapse_no_stack (s : PartialChordDiagram n) (i : Fin (reps s).card) (hi : i < (collapse
    s).1 i) :
    ¬ IsArcAt (collapse s) (i + 1) ((collapse s).1 i - 1) := by
  rintro ⟨hu, hv, _, he⟩
  let u : Fin (reps s).card := ⟨i + 1, hu⟩
  have hE : ((collapse s).1 u : ℕ) = ((collapse s).1 i : ℕ) - 1 := congrArg Fin.val he
  have h₁ : Adj s ((blockIndex s).symm i) ((blockIndex s).symm u) :=
    idx_adj (by simp [u])
  apply not_adj_mates h₁
  apply idx_adj
  rw [idx_collapse, idx_collapse]
  omega

/-- Keep the innermost chord of each ladder: the last vertex on its left side and the first
vertex on its right side. -/
noncomputable def pivot (s : PartialChordDiagram n) (q : Block s) :=
  if first s q < first s (blockMate s q) then last s q else first s q

private lemma pivot_label (s : PartialChordDiagram n) (q : Block s) : blk s (pivot s q) = q := by
  rw [pivot]
  split <;> first | exact first_blk .. | exact last_blk ..

private lemma pivot_mate {s : PartialChordDiagram n} (hd : NoLeaf s) (q : Block s) :
    s.val (pivot s q) = pivot s (blockMate s q) := by
  have hne : first s (blockMate s q) ≠ first s q := fun h =>
    mate_ne_self hd q (by simpa only [first_blk] using congrArg (blk s) h)
  simp only [pivot, blockMate_inv]
  split_ifs <;> first | exact reflect_first .. | exact reflect_last .. | omega

/-- The order embedding that keeps the innermost representative of each paired run. -/
noncomputable def anchorEmb (s : PartialChordDiagram n) : Fin (reps s).card ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => pivot s ((blockIndex s).symm i)) (by
    intro i j hij
    obtain ⟨q, rfl⟩ := (blockIndex s).surjective i
    obtain ⟨p, rfl⟩ := (blockIndex s).surjective j
    simp only [Equiv.symm_apply_apply]
    have hsep := blocks_separated (index_lt_iff.mp hij)
    exact lt_of_le_of_lt ((block_interval.mp (pivot_label s q)).2) (lt_of_lt_of_le hsep
      ((block_interval.mp (pivot_label s p)).1)))

/-- The anchor embedding intertwines the compressed pairing with the original one. -/
lemma anchor_partner {s : PartialChordDiagram n} (hd : NoLeaf s) (i : Fin (reps s).card) :
    s.val (anchorEmb s i) = anchorEmb s ((collapse s).val i) := by
  change s.val (pivot s _) = pivot s ((blockIndex s).symm ((blockIndex s) _))
  rw [Equiv.symm_apply_apply, pivot_mate hd]
  rfl

/-- The chosen vertices are exactly the pivots of their own runs. -/
lemma pivot_in_image {s : PartialChordDiagram n} {a : Fin n} :
    a ∈ Set.range (anchorEmb s) ↔ pivot s (blk s a) = a := by
  constructor
  · rintro ⟨i, rfl⟩
    change pivot s (blk s (pivot s _)) = _
    rw [pivot_label]
    rfl
  · intro h
    use blockIndex s (blk s a)
    change pivot s ((blockIndex s).symm ((blockIndex s) _)) = _
    rwa [Equiv.symm_apply_apply]

/-- A left endpoint omitted by the embedding has the next chord of its parallel run immediately
inside it. -/
lemma next_parallel {s : PartialChordDiagram n} (hd : NoLeaf s) (a : Fin n)
    (ha : a ∉ Set.range (anchorEmb s)) (hab : a < s.val a) :
    ∃ i j : Fin n, (i : ℕ) = a + 1 ∧ (j : ℕ) + 1 = s.val a ∧ i < j ∧ s.val i = j := by
  let q := blk s a
  let p := blk s (s.val a)
  have hne : p ≠ q := mate_ne_self hd q
  have h₁ := endpoints s a
  have h₂ := endpoints s (s.1 a)
  change first s q ≤ a ∧ a ≤ last s q at h₁
  change first s p ≤ s.1 a ∧ s.1 a ≤ last s p at h₂
  have hp : first s q < first s p := by
    rcases lt_trichotomy (first s q) (first s p) with h|h|h
    · exact h
    · exact False.elim (hne (by simpa only [first_blk] using congrArg (blk s) h.symm))
    · have hs := blocks_separated h; omega
  have hmax : a ≠ last s q := by
    intro he
    apply ha
    apply pivot_in_image.mpr
    change (if first s q < first s p then last s q else first s q) = a
    rwa [ite_eq_left hp, eq_comm]
  let i : Fin n := ⟨a + 1, by have h := (last s q).isLt; omega⟩
  have hi : (i : ℕ) = a + 1 := rfl
  have he : blk s i = q := block_interval.mpr ⟨by omega, by omega⟩
  have hr : Run s i a := Quotient.exact he
  have hl := eq_level hr
  unfold level at hl
  obtain ⟨b, hb⟩ := hd a
  obtain ⟨c, hc⟩ := hd i
  exact ⟨i, s.1 i, hi, by omega, by omega, rfl⟩

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Runs

/-! ### Expanding paired blocks in reverse order -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Stretch
open MetaMathlibExt Runs
variable {n : ℕ}

/-- The reflected partner inside the block paired with `c.index x`. -/
def mate (c : Composition n) (s : PartialChordDiagram c.length)
    (hc : ∀ i, c.blocksFun i = c.blocksFun (s.1 i)) (x : Fin n) : Fin n :=
  c.embedding (s.1 (c.index x)) (Fin.cast (hc _) (c.invEmbedding x).rev)

private lemma index_mate (c : Composition n) (s : PartialChordDiagram c.length) (hc) (x : Fin n) :
    c.index (mate c s hc x) = s.1 (c.index x) := c.index_embedding ..

private lemma value_mate (c : Composition n) (s : PartialChordDiagram c.length) (hc) (x : Fin n) :
    (mate c s hc x : ℕ) = c.sizeUpTo (s.1 (c.index x)) + (c.blocksFun (c.index x) - 1 - (x -
      c.sizeUpTo (c.index x))) := by
  simp only [mate, Composition.coe_embedding, Fin.val_cast, Fin.val_rev,
    Composition.coe_invEmbedding]
  omega

private lemma upper (c : Composition n) (i : Fin n) : (i : ℕ) < c.sizeUpTo (c.index i) +
    c.blocksFun (c.index i) := by
  have hx := c.lt_sizeUpTo_index_succ i
  simpa only [Fin.val_succ, c.sizeUpTo_succ'] using hx

/-- Reversing coordinates in equal-width paired blocks is an involution. -/
lemma mate_involutive (c : Composition n) (s : PartialChordDiagram c.length) (hc) :
    Function.Involutive (mate c s hc) := by
  intro x
  have hss (i : Fin c.length) : s.1 (s.1 i) = i := DFunLike.congr_fun s.2 i
  have hx := c.sizeUpTo_index_le x
  have hx' := upper c x
  apply Fin.ext
  rw [value_mate, index_mate, hss, ← hc, value_mate]
  omega

/-- Expand each endpoint to its block of vertices and pair opposite blocks in reverse order. -/
def inflate (c : Composition n) (s : PartialChordDiagram c.length)
    (hc : ∀ i, c.blocksFun i = c.blocksFun (s.1 i)) : PartialChordDiagram n :=
  ⟨(mate_involutive c s hc).toPerm _, Equiv.ext (mate_involutive c s hc)⟩

/-- Expanding a specific slot uses the reflected rank in its paired block. -/
lemma inflate_embedding (c : Composition n) (s : PartialChordDiagram c.length) (hc) (a
    : Fin c.length) (i : Fin (c.blocksFun a)) :
    (inflate c s hc).val (c.embedding a i) = c.embedding (s.val a) (Fin.cast (hc a) i.rev) := by
  apply Fin.ext
  change (mate c s hc (c.embedding a i) : ℕ) = _
  rw [value_mate, c.index_embedding, Composition.coe_embedding, Composition.coe_embedding,
    Fin.val_cast, Fin.val_rev]
  omega

/-- Block indices increase weakly along the backbone. -/
lemma index_mono (c : Composition n) : Monotone c.index := by
  intro x y hxy
  by_contra! hh
  have h₁ := c.lt_sizeUpTo_index_succ y
  simp only [Fin.val_succ] at h₁
  have h₂ := c.sizeUpTo_index_le x
  have h₃ : c.sizeUpTo ((c.index y : ℕ) + 1) ≤ c.sizeUpTo (c.index x) := c.monotone_sizeUpTo
    (Nat.succ_le_of_lt hh)
  omega

private lemma level_eq {c : Composition n} {s : PartialChordDiagram c.length} {hc} {i j : Fin n}
    (h : c.index i = c.index j) : level (inflate c s hc) i = level (inflate c s hc) j := by
  change (i : ℕ) + mate c s hc i = (j : ℕ) + mate c s hc j
  have h₁ := c.sizeUpTo_index_le i
  have h₂ := upper c i
  have h₃ := c.sizeUpTo_index_le j
  have h₄ := upper c j
  rw [value_mate, value_mate, h]
  rw [h] at h₁ h₂
  omega

/-- Every specified interval of an expansion lies in a single level run. -/
lemma run_of_same_index {c : Composition n} {s : PartialChordDiagram c.length} {hc} {i j : Fin n}
    (h : c.index i = c.index j) : Run (inflate c s hc) i j := by
  intro k hk
  apply level_eq
  rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> have ha := index_mono c h₁ <;>
    have hb := index_mono c h₂ <;> omega

/-- Two successive endpoints never have successive partners in reverse order. -/
def NoBackstep {k : ℕ} (s : PartialChordDiagram k) := ∀ a b : Fin k,
  (a : ℕ) + 1 = b → (s.1 b : ℕ) + 1 ≠ s.1 a

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures in
/-- The no-short and no-stack shape conditions rule out reversed adjacency. -/
lemma noBackstep_shape {m : ℕ} {s : PartialChordDiagram (2 * m)} (hs : IsShape s) : NoBackstep s :=
    by
  intro a b hab hba
  have hinv (i : Fin (2 * m)) : s.1 (s.1 i) = i := DFunLike.congr_fun s.2 i
  have ha := (hs.1 a).1
  have hb := (hs.1 b).1
  rcases lt_or_gt_of_ne ha with hl | hl
  · apply hs.2.2 (s.1 b) (by rw [hinv]; omega)
    rw [hinv]
    refine ⟨by have h := (s.1 a).isLt; omega, by have h := a.isLt; omega, by omega, ?_⟩
    rw [show (⟨(s.1 b : ℕ) + 1, _⟩ : Fin (2 * m)) = s.1 a from Fin.ext hba, hinv]
    exact Fin.ext (by dsimp only; omega)
  · have hlen := hs.2.1 a hl
    apply hs.2.2 a hl
    refine ⟨by have h := b.isLt; omega, by have h := (s.1 b).isLt; omega, by omega, ?_⟩
    rw [show (⟨(a : ℕ) + 1, _⟩ : Fin (2 * m)) = b from Fin.ext hab]
    exact Fin.ext (by dsimp only; omega)

private lemma index_step (c : Composition n) {x y : Fin n} (h : (x : ℕ) + 1 = y) :
    c.index x = c.index y ∨ (c.index x : ℕ) + 1 = c.index y := by
  have hxy := index_mono c (show x ≤ y by omega)
  by_contra! hbad
  let k : Fin c.length := ⟨c.index x + 1, by have hh := (c.index y).isLt; omega⟩
  let z := c.embedding k ⟨0, c.one_le_blocksFun k⟩
  have hz : c.index z = k := c.index_embedding ..
  have hk : (k : ℕ) = (c.index x : ℕ) + 1 := rfl
  have hxz : x < z := by by_contra! hl; have he := index_mono c hl; omega
  have hzy : z < y := by by_contra! hl; have he := index_mono c hl; omega
  omega

private lemma same_step {c : Composition n} {s : PartialChordDiagram c.length} {hc}
    (hs : NoBackstep s) {x y : Fin n} (h : (x : ℕ) + 1 = y)
    (hval : level (inflate c s hc) x = level (inflate c s hc) y) : c.index x = c.index y := by
  rcases index_step c h with he | he
  · exact he
  · change (x : ℕ) + mate c s hc x = (y : ℕ) + mate c s hc y at hval
    rcases index_step c (by omega : (mate c s hc y : ℕ) + 1 = mate c s hc x) with he' | he'
    · rw [index_mate, index_mate] at he'
      exact (s.1.injective he').symm
    · rw [index_mate, index_mate] at he'
      exact (hs _ _ he he').elim

private lemma index_eq_of_run_le {c : Composition n} {s : PartialChordDiagram c.length} {hc}
    (hs : NoBackstep s) {a b : Fin n} (hab : a ≤ b) (hr : Run (inflate c s hc) a b) :
    c.index a = c.index b := by
  by_contra hne
  let k := c.index a
  let x := c.embedding k ⟨c.blocksFun k - 1, by have h := c.one_le_blocksFun k; omega⟩
  have hx : (x : ℕ) = c.sizeUpTo k + (c.blocksFun k - 1) := rfl
  have hix : c.index x = k := c.index_embedding ..
  have hk : k < c.index b := lt_of_le_of_ne (index_mono c hab) hne
  have hax : a ≤ x := by
    have hu : (a : ℕ) < c.sizeUpTo k + c.blocksFun k := upper ..
    omega
  have hxb : x < b := by by_contra! hh; have hi := index_mono c hh; omega
  let y : Fin n := ⟨x + 1, by have h := b.isLt; omega⟩
  have hy : (x : ℕ) + 1 = y := rfl
  have hxy := same_step hs hy ((hr x (Or.inl ⟨hax, hxb.le⟩)).trans
    (hr y (Or.inl ⟨by omega, by omega⟩)).symm)
  have hyu := upper c y
  rw [← hxy, hix] at hyu
  have hpos := c.one_le_blocksFun k
  omega

/-- In a stack-free shape, expanding to parallel blocks creates exactly the specified runs. -/
theorem run_iff_index {c : Composition n} {s : PartialChordDiagram c.length} {hc}
    (hs : NoBackstep s) {i j : Fin n} : Run (inflate c s hc) i j ↔ c.index i = c.index j := by
  refine ⟨fun h => ?_, run_of_same_index⟩
  rcases le_total i j with h₁|h₁
  · exact index_eq_of_run_le hs h₁ h
  · exact (index_eq_of_run_le hs h₁ ((runSetoid _).iseqv.symm h)).symm

/-- The level runs of an expansion are canonically labeled by the original shape vertices. -/
def originalLabels (c : Composition n) (s : PartialChordDiagram c.length) (hc) (hs : NoBackstep s) :
    Block (inflate c s hc) ≃ Fin c.length where
  toFun := Quotient.lift c.index (fun _ _ h => (run_iff_index hs).mp h)
  invFun i := blk (inflate c s hc) (c.embedding i ⟨0, c.one_le_blocksFun i⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h i => exact Quotient.sound (run_of_same_index (c.index_embedding ..))
  right_inv i := c.index_embedding ..

private lemma labels_first (c : Composition n) (s : PartialChordDiagram c.length) (hc) (hs
    : NoBackstep s)
    (q : Block (inflate c s hc)) : originalLabels c s hc hs q = c.index (first _ q) := by
  have he : blk _ (first _ q) = q := mem_vertices.mp (Finset.min'_mem ..)
  exact (congrArg (originalLabels c s hc hs) he).symm

/-- The labels before and after stack expansion have the same ordering. -/
lemma numbered_mono (c : Composition n) (s : PartialChordDiagram c.length) (hc) (hs : NoBackstep s)
    :
    StrictMono ((blockIndex (inflate c s hc)).symm.trans (originalLabels c s hc hs)) := by
  intro i j hij
  let e := blockIndex (inflate c s hc)
  have hf : first _ (e.symm i) < first _ (e.symm j) := index_lt_iff.mp (by simpa [e] using hij)
  have he := index_mono c hf.le
  change originalLabels c s hc hs (e.symm i) < originalLabels c s hc hs (e.symm j)
  apply lt_of_le_of_ne
  · simpa only [labels_first] using he
  · exact (originalLabels ..).injective.ne (e.symm.injective.ne hij.ne)

private lemma ord_transport {k m : ℕ} (d : PartialChordDiagram k) (s : PartialChordDiagram m)
    (e : Fin k ≃ Fin m) (he : StrictMono e) (h : ∀ i, e (d.1 i) = s.1 (e i)) (hm : k = m) :
    (hm ▸ d : PartialChordDiagram m) = s := by
  subst m
  let f := he.orderIsoOfSurjective e e.surjective
  have hf : f = OrderIso.refl _ := Subsingleton.elim ..
  have hid (i : Fin k) : e i = i := DFunLike.congr_fun hf i
  apply Subtype.ext
  exact Equiv.ext fun i => by simpa only [hid] using h i

/-- Stack expansion and contraction recover exactly the original diagram after the forced
transport of the backbone size. -/
theorem collapse_inflate (c : Composition n) (s : PartialChordDiagram c.length) (hc) (hs
    : NoBackstep s) :
    ∃ h : (reps (inflate c s hc)).card = c.length,
      (h ▸ collapse (inflate c s hc) : PartialChordDiagram c.length) = s := by
  let d := inflate c s hc
  let e := (blockIndex d).symm.trans (originalLabels c s hc hs)
  have hn : (reps d).card = c.length := by simpa using Fintype.card_congr e
  refine ⟨hn, ord_transport (collapse d) s e (numbered_mono ..) ?_ hn⟩
  intro i
  obtain ⟨q, rfl⟩ := (blockIndex d).surjective i
  change originalLabels c s hc hs ((blockIndex d).symm ((blockIndex d) (blockMate d ((blockIndex
    d).symm ((blockIndex d) q))))) =
    s.val (originalLabels c s hc hs ((blockIndex d).symm ((blockIndex d) q)))
  simp only [Equiv.symm_apply_apply]
  induction q using Quotient.inductionOn with | h x => exact index_mate c s hc x

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures in
/-- Between the two endpoint blocks of any shape arc lies a whole block of at least `r`
vertices. Thus even the innermost parallel arc after expansion has length at least `r+1`. -/
theorem minArc_inflate {lam r : ℕ} (c : Composition n) (s : PartialChordDiagram c.length) (hc)
    (hf : ∀ i, s.1 i ≠ i) (h₂ : HasMinArcLength 2 s) (hr : ∀ i, r ≤ c.blocksFun i)
    (hl : lam ≤ r + 1) : HasMinArcLength lam (inflate c s hc) := by
  intro u hu
  let v := mate c s hc u
  change u < v at hu
  change lam ≤ (v : ℕ) - u
  let p := c.index u
  let q := s.1 p
  have hv : c.index v = q := index_mate c s hc u
  have hpq : p < q := lt_of_le_of_ne (hv ▸ index_mono c hu.le) (hf p).symm
  have hgap : 2 ≤ (q : ℕ) - p := h₂ p hpq
  let i : Fin c.length := ⟨p + 1, by have h := q.isLt; omega⟩
  have hi : (i : ℕ) = p + 1 := rfl
  have hu' : (u : ℕ) < c.sizeUpTo (i : ℕ) := c.lt_sizeUpTo_index_succ u
  have hineq : (i : ℕ) + 1 ≤ q := by omega
  have hend := c.monotone_sizeUpTo hineq
  rw [c.sizeUpTo_succ'] at hend
  have hv' : c.sizeUpTo q ≤ v := hv ▸ c.sizeUpTo_index_le v
  have hlen := hr i
  omega

/-- Inserting extra vertices into a linear order does not shorten the span of an old arc. -/
theorem span_le_embedded {m : ℕ} (e : Fin m ↪o Fin n) (a b : Fin m) (hab : a ≤ b) :
    (b : ℕ) - a ≤ (e b : ℕ) - e a := by
  by_cases he : a = b
  · subst b; simp
  let c : Fin m := ⟨b - 1, by have h := b.isLt; omega⟩
  have hc : (c : ℕ) = b - 1 := rfl
  have h₁ : a ≤ c := by omega
  have h₂ : c < b := by omega
  have hr := span_le_embedded e a c h₁
  have hx := e.strictMono h₂
  have hy := e.monotone h₁
  omega
termination_by (b : ℕ)

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Stretch
